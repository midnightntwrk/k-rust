"""Shared harness for the feature fixture gates (`tests/grammar-lexing` and its siblings).

A feature gate checks small KRS fixture packages end to end:

- KRS: `krs check`, `krs expand`, and `krs emit-k`, with the expansion and every
  emitted `.k` artifact pinned by digest (`expand.<package>`, `emitted.<package>.<artifact>`);
- the expansion round trip: each package the gate expands, printed with `krs expand --output`
  and overlaid on a copy of its workspace, must check and emit the K the authored package emits,
  up to the normalization `support.k_round_trip` states (`FixtureGate.round_trip`);
- the native route: the emitted Definition IR loaded into one `krs-gate` session,
  programs parsed through `configure` (k-rust selects `<MAIN>-SYNTAX` for `$PGM`)
  and run through `execute`;
- the Java K route: the emitted definition kompiled with `--syntax-module
  <MAIN>-SYNTAX`, programs parsed with `kast` and run with `krun`, all replayed
  from the per-user reference cache (`support.reference`);
- the comparison: each program's normalized outcome must agree on both routes.

Outcomes are normalized. A parse is `accepted` or `rejected`; a run is the final
computation cell, or `undefined` when the result is undefined: an LLVM
partial-function abort (krun exit 113 with an unevaluated function in the
computation) and a native `#Bottom` both normalize to `undefined`. A native run
that ends in several leaves is `branches:` followed by their sorted reasons. A native
run whose one leaf is not `stuck` stopped short of its end (a stop, an undecided or
failed step, a bound) and has no final computation cell: it is `stopped:` followed by
the leaf's reason and, when krs-gate reports one, the kind of its cause
(`stopped: indeterminate (open-point)`).

Each program the native route runs also pins, as `implementation_chosen.<package>.<program>`,
the sorted open values (`<hook> <class>`) k-rust marked in its runs and searches
(`krs_gate.chosen_values`); every such program has an entry, an empty list when no run read an
open value. The Java route has no marks. A `fresh-association` mark names no hook:
its `hook` is the rule's `UNIQUE_ID`, a digest of the emitted rule, so the entry
`<UNIQUE_ID> fresh-association` moves whenever that rule's text does (with the
emitted artifact's digest), with no change in what the run marked.

A program may also name declared ends (`Program.ends`): functions of the whole configuration
that the definition emits for `#[k::end(..)]`, each with the sort of its value and the value
expected at the program's final state. The Java route prints that state as KORE, and both
routes evaluate the function applied to it. The gate session holds the state and applies the
function to it (`function.apply`), and writes the state with the application as the one item
of its computation cell, which the Java route runs: a function application is evaluated where
it stands and no rule rewrites a value, so that run ends with the value in the cell. Both
routes evaluate at the same state, the Java route's, which the run comparison shows equal to
the native one in the cells it names.

A fixture may pin a named divergence in its ledger's `known_divergences` table,
with the native and Java outcomes recorded separately. The gate fails closed when
either side changes, and when a pinned divergence disappears.

A fixture compared with `kore=True` also compares its native `definition.kore`
with the one Java K kompiled, as normalized sentence multisets of the main
module (`krs-gate kore-compare`, the IMP comparator). The stored Java
`definition.kore` is stored as `krs-gate kore-canonicalize` writes it, because Java K
writes its install path, the numbering of generated variables and lambdas, and the
order of sentences differently between runs of one kompile. A difference
fails unless the ledger declares it as `known_divergences.<package>."definition.kore"`,
the first line of the comparator's report; its sentence counts are not compared,
and neither the summary nor the report is pinned, because they count k-rust's
output, which changes with k-rust and which k-rust's own gates check.

Negative fixtures pin the first diagnostic line of a failing `krs check`
(`diagnostics.<name>`), with absolute paths of the repository replaced.

Every `krs` command the harness runs sets `KRS_CHECK_AGREEMENT=1`, so every
`krs check` of a fixture is also the agreement test of `check`: in the same
process, `krs` runs `emit-k`, `build` on each backend the check judged, and the
run commands' definition load, and fails unless the check passed exactly when
all of them accepted the fixture (`krs/crates/krs-cli/src/command/agreement.rs`).

Every gate also sets `KRS_CHECK_ENDS=1` for its `krs` commands and `krs-gate` sessions, unless
the environment sets `KRS_CHECK_ENDS=0`: a run reported stuck, and a final state of a `=>!`
search, must be where no rule applies, at a state that is its own value, which one more step
trying every rule shows (`check_final_state`, `krs/crates/krs-exec/src/lib.rs`).

A gate constructed with `check_prints=True` also sets `KRS_CHECK_PRINTS=1` for its `krs`
commands and `krs-gate` sessions: every state printed through the definition's grammar is read
back, cell by cell, and so is every program `krs parse --output program` prints; a print that
does not read back as the state or the program fails the command (`Semantics::check_prints`,
`Semantics::read_back_program`, `krs/crates/krs-exec/src/read_back.rs`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import subprocess
from typing import Any, Iterator, Mapping, Sequence

from support import ROOT, GateError, krs_gate
from support.hashing import sha256_file
from support import k_round_trip
import json
import shutil
from support.krs import Invocation
from support.pins import Ledger
from support.process import run
from support.reference import Key, Output, Pin, Snapshot, repository_inputs, substitute


UNDEFINED = "undefined"
ACCEPTED = "accepted"
REJECTED = "rejected"
JAVA_TOOLS = ("kompile", "kast", "krun")
KORE_DIVERGENCE = "definition.kore"
"""The `known_divergences.<package>` key that declares a pinned KORE comparison difference."""
LLVM_PARTIAL_FUNCTION_ABORT = 113
_K_CELL = re.compile(r"<k>\s*(.*?)\s*</k>", re.DOTALL)
_SOURCE_LOCATION = substitute(r"\n\tSource\([^\n]*\)[\s\S]*", "\n")
"""K's scanner and parser errors name the program file; only the first line is compared."""


@dataclass(frozen=True)
class Fixture:
    """One KRS fixture package and its definition facet."""

    manifest: Path
    package: str
    definition: str = "main"
    dependencies: tuple[str, ...] = ()

    def invocation(self, krs: Path) -> Invocation:
        return Invocation(krs, self.manifest, self.package, self.definition)

    def argv_extra(self) -> list[str]:
        extra: list[str] = []
        for dependency in self.dependencies:
            extra.extend(("--dependency", dependency))
        return extra


@dataclass
class Emitted:
    """The emitted artifacts of one fixture and its main module."""

    fixture: Fixture
    directory: Path
    main_module: str

    @property
    def syntax_module(self) -> str:
        return f"{self.main_module}-SYNTAX"

    @property
    def definition_ir(self) -> Path:
        return self.directory / "definition-ir.json"

    @property
    def source(self) -> Path:
        return self.directory / "definition.k"


@dataclass
class Program:
    """One program text and the outcomes both routes must agree on."""

    name: str
    text: str
    parse: str
    run: str | None = None
    sort: str | None = None
    kast: str | None = None
    """When set, the Java `kast` output (KAST text) of an accepted program."""
    search: tuple[str, ...] | None = None
    """When set, the computation cells of every final state `search` reaches, as a multiset.

    A nondeterministic program sets `run` to `None`: `krun` picks one of its
    outcomes, so only the search is compared."""
    variables: tuple[tuple[str, str], ...] = ()
    """Further configuration variables `(NAME, text)`, bound beside `$PGM` on both routes."""
    cells: tuple[tuple[str, str], ...] = ()
    """Further cells `(name, text)` whose final contents both routes must print alike.

    The text is the pretty-printed cell content with whitespace runs collapsed
    to one space; it is compared only for a program with a `run` expectation."""
    whole: bool = False
    """When set, the native route requires `run` to be the whole final computation
    cell, as the Java route reads it from `krun`'s output, instead of its first
    item: for a run that stops with more than one item left."""
    ends: tuple[tuple[str, str, str], ...] = ()
    """Declared-end functions `(K label, K sort of its value, text)` evaluated at the final state.

    The label is the function's symbol in the emitted K (`endHalt`, `endTrapReason`), the sort
    that of its values (`Bool` for the function that says whether the end holds), and the text
    the value both routes must compute, as the computation cell prints it. It is evaluated only
    for a program with a `run` expectation."""


@dataclass
class FixtureGate:
    """The ledger, tools, and workspace one feature gate run shares."""

    label: str
    pins: Ledger
    workspace: Path
    krs: Path
    gate: Path
    environment: Mapping[str, str]
    refresh: bool = False
    divergences: dict[str, Any] = field(default_factory=dict)
    kore_attributes: dict[str, str] = field(default_factory=dict)
    """The agreed KORE attribute lines of each package compared with `attributes`."""
    check_prints: bool = False
    """Whether every state `krs run`, `search` and `prove` and the gate's `exec.run` print through
    the definition's grammar is read back as the state, and every program `krs parse --output
    program` and the gate's `term.unparse` print as the program (`KRS_CHECK_PRINTS=1`): a print
    that does not read back fails the command. A gate whose printed outputs are pinned opts in."""

    def __post_init__(self) -> None:
        self.environment = {**self.environment, "KRS_CHECK_ENDS": os.environ.get("KRS_CHECK_ENDS", "1")}
        if self.check_prints:
            self.environment = {**self.environment, "KRS_CHECK_PRINTS": "1"}

    def _krs(
        self, fixture: Fixture, command: str, *extra: os.PathLike[str] | str, check: bool = True,
        agreement: bool = True,
    ) -> subprocess.CompletedProcess[str]:
        argv = fixture.invocation(self.krs).argv(command, *fixture.argv_extra(), *extra)
        environment = {**self.environment, "KRS_CHECK_AGREEMENT": "1"} if agreement else self.environment
        if check:
            return run(argv, environment=environment, timeout=900)
        return subprocess.run(
            argv, cwd=ROOT, env={**os.environ, **environment}, text=True,
            capture_output=True, timeout=900, check=False,
        )

    def check(self, fixture: Fixture, *extra: str) -> subprocess.CompletedProcess[str]:
        """Run `krs check` and require success."""

        return self._krs(fixture, "check", *extra)

    def check_route_limited(self, fixture: Fixture, refusal: str) -> None:
        """Require `krs check` without `--backend` to pass with `refusal` as a warning.

        `refusal` is the headline with which one route's `krs build` or run command refuses the
        definition by its capability table. Another route builds the definition, so the check
        judges that route, passes, and reports the one route's refusal as a warning.
        """

        process = self._krs(fixture, "check", check=False)
        warning = re.sub(r"^error\[", "warning[", refusal)
        if process.returncode != 0 or warning not in diagnostic_lines(process.stderr):
            raise GateError(
                f"{fixture.package}: krs check did not pass with the warning {warning!r}:\n{process.stderr}"
            )

    def partition(self, fixture: Fixture) -> tuple[str, list[str]]:
        """Pin and return the `krs check --partition` text and its warning headlines."""

        process = self._krs(fixture, "check", "--partition", check=False)
        if process.returncode != 0:
            raise GateError(f"{fixture.package}: krs check --partition failed:\n{process.stderr}")
        warnings = diagnostic_lines(process.stderr)
        self.pins.expect(("partition", fixture.package), process.stdout)
        self.pins.expect(("partition_warnings", fixture.package), warnings)
        return process.stdout, warnings

    def expand(self, fixture: Fixture) -> str:
        """Pin and return the deterministic `krs expand` reference surface, and judge its round
        trip (`round_trip`)."""

        expansion = self._krs(fixture, "expand").stdout
        self.pins.expect(("expand", fixture.package), _sha256_text(expansion))
        self.round_trip(fixture)
        return expansion

    def round_trip(self, fixture: Fixture) -> None:
        """Require the printed package to check and emit the authored package's K.

        `krs expand --output` writes each module file it changes at its package path. The files
        are overlaid on a copy of the fixture's Cargo workspace, whose path dependencies outside
        the workspace are written as absolute paths; the copy must pass `krs check` where the
        authored package does, and its `.k` artifacts must equal the authored package's up to
        `support.k_round_trip`'s normalization. The pin of the expansion records what was
        printed; this judges it.

        A failure known to the ledger's `known_round_trip_failures.<package>` (its kind and
        diagnostic code or artifact) is reported and accepted; the gate fails when it changes
        or no longer occurs, as for a pinned divergence.
        """

        failure = self._round_trip_failure(fixture)
        known = (self.pins.get("known_round_trip_failures", {}) if self.pins is not None else {}).get(fixture.package)
        if failure is None and known is not None:
            raise GateError(
                f"{fixture.package}: the pinned round-trip failure {known!r} no longer occurs; remove it"
            )
        if failure is None:
            return
        summary, detail = failure
        if summary != known:
            raise GateError(f"{fixture.package}: {detail}")
        print(f"KNOWN {fixture.package}: expansion round trip fails ({summary})")

    def _round_trip_failure(self, fixture: Fixture) -> tuple[str, str] | None:
        """The round trip's failure, as (summary, detail), or `None`."""

        root = self.workspace / "round-trip" / fixture.package
        shutil.rmtree(root, ignore_errors=True)
        root.mkdir(parents=True)
        listed = self._krs(fixture, "expand", "--output", root / "printed", agreement=False).stdout.splitlines()
        metadata = json.loads(run(
            ["cargo", "metadata", "--format-version", "1", "--no-deps", "--offline",
             "--manifest-path", fixture.manifest],
            environment=self.environment,
        ).stdout)
        workspace = Path(metadata["workspace_root"])
        package = next(
            Path(entry["manifest_path"]).parent
            for entry in metadata["packages"] if entry["name"] == fixture.package
        )
        copy = root / "copy"
        shutil.copytree(workspace, copy, ignore=shutil.ignore_patterns("target"))
        for manifest in copy.rglob("Cargo.toml"):
            original = workspace / manifest.relative_to(copy)
            manifest.write_text(_absolute_outside(manifest.read_text(encoding="utf-8"), original.parent, workspace), encoding="utf-8")
        for path in listed:
            shutil.copyfile(root / "printed" / path, copy / package.relative_to(workspace) / path)
        printed = Fixture(
            copy / fixture.manifest.resolve().relative_to(workspace.resolve()),
            fixture.package, fixture.definition, fixture.dependencies,
        )
        checked = self._krs(printed, "check", check=False, agreement=False)
        if checked.returncode != 0 and self._krs(fixture, "check", check=False, agreement=False).returncode == 0:
            codes = sorted(set(re.findall(r"^error\[([^\]]+)\]", checked.stderr, re.MULTILINE)))
            return (
                f"check: {', '.join(codes)}",
                f"the printed package {listed} does not check:\n{checked.stderr}",
            )
        self._krs(fixture, "emit-k", "--output", root / "authored", agreement=False)
        self._krs(printed, "emit-k", "--output", root / "printed-emit", agreement=False)
        found = k_round_trip.differences(root / "authored", root / "printed-emit")
        if found:
            artifacts = sorted({line.split(" ", 1)[0].rstrip(":") for line in found})
            return (
                f"emit: {', '.join(artifacts)}",
                f"the printed package {listed} emits other K:\n" + "\n".join(found[:8]),
            )
        return None

    def build(self, fixture: Fixture) -> Path:
        """Compile the fixture natively and return the KORE artifact directory."""

        directory = self.workspace / "native" / fixture.package
        self._krs(fixture, "build", "--output", directory)
        return directory

    def run_command(self, fixture: Fixture, command: str, *extra: os.PathLike[str] | str) -> str:
        """Run a `krs parse`, `run`, `search`, or `prove` command on the fixture and return its stdout."""

        return self._krs(fixture, command, *extra).stdout

    def emit(self, fixture: Fixture) -> Emitted:
        """Emit canonical K, pin every `.k` artifact, and return the artifacts."""

        directory = self.workspace / "emitted" / fixture.package
        self._krs(fixture, "emit-k", "--ir", "--output", directory)
        for artifact in sorted(directory.glob("*.k")):
            self.pins.expect(("emitted", fixture.package, artifact.name), sha256_file(artifact))
        modules = krs_gate.ir_query(self.gate, directory, {"kind": "modules"}, environment=self.environment)
        return Emitted(fixture, directory, modules["main_module"])

    def emit_unpinned(self, fixture: Fixture, directory: Path) -> Path:
        """Emit canonical K into `directory` without pinning it, for byte comparisons with `emit`."""

        self._krs(fixture, "emit-k", "--ir", "--output", directory)
        return directory

    def diagnostic(self, name: str, fixture: Fixture, *extra: str) -> str:
        """Require `krs check` to fail and pin its diagnostic lines."""

        process = self._krs(fixture, "check", *extra, check=False)
        if process.returncode == 0:
            raise GateError(f"{name}: krs check unexpectedly accepted {fixture.package}")
        lines = diagnostic_lines(process.stderr)
        if not lines:
            raise GateError(f"{name}: krs check failed without a diagnostic:\n{process.stderr}")
        self.pins.expect(("diagnostics", name), lines)
        return "\n".join(lines)

    def compare(
        self, emitted: Emitted, programs: Sequence[Program], *, sort: str, search: bool = False,
        attributes: tuple[Sequence[str], Sequence[str]] | None = None, kore: bool = False,
    ) -> dict[str, Any]:
        """Run every program on both routes and require the pinned outcomes to agree.

        With `search`, Java K kompiles with `--enable-search`, and each program
        with a `search` expectation is also searched on both routes: native
        `search` and `krun --search` must reach the same multiset of final
        computation cells.

        With `attributes` (labels, attribute names), the named attributes of
        the labels' KORE symbol declarations must also agree between the
        native `syntaxDefinition.kore` and Java's; the agreed lines are pinned
        as `kore_attributes.<package>`.

        With `kore`, the native and Java `definition.kore` are compared too
        (`compare_kore`).
        """

        native = self._native_outcomes(emitted, programs)
        with _Ends(self, emitted) as ends:
            java = self._java_outcomes(
                emitted, programs, sort=sort, search=search, attributes=attributes, kore=kore, ends=ends,
            )
        for name, values in ends.values.items():
            native[name]["ends"] = values
        if attributes is not None:
            self._compare_kore_attributes(emitted, attributes)
        if kore:
            self.compare_kore(emitted)
        observed: dict[str, Any] = {}
        known = self.divergences.get(emitted.fixture.package, {})
        for program in programs:
            routes = {"native": native[program.name], "java": java[program.name]}
            divergence = known.get(program.name)
            if divergence is not None:
                if routes != divergence:
                    raise GateError(
                        f"{emitted.fixture.package} {program.name}: pinned divergence changed: "
                        f"expected {divergence}, observed {routes}"
                    )
                observed[program.name] = routes
                continue
            if routes["native"] != routes["java"]:
                raise GateError(
                    f"{emitted.fixture.package} {program.name}: native {routes['native']} "
                    f"differs from Java K {routes['java']}"
                )
            expected: dict[str, Any] = {"parse": program.parse, "run": program.run}
            if program.cells:
                expected["cells"] = dict(program.cells)
            if program.search is not None:
                expected["search"] = sorted(program.search)
            if program.ends and program.run is not None:
                expected["ends"] = {label: text for label, _, text in program.ends}
            if routes["native"] != expected:
                raise GateError(
                    f"{emitted.fixture.package} {program.name}: both routes observed "
                    f"{routes['native']}, expected {expected}"
                )
            observed[program.name] = routes["native"]
        self.pins.expect(("outcomes", emitted.fixture.package), observed)
        return observed

    def _native_outcomes(self, emitted: Emitted, programs: Sequence[Program]) -> dict[str, dict[str, Any]]:
        """Each program's native outcome; pins `implementation_chosen.<package>` for the programs it runs."""

        outcomes: dict[str, dict[str, Any]] = {}
        chosen: dict[str, list[str]] = {}
        with krs_gate.Session(self.gate, environment=self.environment) as session:
            session.load(emitted.definition_ir, emitted.main_module)
            for program in programs:
                outcomes[program.name] = _native_outcome(session, program)
                if outcomes[program.name]["parse"] == ACCEPTED and (
                    program.run is not None or program.search is not None
                ):
                    chosen[program.name] = session.take_chosen_values()
        self.pins.expect(("implementation_chosen", emitted.fixture.package), chosen)
        return outcomes

    def _attribute_text(self, emitted: Emitted) -> Path:
        return self.workspace / "kore-attributes" / f"{emitted.fixture.package}.txt"

    def _compare_kore_attributes(
        self, emitted: Emitted, attributes: tuple[Sequence[str], Sequence[str]],
    ) -> None:
        labels, names = attributes
        native_kore = self.build(emitted.fixture) / "syntaxDefinition.kore"
        native = kore_attribute_lines(self.gate, native_kore, labels, names, environment=self.environment)
        java = self._attribute_text(emitted).read_text(encoding="utf-8")
        if native != java:
            raise GateError(
                f"{emitted.fixture.package}: native and Java KORE attributes differ:\n"
                f"native:\n{native}java:\n{java}"
            )
        self.pins.expect(("kore_attributes", emitted.fixture.package), native)
        self.kore_attributes[emitted.fixture.package] = native

    def _attribute_reducer(self, emitted: Emitted, attributes: tuple[Sequence[str], Sequence[str]]):
        labels, names = attributes

        def reduce(text: str) -> str:
            kore = self.workspace / "kore-attributes" / f"{emitted.fixture.package}.java.kore"
            kore.write_text(text, encoding="utf-8")
            return kore_attribute_lines(self.gate, kore, labels, names, environment=self.environment)

        return reduce

    def _java_kore(self, emitted: Emitted) -> Path:
        return self.workspace / "java-kore" / emitted.fixture.package / "definition.kore"

    def java_kore_output(self, emitted: Emitted, compiled: Path) -> Output:
        """The snapshot output that stores the `definition.kore` of a Java kompile into `compiled` for `compare_kore`."""

        return Output(self._java_kore(emitted), self._kore_reducer(emitted), lambda: compiled / "definition.kore")

    def _kore_reducer(self, emitted: Emitted):
        """Store Java K's `definition.kore` as `krs-gate kore-canonicalize` writes it.

        Java K writes the install path of its prelude, the numbering of
        generated variables and lambdas, and the order of sentences
        differently between runs of one kompile.
        """

        return krs_gate.kore_canonicalizer(
            self.gate, self.workspace / "java-kore-canonical" / emitted.fixture.package,
            environment=self.environment,
        )

    def compare_kore(self, emitted: Emitted, *, native: Path | None = None) -> dict[str, str]:
        """Compare the native `definition.kore` with Java K's in the main module.

        Java K's definition is the one `_java_outcomes(..., kore=True)` (or a
        kompile with the `java_kore_output` output) stored. `native` names a
        native artifact directory already built, such as a `--backend llvm`
        build; by default the fixture is built with `krs build`.
        The comparison must pass, or fail with the first line the ledger
        declares as `known_divergences.<package>."definition.kore"`, counts aside.
        """

        package = emitted.fixture.package
        java = self._java_kore(emitted)
        if not java.is_file():
            raise GateError(f"{package}: Java K's definition.kore was not stored; run its programs with kore=True")
        native = (native or self.build(emitted.fixture)) / "definition.kore"
        process = subprocess.run(
            [os.fspath(self.gate), "kore-compare", os.fspath(java), os.fspath(native), emitted.main_module],
            cwd=ROOT, env={**os.environ, **self.environment}, text=True,
            capture_output=True, timeout=600, check=False,
        )
        report = process.stdout if process.returncode == 0 else process.stderr
        summary = report.splitlines()[0] if report else f"exit status {process.returncode} without a report"
        declared = self.divergences.get(package, {}).get(KORE_DIVERGENCE)
        if declared is None and process.returncode != 0:
            raise GateError(f"{package}: native and Java K definition.kore differ in {emitted.main_module}:\n{report}")
        if declared is not None and process.returncode == 0:
            raise GateError(f"{package}: the pinned definition.kore divergence disappeared: {summary}")
        if declared is not None and _uncounted(summary) != _uncounted(declared):
            raise GateError(
                f"{package}: pinned definition.kore divergence changed: expected {declared!r}, observed:\n{report}"
            )
        return {"summary": summary, "report_sha256": _sha256_text(report)}

    def _java_outcomes(
        self, emitted: Emitted, programs: Sequence[Program], *, sort: str, search: bool = False,
        attributes: tuple[Sequence[str], Sequence[str]] | None = None, kore: bool = False,
        ends: _Ends | None = None,
    ) -> dict[str, dict[str, Any]]:
        sources = [emitted.source]
        program_directory = self.workspace / "programs" / emitted.fixture.package
        program_directory.mkdir(parents=True, exist_ok=True)
        paths = {}
        for program in programs:
            path = program_directory / f"{program.name}.pgm"
            path.write_text(program.text + "\n", encoding="utf-8")
            paths[program.name] = path
        k = Snapshot(
            f"{self.label}/{emitted.fixture.package}",
            Key(tools=JAVA_TOOLS, inputs=repository_inputs([])),
            workspace=self.workspace, refresh=self.refresh,
            pin=Pin(self.pins, emitted.fixture.package),
        )
        compiled = self.workspace / "kompiled" / emitted.fixture.package
        outputs: tuple[Output, ...] = ()
        if attributes is not None:
            self._attribute_text(emitted).parent.mkdir(parents=True, exist_ok=True)
            # The reduced evidence is written beside the kompiled directory,
            # whose own syntaxDefinition.kore krun still reads.
            outputs = (Output(
                self._attribute_text(emitted),
                self._attribute_reducer(emitted, attributes),
                lambda: compiled / "syntaxDefinition.kore",
            ),)
        if kore:
            outputs = (*outputs, self.java_kore_output(emitted, compiled))
        process = k.run(
            "kompile/definition", "kompile",
            [
                *sources, "--main-module", emitted.main_module,
                "--syntax-module", emitted.syntax_module,
                "--backend", "llvm", "--output-definition", compiled,
                *(("--enable-search",) if search else ()),
            ],
            timeout=900,
            outputs=outputs,
        )
        if process.returncode != 0:
            raise GateError(f"{emitted.fixture.package}: kompile rejected the emitted definition:\n{process.stderr}")
        outcomes: dict[str, dict[str, Any]] = {}
        for program in programs:
            parsed = k.run(
                f"kast/{program.name}", "kast",
                ["--definition", compiled, "--sort", program.sort or sort, paths[program.name]],
                timeout=120, streams={"stderr": _SOURCE_LOCATION},
            )
            if parsed.returncode != 0:
                outcomes[program.name] = {"parse": REJECTED, "run": None}
                continue
            if program.kast is not None and parsed.stdout.strip() != program.kast:
                raise GateError(
                    f"{emitted.fixture.package} {program.name}: kast printed {parsed.stdout.strip()!r}, "
                    f"expected {program.kast!r}"
                )
            bindings = [f"-c{name}={value}" for name, value in program.variables]
            if program.run is None:
                outcomes[program.name] = {"parse": ACCEPTED, "run": None}
            else:
                executed = k.run(
                    f"krun/{program.name}", "krun",
                    ["--definition", compiled, *bindings, paths[program.name]],
                    timeout=120,
                )
                outcomes[program.name] = {"parse": ACCEPTED, "run": java_run_outcome(executed)}
                if program.cells:
                    outcomes[program.name]["cells"] = printed_cells(executed.stdout, program.cells)
                if program.ends:
                    final = k.run(
                        f"krun-kore/{program.name}", "krun",
                        ["--definition", compiled, "--output", "kore", *bindings, paths[program.name]],
                        timeout=120,
                    )
                    if final.returncode != 0:
                        raise GateError(f"{program.name}: krun --output kore failed:\n{final.stderr}")
                    if ends is None:
                        raise GateError(f"{program.name}: declared ends are evaluated by compare(...)")
                    values: dict[str, str] = {}
                    for label, pattern in ends.apply(program, final.stdout).items():
                        evaluated = k.run(
                            f"krun-end/{program.name}-{label}", "krun",
                            ["--definition", compiled, "--term", "--parser", "cat", pattern],
                            timeout=120,
                        )
                        values[label] = java_run_outcome(evaluated)
                    outcomes[program.name]["ends"] = values
            if program.search is not None:
                if not search:
                    raise GateError(f"{program.name}: a search expectation needs compare(..., search=True)")
                searched = k.run(
                    f"krun-search/{program.name}", "krun",
                    ["--definition", compiled, "--search", *bindings, paths[program.name]],
                    timeout=120,
                )
                outcomes[program.name]["search"] = java_search_outcome(searched)
        print(f"PASS {self.label} {emitted.fixture.package} reference snapshot: {k.finish()}")
        return outcomes


def printed_cells(printed: str, cells: Sequence[tuple[str, str]]) -> dict[str, str | None]:
    """The whitespace-collapsed contents of the named cells of a pretty-printed configuration."""

    contents: dict[str, str | None] = {}
    for name, _ in cells:
        match = re.search(rf"<{re.escape(name)}>\s*(.*?)\s*</{re.escape(name)}>", printed, re.DOTALL)
        contents[name] = None if match is None else re.sub(r"\s+", " ", match.group(1)).strip()
    return contents


class _Ends:
    """The declared ends of one fixture's programs, evaluated in one gate session.

    The session is opened, and the definition loaded, at the first program that names an end.
    `values` holds, for each such program, the value the native route computed for each end, or
    how it differs from the expected text.
    """

    def __init__(self, gate: FixtureGate, emitted: Emitted) -> None:
        self._gate = gate
        self._emitted = emitted
        self._session: krs_gate.Session | None = None
        self.values: dict[str, dict[str, str]] = {}

    def __enter__(self) -> _Ends:
        return self

    def __exit__(self, kind: Any, value: Any, traceback: Any) -> None:
        if self._session is not None:
            self._session.__exit__(kind, value, traceback)
            self._session = None

    def apply(self, program: Program, final: str) -> dict[str, Path]:
        """Evaluate `program`'s ends natively at `final`, the KORE text of a final state.

        Returns, for each end, the file the session wrote: `final` with the end's function
        applied to it as the one item of its computation cell.
        """

        if self._session is None:
            self._session = krs_gate.Session(self._gate.gate, environment=self._gate.environment).__enter__()
            self._session.load(self._emitted.definition_ir, self._emitted.main_module)
        session = self._session
        directory = self._gate.workspace / "ends" / self._emitted.fixture.package
        directory.mkdir(parents=True, exist_ok=True)
        state = f"{program.name}#final"
        session.read(final, keep=state)
        patterns: dict[str, Path] = {}
        values: dict[str, str] = {}
        for label, sort, text in program.ends:
            patterns[label] = directory / f"{program.name}-{label}.kore"
            value = f"{program.name}#end#{label}"
            try:
                session.apply(state, label, sort, cell="k", keep=value, write=patterns[label])
                session.expect(value, "k", text=text)
                values[label] = text
            except GateError as error:
                values[label] = "differs: " + re.sub(r"^gate request \d+ failed: ", "", str(error))
        self.values[program.name] = values
        return patterns


def java_run_outcome(process: subprocess.CompletedProcess[str]) -> str:
    """Normalize a `krun` result to the final computation cell or `undefined`."""

    if process.returncode == LLVM_PARTIAL_FUNCTION_ABORT:
        return UNDEFINED
    if process.returncode != 0:
        raise GateError(f"krun failed with status {process.returncode}:\n{process.stderr}")
    match = _K_CELL.search(process.stdout)
    if match is None:
        raise GateError(f"krun printed no computation cell:\n{process.stdout}")
    cell = re.sub(r"\s+", " ", match.group(1)).strip()
    cell = re.sub(r"\s*~>\s*\.K$", "", cell)
    return ".K" if cell in ("", ".K") else cell


def _native_outcome(session: krs_gate.Session, program: Program) -> dict[str, Any]:
    """Configure, run, and check one program on the native route."""

    try:
        pattern = session.configure({"PGM": program.text, **dict(program.variables)})["pattern"]
    except GateError:
        return {"parse": REJECTED, "run": None}
    if program.run is None:
        outcome: dict[str, Any] = {"parse": ACCEPTED, "run": None}
        if program.search is not None:
            outcome["search"] = _native_search(session, program, pattern)
        return outcome
    try:
        leaves = session.execute(pattern).get("leaves") or []
    except GateError as error:
        # k-rust refuses some states outright, such as one that
        # still holds a macro symbol (by contract: k-rust
        # `docs/compatibility.md`, "Macro applications that survive
        # expansion"); such an outcome can only be a pinned divergence.
        refusal = re.sub(r"^gate request \d+ failed: ", "", str(error))
        return {"parse": ACCEPTED, "run": "refused: " + refusal}
    # Undefined: no leaf, a `#Bottom` leaf, or only leaves without a
    # defined state (`vacuous`: the configuration is `\bottom`;
    # `trivial`: a step's result is `\bottom`).
    if (
        not leaves
        or any("bottom" in str(leaf.get("reason", "")).lower() for leaf in leaves)
        or all(leaf.get("reason") in ("vacuous", "trivial") for leaf in leaves)
    ):
        return {"parse": ACCEPTED, "run": UNDEFINED}
    if len(leaves) > 1:
        # A branching run has no single final computation cell.
        reasons = sorted(str(leaf.get("reason", "")) for leaf in leaves)
        return {"parse": ACCEPTED, "run": "branches: " + ", ".join(reasons)}
    stop = _stopped(leaves[0])
    if stop is not None:
        return {"parse": ACCEPTED, "run": "stopped: " + stop}
    session.execute(pattern, keep=program.name)
    try:
        if program.run == ".K" or program.whole:
            session.expect(program.name, "k", text=program.run)
        else:
            session.expect(program.name, "k", head=program.run)
        actual = program.run
    except GateError as error:
        # The session's request counter is not part of the outcome.
        actual = "differs: " + re.sub(r"^gate request \d+ failed: ", "", str(error))
    outcome = {"parse": ACCEPTED, "run": actual}
    if program.cells:
        printed = session.exec_run(
            program=program.text, variables=dict(program.variables), print_style="pretty",
        )["printed"]["text"]
        outcome["cells"] = printed_cells(printed, program.cells)
    if program.search is not None:
        outcome["search"] = _native_search(session, program, pattern)
    return outcome


def _stopped(leaf: Mapping[str, Any]) -> str | None:
    """How a run's one leaf stopped short of its end, or `None` when the leaf is the run's end.

    Only a `stuck` leaf is a final state: no rule gives it a successor, so its computation cell is
    the run's result. Every other halt of a lone leaf ends the path at a state that is not the
    run's answer: a stop (`cancelled`, `poll-bound`, `timeout`), a step left undecided or failed
    (`indeterminate`, `simplification-error`, `unsupported-hook`, whose structured `cause` krs-gate
    reports), or a bound. Its cell is the state as it stood when the run stopped, so it is named,
    by its reason and its cause's kind, instead of being read as a result. `detail` and the rest
    of the cause are not part of the outcome.
    """

    reason = str(leaf.get("reason", ""))
    if reason == "stuck":
        return None
    cause = leaf.get("cause")
    kind = cause.get("kind") if isinstance(cause, Mapping) else None
    return f"{reason} ({kind})" if isinstance(kind, str) else reason


def _native_search(session: krs_gate.Session, program: Program, pattern: str) -> list[str]:
    """The multiset of final computation cells native search reaches, by the expected texts."""

    prefix = f"{program.name}#search#"
    count = session.search(pattern, keep_each=prefix)["states"]
    candidates = sorted(set(program.search or ()))
    observed = []
    for index in range(count):
        state = f"{prefix}{index}"
        matched = [
            candidate for candidate in candidates
            if session.request(
                "expect", state=state, cell="k",
                **({"text": ".K"} if candidate == ".K" else {"head": candidate}),
            )["met"]
        ]
        observed.append(matched[0] if len(matched) == 1 else f"unmatched state {index}")
    return sorted(observed)


def java_search_outcome(process: subprocess.CompletedProcess[str]) -> list[str]:
    """Normalize `krun --search` output to the sorted computation cells of its solutions."""

    if process.returncode != 0:
        raise GateError(f"krun --search failed with status {process.returncode}:\n{process.stderr}")
    cells = []
    for match in _K_CELL.finditer(process.stdout):
        cell = re.sub(r"\s+", " ", match.group(1)).strip()
        cell = re.sub(r"\s*~>\s*\.K$", "", cell)
        cells.append(".K" if cell in ("", ".K") else cell)
    if not cells:
        raise GateError(f"krun --search printed no computation cell:\n{process.stdout}")
    return sorted(cells)


_PATH_DEPENDENCY = re.compile(r'(\bpath\s*=\s*")([^"]+)(")')


def _absolute_outside(manifest: str, directory: Path, workspace: Path) -> str:
    """`manifest`, read from `directory`, with each `path = ".."` that leaves `workspace` written
    absolute; a path inside the workspace stays relative, so it names the copy's package."""

    def absolute(match: re.Match[str]) -> str:
        target = (directory / match.group(2)).resolve()
        if target == workspace.resolve() or workspace.resolve() in target.parents:
            return match.group(0)
        return f"{match.group(1)}{target}{match.group(3)}"

    return _PATH_DEPENDENCY.sub(absolute, manifest)


def diagnostic_lines(stderr: str) -> list[str]:
    """Return the `error[...]`/`warning[...]` headlines of a KRS diagnostic report, path-free."""

    lines = []
    for line in stderr.splitlines():
        if re.match(r"^(error|warning)(\[[^\]]+\])?: ", line) or line.startswith("krs: "):
            lines.append(line.replace(os.fspath(ROOT), "{{root}}"))
    return lines


def _uncounted(summary: str) -> str:
    """A comparator summary with its counts (`reference=405`) left out."""

    return re.sub(r"=\d+", "=N", summary)


def _sha256_text(text: str) -> str:
    import hashlib

    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def fixture_packages(manifest: Path, names: Sequence[str]) -> Iterator[Fixture]:
    for name in names:
        yield Fixture(manifest, name)



def kore_attribute_lines(gate: Path, kore: Path, labels: Sequence[str], names: Sequence[str], *,
                         environment: Mapping[str, str] | None = None) -> str:
    """Return the named string attributes of the labels' KORE symbol declarations, one line each,
    then one `overload GENERAL SPECIFIC` line per `symbol-overload` axiom.

    `krs-gate` parses the definition (Java K writes each declaration on one
    line and k-rust across several); the attribute lines name K labels and the
    overload lines KORE symbols. A flag attribute reads as `''`.
    """

    rows, overloads = krs_gate.kore_symbols(gate, kore, labels, names, environment=environment)
    return "".join(
        f"{label} " + " ".join(f"{name}={rows[label][name]!r}" for name in sorted(rows[label])) + "\n"
        for label in labels
    ) + "".join(f"overload {general} {specific}\n" for general, specific in overloads)
