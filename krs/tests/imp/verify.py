#!/usr/bin/env python3
"""Ordered, fail-closed IMP complete-IMP release gate.

The default mode stops on the first failed evidence layer.  ``--audit-all``
continues only with layers whose prerequisites are independently available;
it never turns missing evidence into a skip or a pass.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field, replace
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Callable, Mapping, TypeVar, cast

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from support import INSPIRATIONS, ROOT, GateError, entry  # noqa: E402
from support import k_round_trip, krs_gate, lock  # noqa: E402
from support.checkouts import verify_checkout  # noqa: E402
from support.hashing import (  # noqa: E402
    canonical_json,
    exact_directory,
    json_sha256,
    sha256_file,
    sha256_text,
)
from support.kdefinition import emitted_claims, emitted_files  # noqa: E402
from support.krs import Invocation, build, fresh_deterministic_emissions  # noqa: E402
from support.parallel import settle_all, worker_count  # noqa: E402
from support.packages import check_packages  # noqa: E402
from support.pins import Ledger, load_json, table  # noqa: E402
from support.process import compact, run  # noqa: E402
from support.imp_oracle import reduce_stored_definition  # noqa: E402
from support.reference import (  # noqa: E402
    Cache, Key, Output, Pin, Promotion, Snapshot, add_refresh_argument, child_arguments,
    reduce_kprove_temp, repository_inputs,
)
from support.tools import checkout_scratch, executable, k_executable, k_version_matches, z3_environment  # noqa: E402


HERE = Path(__file__).resolve().parent
PINS_PATH = HERE / "pins.json"
CORPUS_PATH = HERE / "corpus.json"
RUST_MANIFEST = HERE / "rust-definition/Cargo.toml"
EXPANSION_GOLDEN = HERE / "goldens/imp.expanded.rs"
EXPANSION_GOLDENS = {
    "src/imp.rs": EXPANSION_GOLDEN,
    "src/static_adjunct.rs": HERE / "goldens/static_adjunct.expanded.rs",
}
"""The module files `krs expand --output` changes, by package-relative path, beside the reviewed
golden of each printed file; every other file of the package prints as authored."""
EXPANDED_MANIFEST = HERE / "expanded-definition/Cargo.toml"
EXPANDED_SOURCE = HERE / "expanded-definition/src/imp.rs"
EXPANDED_SOURCES = {
    "src/imp.rs": EXPANDED_SOURCE,
    "src/static_adjunct.rs": HERE / "expanded-definition/src/static_adjunct.rs",
}
"""The replacement crate's copy of each printed module file, by the authored file's path."""
REPLACEMENT_PARITY = {
    ("imp",): HERE / "replacement-parity.json",
    ("static_adjunct",): HERE / "replacement-parity-static-adjunct.json",
}
"""The expected typed parity facts of each module the replacement crate prints, by module path."""
PROBE_MANIFEST = HERE / "oracle/artifact-probe/Cargo.toml"
PACKAGE = "krs-imp-definition"
DEFINITION = "main"
MODULE = "KRS-IMP"
SYNTAX_MODULE = f"{MODULE}-SYNTAX"
REFERENCE_MODULE = "KRS-IMP-STATIC"
REFERENCE_SYNTAX_MODULE = "KRS-IMP-STATIC-SYNTAX"
EXPANDED_PACKAGE = "krs-imp-expanded"
CLAIM_COUNT = 20
SNAPSHOTS = ("kompile-tests", "source-definitions", "native-claims", "behavior", "proofs", "frontend-diagnostic")
"""The reference snapshots, each pinned in `pins.json` `reference_sha256`, in layer order."""
ARTIFACT_SNAPSHOTS = ("kompile-tests",)
"""The snapshots of IMP.1-IMP.3, the only ones `--artifacts-only` opens."""
KOMPILE_TEST_COUNT = 2
UPSTREAM_IMP = INSPIRATIONS / "runtimeverification/imp-semantics"
UPSTREAM_DEFINITION = UPSTREAM_IMP / "src/kimp/kdist/imp-semantics"
REFERENCE_SOURCE = ROOT / "tests/imp_static_semantics/fixtures/static-adjunct.k"
EMITTED_DEFINITION_INPUT = "emitted/definition.k"
"""The key name of the KRS-emitted `definition.k` the actual route compiles."""


BASE_TOOLS = ("cargo", "rustc", "rustfmt", "clippy-driver", "git")
"""Tools every run needs: the Rust checks and the checkout verification."""
LSP_TOOLS = ("rust-analyzer",)
"""The live LSP probes of IMP.2 (and IMP.8) start rust-analyzer from PATH."""
K_TOOLS = ("kompile", "kast", "krun", "kprove", "kore-exec", "llvm-kompile")
"""The pinned K toolchain, located in `KRS_K_BIN` or on PATH."""
SOLVER_TOOLS = ("z3",)
"""The solver the Haskell backend starts from PATH."""


def require_exact_summary(
    process: subprocess.CompletedProcess[str], expected: str, phase: str
) -> None:
    """Reject a nominal PASS accompanied by missing, extra, or stderr output."""

    if process.stdout != expected or process.stderr:
        raise GateError(f"{phase} did not report its exact PASS summary: {compact(process)}")


def _verify_round_trip(
    krs: Path, printed: Mapping[str, str], authored: Path, workspace: Path, environment: Mapping[str, str],
) -> None:
    """Require the package printed by `krs expand` to emit the authored package's K.

    The printed module files are overlaid on a copy of the package, whose path dependencies are
    written absolute, and the copy is emitted as the authored package was; the two `.k` emissions
    must be equal up to `support.k_round_trip`'s normalization.
    """

    root = workspace / "round-trip"
    shutil.rmtree(root, ignore_errors=True)
    copy = root / "copy"
    shutil.copytree(RUST_MANIFEST.parent, copy, ignore=shutil.ignore_patterns("target"))
    manifest = copy / "Cargo.toml"
    manifest.write_text(
        manifest.read_text(encoding="utf-8").replace('"../../../crates/', f'"{os.fspath(ROOT / "crates")}/'),
        encoding="utf-8",
    )
    for path, text in printed.items():
        copy.joinpath(path).write_text(text, encoding="utf-8")
    emitted = root / "printed-emit"
    Invocation(krs, manifest, PACKAGE, DEFINITION).run(
        "emit-k", "--backend", "haskell", "--output", emitted, timeout=300, environment=environment,
    )
    found = k_round_trip.differences(authored, emitted)
    if found:
        raise GateError(f"the printed package {list(printed)} emits other K:\n" + "\n".join(found[:8]))


def _verify_replacement_parity(
    authored: Path, replacement: Path, gate: Path, environment: Mapping[str, str],
    module_path: tuple[str, ...], expected_path: Path,
) -> None:
    def parity(module: str) -> dict[str, Any]:
        return krs_gate.ir_query(gate, replacement, {
            "kind": "replacement_parity", "reference": os.fspath(authored),
            "module": module, "module_path": list(module_path),
            "k_namespace": MODULE,
        }, environment=environment)

    expected = dict(load_json(expected_path))
    syntax_sentence_count = expected.pop("syntax_sentence_count")
    facts = parity(MODULE)
    if facts != expected:
        raise GateError(f"typed replacement parity of {'::'.join(module_path)} differs: {facts!r}")
    # The grammar is in the program-syntax module; its sentences must match too.
    syntax = parity(SYNTAX_MODULE)
    if {**syntax, "sentence_count": None} != {**facts, "sentence_count": None} or syntax["sentence_count"] != syntax_sentence_count:
        raise GateError(f"typed replacement parity of {'::'.join(module_path)} in {SYNTAX_MODULE} differs: {syntax!r}")


@dataclass
class Context:
    pins: Ledger
    corpus: dict[str, Any]
    workspace: Path
    target: Path
    refresh: bool = False
    """Whether `--refresh-reference` runs Java K live whatever the reference cache holds."""
    artifacts_only: bool = False
    tools: dict[str, str] = field(default_factory=dict)
    environment: dict[str, str] = field(default_factory=dict)
    snapshots: list[Snapshot | Promotion] = field(default_factory=list)
    """Reference snapshots to finish once every layer passed."""
    java: dict[str, str] | None = None
    """The qualified live Java K toolchain, located once when a snapshot first runs live."""
    behavior_evidence: Mapping[str, Any] | None = None
    """The normalized Java evidence of IMP.6's actual route, which IMP.9 compares `krs run` with."""
    built_gate: Path | None = None
    """The release `krs-gate` IMP.2 builds in the shared tool target directory."""

    @property
    def gate(self) -> Path:
        if self.built_gate is None:
            raise GateError("IMP.2 has not built the krs-gate binary")
        return self.built_gate

    def upstream(self) -> dict[str, str]:
        """The upstream revision every IMP.4-IMP.8 snapshot reads."""

        revisions = table(self.pins.get("revisions"), "pins.revisions")
        return {"imp": str(table(revisions.get("imp"), "revisions.imp").get("commit"))}

    def pin(self, name: str) -> Pin:
        return Pin(self.pins, name)

    def live_snapshots(self) -> list[str]:
        """The snapshots this run will run live: every one under a refresh, else the cache misses."""

        names = ARTIFACT_SNAPSHOTS if self.artifacts_only else SNAPSHOTS
        if self.refresh:
            return list(names)
        cache = Cache()
        return [name for name in names if not cache.holds(self.pin(name).value())]

    def java_tools(self) -> dict[str, str]:
        """Locate and qualify the live Java K toolchain and the K checkout, once."""

        if self.java is None:
            # The K source checkout qualifies only the live toolchain.
            verify_checkout(INSPIRATIONS / "runtimeverification/k", lock.k_commit(), label="k")
            tools = {name: k_executable(name) for name in K_TOOLS}
            tools.update({name: executable(name) for name in SOLVER_TOOLS})
            verify_java_tools(tools)
            self.java = tools
        return self.java

    def snapshot(
        self, name: str, tools: tuple[str, ...], inputs: Mapping[str, Path] | None = None, *, upstream: bool = True,
    ) -> Snapshot:
        """Open the layer snapshot `name` and finish it with the gate.

        Each live invocation's answer is kept as soon as its tool exits, and a
        later miss or refresh replays it: every K invocation of the gate
        declares the directories it produces for later layers and the
        compiled definitions it reads.
        """

        snapshot = Snapshot(
            f"imp/{name}", Key(tools=tools, upstream=self.upstream() if upstream else {}, inputs=inputs or {}),
            workspace=self.workspace, refresh=self.refresh, pin=self.pin(name),
            tools=lambda: {tool: self.java_tools()[tool] for tool in tools},
            per_invocation=True,
        )
        self.snapshots.append(snapshot)
        return snapshot

    def child_snapshot(self, name: str) -> list[str]:
        """The arguments that let a child process replay or run the snapshot `name`.

        The child writes its finished snapshot to a staging directory in the
        workspace; the gate checks it against the pin and stores it only
        after every layer passed.
        """

        staged = self.workspace / "reference-staging" / name
        self.snapshots.append(Promotion(staged, f"imp/{name}", self.pin(name)))
        return child_arguments(staged, self.pin(name), self.refresh)


def required_tools() -> tuple[str, ...]:
    """The executables IMP.1 requires on every run.

    IMP.2 always runs its LSP probes. Every K invocation of IMP.2 and
    IMP.4-IMP.8 replays the reference cache entry its snapshot pins, so the K
    tools and the solver are required only by a snapshot that runs live
    (`Context.java_tools`).
    """

    return (*BASE_TOOLS, *LSP_TOOLS)


@dataclass(frozen=True)
class RustBuild:
    krs: Path

    @property
    def detail(self) -> str:
        return (
            "authored package formatting checks; authored and expanded "
            "helper tests; authored helper docs; kompile tests; gate self-tests; "
            "krs/krs-gate builds; diagnostic and readable IMP LSP evidence"
        )


@dataclass(frozen=True)
class Artifacts:
    paths: Path
    hashes: Mapping[str, str]
    native_build: Path

    @property
    def detail(self) -> str:
        return (
            "124 descriptors; deterministic reviewed Rust expansion; expansion K round trip; "
            "100-descriptor replacement parity (imp, static_adjunct); "
            "seven repeated CLI/API source artifacts; repeated claim-free LLVM and Haskell native builds; "
            f"sha256={json_sha256(self.hashes)}"
        )


@dataclass(frozen=True)
class SourceDefinitions:
    actual: Path
    reference: Path
    actual_failure: Path
    reference_failure: Path
    actual_execution_k: Path
    comparison: Mapping[str, Any]
    actual_kore: Path
    """The stored `definition.kore` of `actual`, the reference side of IMP.5's comparison."""

    @property
    def detail(self) -> str:
        return f"parsed/compiled fail-closed projection: {self.comparison}"


def phase_preflight(context: Context) -> str:
    """Check the input pins: external checkouts, their files, the corpus, and tools.

    KRS source is deliberately not pinned; the later phases pin what KRS
    produces. Toolchain and schema versions come from `Krs.lock`.
    """

    pins = context.pins
    corpus = context.corpus
    if pins.get("schema") != 1 or pins.get("milestone") != "IMP":
        raise GateError("pins.json is not the exact IMP schema-1 ledger")
    if corpus.get("schema") != 2:
        raise GateError("corpus.json is not schema 2")
    if sha256_file(CORPUS_PATH) != pins.get("corpus_sha256"):
        raise GateError("corpus.json hash differs from pins.json")

    # IMP reuses the IMP state, IMP control flow, and IMP static semantics corpora; each is pinned in its own gate ledger.
    ledgers = table(corpus.get("input_ledgers"), "corpus.input_ledgers")
    if set(ledgers) != {"imp-state", "imp-control-flow", "imp-static-semantics"}:
        raise GateError("corpus must name exactly the IMP state, IMP control flow, and IMP static semantics input ledgers")
    for name, raw in ledgers.items():
        path = ROOT / str(table(raw, f"input ledger {name}").get("path"))
        ledger = Ledger(path)
        for relative, expected in ledger.table("corpus_sha256").items():
            if sha256_file(path.parent / relative) != expected:
                raise GateError(f"{name} corpus hash differs: {relative}")

    # A clean checkout at the pinned commit fixes every input file; the gate
    # does not digest external files separately. k-rust is the repository KRS lives in.
    imp_commit = table(table(pins.get("revisions"), "pins.revisions").get("imp"), "revisions.imp").get("commit")
    verify_checkout(UPSTREAM_IMP, str(imp_commit), label="imp")

    context.tools = {name: executable(name) for name in required_tools()}
    live = context.live_snapshots()
    if live:
        reason = "--refresh-reference" if context.refresh else "not in the reference cache"
        try:
            context.java_tools()
        except GateError as error:
            raise GateError(f"the reference snapshots {live} run Java K live ({reason}): {error}") from error
    context.environment = z3_environment()
    msrv = run(["rustc", f"+{lock.msrv()}", "--version"], timeout=30).stdout.strip()
    if not msrv.startswith(f"rustc {lock.msrv()} "):
        raise GateError(f"MSRV toolchain differs from Krs.lock: {msrv}")
    native_rust = run(["rustc", "+stable", "--version"], timeout=30).stdout.strip()
    lock.require_stable_at_least_msrv(native_rust)
    if context.refresh:
        java = "live Java K (refresh)"
    elif live:
        cached = [name for name in (ARTIFACT_SNAPSHOTS if context.artifacts_only else SNAPSHOTS) if name not in live]
        java = f"live Java K for the reference snapshots {live} (not in the reference cache)"
        if cached:
            java += f", cached Java K results for {cached}"
    else:
        java = "cached Java K results (no K tools required)"
    return (
        f"external checkouts and files, corpus, tools, {java}, KRS schema {lock.krs_ir_schema()}, "
        f"MSRV {lock.msrv()}, and {native_rust}"
    )


WRAPPER_EXEC = re.compile(r'^exec "(/[^"]+)"(?:\s+"\$@")?\s*$', re.MULTILINE)


def wrapped_executable(path: Path) -> Path:
    """The program a tool path finally runs, through symlinks and Nix wrapper scripts.

    The LLVM backend reports no version, so its Nix store path is the version
    evidence. K's `llvm-kompile` may be a `makeWrapper` script whose last
    command is `exec "/nix/store/...-llvm-backend-<version>/bin/llvm-kompile" "$@"`.
    A script with exactly one such absolute `exec` line is a wrapper and is
    followed; a script with none is the program itself (the backend's own
    `llvm-kompile` is a bash script); a script with several is ambiguous.
    """

    for _ in range(8):
        path = path.resolve()
        with path.open("rb") as handle:
            if handle.read(2) != b"#!":
                return path
        text = path.read_text(encoding="utf-8", errors="replace")
        targets = WRAPPER_EXEC.findall(text)
        if not targets:
            return path
        if len(targets) > 1:
            raise GateError(f"{path} is a script with more than one absolute exec target")
        path = Path(targets[0])
    raise GateError(f"{path}: wrapper scripts nest more than 8 levels")


def verify_java_tools(tools: Mapping[str, str]) -> None:
    """Require the `Krs.lock` K, kore-exec, LLVM backend, and reference Z3 versions."""

    version = run([tools["kompile"], "--version"], timeout=30)
    if not k_version_matches(version, lock.k_version()):
        raise GateError(f"K tool version differs from Krs.lock: {compact(version)}")
    kore = run([tools["kore-exec"], "--version"], timeout=30).stdout.strip()
    if kore != lock.value("k", "kore_exec_version"):
        raise GateError(f"kore-exec version differs from Krs.lock: {kore}")
    llvm = wrapped_executable(Path(tools["llvm-kompile"]))
    expected = f"llvm-backend-{lock.value('k', 'llvm_backend_version')}"
    if llvm.parent.parent.name.split("-", 1)[-1] != expected or llvm.name != "llvm-kompile":
        raise GateError(f"LLVM backend version differs from Krs.lock: {llvm} is not {expected}'s llvm-kompile")
    z3 = run([tools["z3"], "--version"], timeout=30).stdout.strip()
    if z3 != f"Z3 version {lock.reference_z3_version()} - 64 bit":
        raise GateError(f"Z3 version differs from Krs.lock [solver] reference: {z3}")


def kompile_exported_tests(context: Context, exports: Path) -> Snapshot:
    """Compile the sources IMP.2's kompile tests exported through the `kompile-tests` snapshot.

    Each exported source is keyed by its digest, so a change to what the
    lowering emits changes the pinned reference digest.
    """

    requests = sorted(exports.glob("*.json"))
    sources = sorted(exports.glob("*.k"))
    if len(requests) != KOMPILE_TEST_COUNT or [path.with_suffix(".k") for path in requests] != sources:
        raise GateError(f"kompile tests exported {[path.name for path in sorted(exports.iterdir())]}")
    snapshot = context.snapshot("kompile-tests", ("kompile",), upstream=False)
    for path in requests:
        request = load_json(path)
        main, syntax = str(request.get("main")), str(request.get("syntax"))
        definition = exports / f"{main}-kompiled"
        label = f"kompile/{main}"
        process = snapshot.run(
            label, "kompile",
            [
                path.with_suffix(".k"), "--main-module", main, "--syntax-module", syntax,
                "--backend", "llvm", *(["--enable-search"] if request.get("enable_search") is True else []),
                "--output-definition", definition,
            ],
            timeout=600,
            products=(definition,),
        )
        if process.returncode != 0:
            raise GateError(f"kompile rejected the canonical {main} source: {compact(process)}")
        if snapshot.produced(label) and not (definition / "definition.kore").is_file():
            raise GateError(f"kompile produced no definition.kore for {main}")
    return snapshot


def phase_rust(context: Context) -> RustBuild:
    env = {**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)}
    commands = [
        ["cargo", "test", "--manifest-path", os.fspath(RUST_MANIFEST), "--locked"],
        ["cargo", "test", "--manifest-path", os.fspath(EXPANDED_MANIFEST), "--locked"],
    ]
    for command in commands:
        run(command, timeout=900, environment=env)
    exports = context.workspace / "kompile-tests"
    kompile_tests = run(
        [
            "cargo", "test", "--locked", "-p", "krs-compiler",
            "--test", "control_flow_lowering", "--test", "fixed_state_lowering",
            "--", "--ignored",
        ],
        timeout=900,
        environment={**env, "KRS_REFERENCE_EXPORT_DIR": os.fspath(exports)},
    )
    results = re.findall(
        r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed;",
        kompile_tests.stdout,
        flags=re.MULTILINE,
    )
    if sum(int(passed) for _, passed, _ in results) != KOMPILE_TEST_COUNT or any(
        status != "ok" or int(failed) != 0 for status, _, failed in results
    ):
        raise GateError(f"expected exactly two passing kompile tests: {compact(kompile_tests)}")
    kompile_exported_tests(context, exports)
    doc_env = {**env, "RUSTDOCFLAGS": "-D warnings"}
    run(
        [
            "cargo", "doc", "--manifest-path", RUST_MANIFEST,
            "--no-deps", "--locked",
        ],
        timeout=900,
        environment=doc_env,
    )
    for suite in (
        HERE / "test_gate.py",
        HERE / "oracle/test_orchestration.py",
        HERE / "compatibility/test_probes.py",
    ):
        run([sys.executable, suite], timeout=300, environment=env)

    krs = build(env, timeout=600)
    context.built_gate = krs_gate.build(environment=env)
    check_packages("imp", krs=krs, env=env)
    # These live LSP probes select authored tokens. A mere rust-analyzer
    # --version check is deliberately insufficient evidence.
    run(
        [sys.executable, HERE / "compatibility/diagnostics/rust-expansion/lsp_probe.py"],
        timeout=240,
        environment={
            **context.environment,
            "CARGO_TARGET_DIR": os.fspath(context.target / "lsp"),
        },
    )
    run(
        [sys.executable, HERE / "rust-definition/tools/lsp_probe.py"],
        timeout=240,
        environment={
            **context.environment,
            "CARGO_TARGET_DIR": os.fspath(context.target / "readable-lsp"),
        },
    )
    return RustBuild(krs)


NATIVE_ARTIFACTS = (
    ".krs-artifacts", "definition.kore", "k2lean-sidecar.json", "macros.kore", "syntaxDefinition.kore"
)


def krs_invocation(krs: Path) -> Invocation:
    return Invocation(krs, RUST_MANIFEST, PACKAGE, DEFINITION)


def native_artifacts(context: Context, krs: Path, env: Mapping[str, str]) -> Path:
    """Build the native definition twice per backend and require identical builds.

    Only the KRS-owned artifacts are pinned, the ownership marker and the k2lean
    sidecar of the declared cell types: the KORE is k-rust's output, which
    k-rust's own gates check, and IMP.7 and IMP.8 check what it does.
    The concrete LLVM backend does not prove, so its build omits every claim.
    """

    llvm_builds: list[Path] = []
    for name in ("llvm-a", "llvm-b"):
        output = context.workspace / name
        process = run(
            krs_invocation(krs).argv("build", "--backend", "llvm", "--output", output),
            timeout=900,
            environment=env,
        )
        omitted = f"omitted {CLAIM_COUNT} claims: the llvm backend executes but does not prove\n"
        if not process.stdout.endswith(omitted):
            raise GateError(f"LLVM build did not report its omitted claims: {process.stdout!r}")
        llvm_builds.append(output)
    exact_directory(llvm_builds[0], llvm_builds[1], NATIVE_ARTIFACTS)

    builds: list[Path] = []
    for name in ("native-a", "native-b"):
        output = context.workspace / name
        run(
            krs_invocation(krs).argv("build", "--backend", "haskell", "--output", output),
            timeout=900,
            environment=env,
        )
        builds.append(output)
    for name, digest in exact_directory(builds[0], builds[1], NATIVE_ARTIFACTS).items():
        if not name.endswith(".kore"):
            context.pins.expect(("native_artifact_sha256", name), digest)
    return builds[0]


def phase_artifacts(context: Context, rust_build: RustBuild) -> Artifacts:
    krs = rust_build.krs
    env = {**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)}
    paths, hashes = emitted_artifacts(context, krs)
    return Artifacts(paths, hashes, native_artifacts(context, krs, env))


def emitted_artifacts(context: Context, krs: Path) -> tuple[Path, dict[str, str]]:
    """IMP.3 up to the native builds: check, expand, emit, the expansion's K round trip, the
    replacement crate, and the API probe.

    Return the probe's emission directory and its pinned digests.
    """

    env = {**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)}
    check = run(krs_invocation(krs).argv("check"), timeout=300, environment=env)
    if "KRS check passed: 124 descriptors, 2 semantic modules" not in check.stdout:
        raise GateError(f"KRS check summary differs: {compact(check)}")

    # The package's readable forms are in two module files, so `krs expand` writes each printed
    # file at its path under `--output` and lists the paths on stdout.
    expands = []
    for _ in range(2):
        output = Path(tempfile.mkdtemp(prefix="expand-", dir=context.workspace))
        listed = run(
            krs_invocation(krs).argv("expand", "--output", output), timeout=300, environment=env,
        ).stdout.splitlines()
        expands.append({path: output.joinpath(path).read_text(encoding="utf-8") for path in listed})
    if expands[0] != expands[1]:
        raise GateError("repeated KRS expansion differs byte-for-byte")
    if list(expands[0]) != list(EXPANSION_GOLDENS):
        raise GateError(f"KRS expansion changes {list(expands[0])}, not {list(EXPANSION_GOLDENS)}")
    for path, golden_path in EXPANSION_GOLDENS.items():
        if expands[0][path] != golden_path.read_text(encoding="utf-8"):
            raise GateError(f"live KRS expansion of {path} differs from goldens/{golden_path.name}")
    for path, source in EXPANDED_SOURCES.items():
        if source.read_text(encoding="utf-8") != EXPANSION_GOLDENS[path].read_text(encoding="utf-8"):
            raise GateError(f"replacement crate source {source.name} differs from the reviewed expansion golden")

    emit_a, emit_b = fresh_deterministic_emissions(
        krs_invocation(krs), context.workspace,
        extra=("--backend", "haskell", "--ir"), environment=env, timeout=300,
    )
    _verify_round_trip(krs, expands[0], emit_a, context.workspace, env)
    replacement_invocation = Invocation(krs, EXPANDED_MANIFEST, EXPANDED_PACKAGE, DEFINITION)
    replacement_check = replacement_invocation.run("check", timeout=300, environment=env)
    # Every descriptor of a module file the expansion changes; the claims and the simplifications
    # are in files it prints as authored.
    if "KRS check passed: 100 descriptors, 2 semantic modules" not in replacement_check.stdout:
        raise GateError(f"replacement KRS check summary differs: {compact(replacement_check)}")
    replacement = context.workspace / "expanded-replacement"
    replacement_invocation.run(
        "emit-k", "--backend", "haskell", "--ir", "--output", replacement,
        timeout=300, environment=env,
    )
    for module_path, expected_path in REPLACEMENT_PARITY.items():
        _verify_replacement_parity(emit_a, replacement, context.gate, env, module_path, expected_path)
    emitted_names = emitted_files(emit_a, context.gate, environment=env)
    for name, digest in exact_directory(emit_a, emit_b, emitted_names).items():
        # The ownership marker is the same file `krs build` writes natively.
        table_name = "native_artifact_sha256" if name == ".krs-artifacts" else "artifact_sha256"
        context.pins.expect((table_name, name), digest)

    probes: list[Path] = []
    for name in ("probe-a", "probe-b"):
        output = context.workspace / name
        run(
            ["cargo", "run", "--locked", "--quiet", "--manifest-path", PROBE_MANIFEST, "--", output],
            timeout=600,
            environment=env,
        )
        probes.append(output)
    probe_names = tuple(name for name in emitted_names if name != ".krs-artifacts")
    probe_hashes = exact_directory(probes[0], probes[1], (*probe_names, "native-source.txt"))
    for name in probe_names:
        if emit_a.joinpath(name).read_bytes() != probes[0].joinpath(name).read_bytes():
            raise GateError(f"CLI and production API probe differ: {name}")

    for name, digest in probe_hashes.items():
        context.pins.expect(("artifact_sha256", name), digest)
    return probes[0], probe_hashes


def emission(pins: Ledger, workspace: Path, krs: Path, gate: Path) -> None:
    """The emission steps alone, against the same pins, for `tests/ports-emit`.

    They are the authored packages' formatting (IMP.2's `check_packages`) and
    `emitted_artifacts`, which read IMP's own packages and the KRS tools only:
    no external checkout, Java K result, or native build.
    """

    context = Context(
        pins, load_json(CORPUS_PATH), workspace, default_target().resolve(),
        environment=z3_environment(), built_gate=gate,
    )
    context.target.mkdir(parents=True, exist_ok=True)
    check_packages("imp", krs=krs, env={**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)})
    emitted_artifacts(context, krs)


def compile_source_definitions(context: Context, artifacts: Artifacts) -> SourceDefinitions:
    labels, _ = emitted_claims(artifacts.paths, MODULE, CLAIM_COUNT, gate=context.gate, environment=context.environment)
    krs_gate.require_route(
        context.gate, artifacts.paths, "java-haskell-reference",
        environment=context.environment,
    )
    actual_source = context.workspace / "actual-execution.k"
    shutil.copy2(artifacts.paths / "definition.k", actual_source)
    if labels != context.pins.get("claim_labels"):
        raise GateError("emitted claim order differs from its exact pin")

    actual = context.workspace / "actual-execution-kompiled"
    reference = context.workspace / "reference-execution-kompiled"
    actual_failure = context.workspace / "actual-execution-llvm-kompiled"
    reference_failure = context.workspace / "reference-execution-llvm-kompiled"
    # The reference side is keyed by the upstream revision and the adjunct
    # fixture; the actual side by the digest of the emitted definition.k.
    # Replay of the pinned snapshot restores what the later layers' comparators
    # read: both projected definitions and the actual KORE that IMP.5 compares
    # with the native build. That KORE is stored beside the kompiled directory,
    # as kore-canonicalize writes it (one sentence per line, so its bytes do
    # not follow the length of the workspace path), and later live K runs read
    # the directory's own file. Replay of a kept answer also restores each
    # whole kompiled directory, which is what a later live K run reads.
    actual_kore = context.workspace / "actual-execution-kore" / "definition.kore"
    canonical_kore = krs_gate.kore_canonicalizer(
        context.gate, context.workspace / "actual-execution-kore-canonical", compact=True,
        environment=context.environment,
    )
    k = context.snapshot("source-definitions", ("kompile",), source_inputs(actual_source))
    # Each command's product is its kompiled directory, which IMP.5 and IMP.6 read.
    commands: list[tuple[str, list[str | os.PathLike[str]], int, tuple[Output, ...], Path]] = [
        (
            "kompile/actual-haskell",
            [
                actual_source, "--backend", "haskell", "--main-module", MODULE,
                "--syntax-module", SYNTAX_MODULE, "--emit-json", "--output-definition", actual,
            ],
            600,
            (
                Output(actual / "parsed.json", reduce_stored_definition),
                Output(actual / "compiled.json", reduce_stored_definition),
                Output(actual_kore, canonical_kore, locate=lambda: actual / "definition.kore"),
            ),
            actual,
        ),
        (
            "kompile/actual-llvm",
            [
                actual_source, "--backend", "llvm", "--main-module", MODULE,
                "--syntax-module", SYNTAX_MODULE, "--emit-json", "--output-definition", actual_failure,
            ],
            900,
            (),
            actual_failure,
        ),
        (
            "kompile/reference-llvm",
            [
                REFERENCE_SOURCE, "-I", UPSTREAM_DEFINITION, "--backend", "llvm",
                "--main-module", REFERENCE_MODULE, "--syntax-module", REFERENCE_SYNTAX_MODULE,
                "--emit-json", "--output-definition", reference_failure,
            ],
            900,
            (),
            reference_failure,
        ),
        (
            "kompile/reference-haskell",
            [
                REFERENCE_SOURCE, "-I", UPSTREAM_DEFINITION, "--backend", "haskell",
                "--main-module", REFERENCE_MODULE, "--syntax-module", REFERENCE_SYNTAX_MODULE,
                "--emit-json", "--output-definition", reference,
            ],
            600,
            (
                Output(reference / "parsed.json", reduce_stored_definition),
                Output(reference / "compiled.json", reduce_stored_definition),
            ),
            reference,
        ),
    ]
    for label, arguments, timeout, outputs, directory in commands:
        process = k.run(label, "kompile", arguments, timeout=timeout, outputs=outputs, products=(directory,))
        if process.returncode != 0:
            raise GateError(f"{label} failed: {compact(process)}")
        if k.produced(label) and not directory.joinpath("definition.kore").is_file():
            raise GateError(f"source frontend omitted {directory.name}/definition.kore")
        for output in outputs:
            if not output.path.is_file():
                raise GateError(f"source frontend omitted {output.path.parent.name}/{output.path.name}")
    return SourceDefinitions(actual, reference, actual_failure, reference_failure, actual_source, {}, actual_kore)


def source_inputs(actual_source: Path) -> dict[str, Path]:
    """The key inputs of a snapshot that reads both compiled source definitions."""

    return {
        **repository_inputs([REFERENCE_SOURCE]),
        EMITTED_DEFINITION_INPUT: actual_source,
    }


def phase_source_definition(context: Context, artifacts: Artifacts) -> SourceDefinitions:
    definitions = compile_source_definitions(context, artifacts)
    policies = table(context.pins.get("source_definition"), "pins.source_definition")
    if policies.get("status") != "ready":
        raise GateError(str(policies.get("blocker", "source-definition policy is not ready")))
    files = table(policies.get("files"), "source_definition.files")
    if set(files) != {"parsed.json", "compiled.json"}:
        raise GateError("source-definition policies must cover parsed.json and compiled.json")
    comparison = {}
    with krs_gate.Session(context.gate, environment=context.environment) as session:
        for filename in ("parsed.json", "compiled.json"):
            file_policy = table(files[filename], f"source_definition.files.{filename}")
            if set(file_policy) != {
                "reference_ignored_sha256", "actual_ignored_sha256",
                "reference_supplemental_sha256", "actual_supplemental_sha256",
                "compatible_sentence_pairs",
            }:
                raise GateError(f"{filename} source compatibility policy has unknown fields")
            reference_raw = dict(table(policies.get("reference"), "source_definition.reference"))
            actual_raw = dict(table(policies.get("actual"), "source_definition.actual"))
            reference_raw["ignored_sentence_sha256"] = table(
                file_policy["reference_ignored_sha256"],
                f"source_definition.files.{filename}.reference_ignored_sha256",
            )
            actual_raw["ignored_sentence_sha256"] = table(
                file_policy["actual_ignored_sha256"],
                f"source_definition.files.{filename}.actual_ignored_sha256",
            )
            reference_raw["supplemental_sentence_sha256"] = table(
                file_policy["reference_supplemental_sha256"],
                f"source_definition.files.{filename}.reference_supplemental_sha256",
            )
            actual_raw["supplemental_sentence_sha256"] = table(
                file_policy["actual_supplemental_sha256"],
                f"source_definition.files.{filename}.actual_supplemental_sha256",
            )
            comparison[filename] = session.kast_project(
                {"path": os.fspath(definitions.reference / filename)},
                {"path": os.fspath(definitions.actual / filename)},
                reference_raw, actual_raw,
                compatible_sentence_pairs=file_policy["compatible_sentence_pairs"],
            )
    observed = {
        "parsed_reference_sha256": comparison["parsed.json"]["baseline_sha256"],
        "parsed_actual_sha256": comparison["parsed.json"]["actual_sha256"],
        "compiled_reference_sha256": comparison["compiled.json"]["baseline_sha256"],
        "compiled_actual_sha256": comparison["compiled.json"]["actual_sha256"],
        "parsed_sentence_count": comparison["parsed.json"]["sentence_count"],
        "compiled_sentence_count": comparison["compiled.json"]["sentence_count"],
    }
    context.pins.expect(("source_definition", "expected"), observed)
    return replace(definitions, comparison=observed)


def phase_native(context: Context, artifacts: Artifacts, definitions: SourceDefinitions) -> str:
    env = {**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)}
    native_kore = artifacts.native_build / "definition.kore"
    reference_kore = definitions.actual_kore
    comparator = [context.gate, "kore-compare", reference_kore, native_kore, MODULE]
    native_policy = table(context.pins.get("native_comparison"), "pins.native_comparison")
    expected_native_policy_fields = {"status", "label_map", "reference_claims_module"}
    if set(native_policy) != expected_native_policy_fields or native_policy.get("status") != "ready":
        raise GateError("native comparison policy is not the exact ready schema")
    # K's frontend rejects claims in an executable definition, so emit-k
    # writes them to spec.k.  Compile the exact emitted claims as a
    # supplemental spec through the supported kprove --dry-run route, then
    # require the comparator to merge only that one-import/claims-only KORE
    # module.
    execution_source = definitions.actual_execution_k
    labels, claim_source = emitted_claims(artifacts.paths, MODULE, CLAIM_COUNT, gate=context.gate, environment=context.environment)
    if labels != context.pins.get("claim_labels"):
        raise GateError("native supplemental claim order differs")
    spec_module = str(native_policy.get("reference_claims_module"))
    if spec_module != f"{MODULE}-SPEC":
        raise GateError("native supplemental spec module pin differs")
    expected_label_map = {
        f"{spec_module}.{label}": f"{MODULE}.{label}"
        for label in context.pins.get("claim_labels", [])
    }
    if native_policy.get("label_map") != expected_label_map:
        raise GateError("native label map is not the exact 20-claim mapping")
    spec_path = context.workspace / "actual-claims-spec.k"
    spec_path.write_text(
        f'requires "{execution_source.name}"\n\n'
        f'module {spec_module}\n'
        f'  imports {MODULE}\n\n{claim_source}endmodule\n',
        encoding="utf-8",
    )
    spec_temp = context.workspace / "native-spec-temp"
    spec_temp.mkdir()
    spec_kore = context.workspace / "native-spec" / "spec.kore"
    # The claims compile against the actual definition IMP.4 compiled, so the
    # emitted definition.k keys this snapshot as well as the spec.k digest.
    k = context.snapshot(
        "native-claims", ("kprove",), {EMITTED_DEFINITION_INPUT: execution_source},
    )
    process = k.run(
        "kprove/dry-run", "kprove",
        [
            spec_path, "-d", definitions.actual,
            "--spec-module", spec_module, "--dry-run", "--temp-dir", spec_temp,
        ],
        timeout=900,
        reads=(definitions.actual,),
        # kprove writes the claims in a run-dependent order, which kore-canonicalize
        # orders; the comparator reads them as a multiset.
        outputs=(Output(
            spec_kore,
            krs_gate.kore_canonicalizer(
                context.gate, context.workspace / "native-spec-canonical", compact=True,
                environment=context.environment,
            ),
            locate=lambda: unique_file(spec_temp, "spec.kore", "kprove --dry-run"),
        ),),
        streams={"stdout": reduce_kprove_temp},
    )
    if process.returncode != 0 or not spec_kore.is_file():
        raise GateError(f"kprove --dry-run did not emit spec.kore: {compact(process)}")
    comparator.extend(["--reference-claims", spec_kore, spec_module])
    for source, target in table(native_policy.get("label_map", {}), "native label map").items():
        comparator.extend(["--label", f"{source}={target}"])
    result = run(comparator, timeout=600, environment=env)
    expected_summary = (
        "PASS native KORE: reference=1187 native=1187 "
        "reference_injective_withheld=1 native_transport_rewrites=35 "
        "native_selector_contracts=38 native_builtin_definedness_rules=5 "
        "reference_lambda_symbols=0 native_lambda_symbols=0\n"
        "reference: accepted as kk:t35-set-concat-overlap: 1\n"
    )
    require_exact_summary(result, expected_summary, "native comparator")
    return result.stdout.strip()


def unique_file(directory: Path, name: str, producer: str) -> Path:
    """The one file `name` a tool wrote below `directory`, or a missing path when it wrote none."""

    matches = sorted(directory.rglob(name))
    if len(matches) > 1:
        raise GateError(f"{producer} emitted {len(matches)} {name} files")
    return matches[0] if matches else directory / name


def phase_behavior(context: Context, definitions: SourceDefinitions) -> str:
    # The complete plan is deliberately constructed from corpus.json by a
    # separately tested fail-closed adapter.  Importing it here keeps the root
    # runner's ordered process ownership while retaining a small oracle API.
    sys.path.insert(0, os.fspath(HERE / "oracle"))
    import behavior
    adapter = getattr(behavior, "plan_from_manifest", None)
    policy_adapter = getattr(behavior, "term_policies", None)
    if adapter is None or policy_adapter is None:
        raise GateError("oracle behavior manifest adapter is missing")
    reference_policy, actual_policy = policy_adapter(context.pins["behavior"])
    plan = adapter(ROOT, context.corpus, context.pins["behavior"])
    # Corpus files and generated inputs are keyed by their argument digests;
    # both compiled definitions are keyed through their sources.
    k = context.snapshot(
        "behavior", ("kast", "krun"), source_inputs(definitions.actual_execution_k),
    )
    summary = behavior.compare_behavior(
        k=k, workspace=context.workspace / "behavior",
        gate=context.gate,
        reference=behavior.Route(
            definitions.reference,
            reference_policy,
            definitions.reference_failure,
        ),
        actual=behavior.Route(
            definitions.actual,
            actual_policy,
            definitions.actual_failure,
        ),
        plan=plan,
    )
    observed = {
        "parse_count": summary.parse_count,
        "execution_count": summary.execution_count,
        "depth_state_count": summary.depth_state_count,
        "search_count": summary.search_count,
        "rejection_count": summary.rejection_count,
        "failure_count": summary.failure_count,
        "evidence_sha256": summary.evidence_sha256,
    }
    context.pins.expect(("behavior", "expected"), observed)
    context.behavior_evidence = summary.evidence
    return canonical_json(observed)


NATIVE_CLI_CASES = ("while-followed.imp", "stuck-undefined-variable.calc")
"""One finished and one stuck program that IMP.9 also runs through the real `krs run --output json`."""
NATIVE_PROOF_DEPTH = 100
"""The proof bound of every pinned Java proof outcome except `addition-depth-zero`."""
AGREEING_VERDICTS = {
    "proved": ("proven",),
    "incomplete": ("depth-bound",),
    "failed": ("disproved", "failed"),
}
"""The `krs prove` verdicts that agree with each pinned Java proof status."""


def phase_native_run(context: Context, rust_build: RustBuild, artifacts: Artifacts) -> str:
    """Run the corpus and prove every claim through `krs-exec`, against IMP.6's krun evidence.

    Every complete execution, depth state, and bounded search of the behavior
    plan runs through the `krs run` and `krs search` code paths of one gate
    session and must equal krun's normalized result. Two programs also run
    through the real `krs run --output json`, which must print the session's
    report; their stdout digests are pinned. `krs prove` proves every claim
    at the Java proof bound with Z3; each verdict is pinned in
    `native_proof_verdicts` and must agree with the pinned Java status in
    `proof_outcomes`, or be a named known divergence in
    `native_proof_divergences` (the `bmc-loop` claims: upstream
    k-rust/bmc-loop-disproved, reviewed, not a request).
    `native_run_divergences` names the reviewed execution divergences
    (`depth-zero`, see `behavior.compare_native`).
    """

    if context.behavior_evidence is None:
        raise GateError("IMP.6 did not leave krun evidence to compare with")
    sys.path.insert(0, os.fspath(HERE / "oracle"))
    import behavior
    _, actual_policy = behavior.term_policies(context.pins["behavior"])
    plan = behavior.plan_from_manifest(ROOT, context.corpus, context.pins["behavior"])
    gate = context.gate
    definition_ir = artifacts.paths / "definition-ir.json"
    run_divergences = table(context.pins.get("native_run_divergences", {}), "pins.native_run_divergences")
    summary = behavior.compare_native(
        gate=gate, definition_ir=definition_ir, module=MODULE, plan=plan,
        policy=actual_policy, evidence=context.behavior_evidence, divergences=run_divergences,
    )
    env = {**context.environment, "CARGO_TARGET_DIR": os.fspath(context.target)}
    cases = {case.name: case for case in plan.execution_cases}
    cli_digests: dict[str, str] = {}
    for name in NATIVE_CLI_CASES:
        case = cases[name]
        bindings = [
            argument
            for variable, text in behavior.configuration_variables(case.configurations).items()
            for argument in ("-c", f"{variable}={text}")
        ]
        process = run(
            krs_invocation(rust_build.krs).argv("run", case.path, *bindings, "--output", "json"),
            timeout=900, environment=env,
        )
        printed = json.loads(process.stdout)
        if printed.get("schema") != "krs-exec/7" or printed.get("run") != summary.reports[name]:
            raise GateError(f"krs run --output json differs from the session's krs-exec report for {name}")
        cli_digests[name] = sha256_text(process.stdout)
        # The real `krs run` prints the final state as `krun --output pretty` does (its default output, KF-017).
        pretty = run(
            krs_invocation(rust_build.krs).argv("run", case.path, *bindings),
            timeout=900, environment=env,
        )
        if pretty.stdout != context.behavior_evidence["pretty"][name]:
            raise GateError(f"krs run differs from krun --output pretty for {name}: {pretty.stdout!r}")
        cli_digests[f"{name}/pretty"] = sha256_text(pretty.stdout)
    observed = {
        "execution_count": summary.execution_count,
        "depth_state_count": summary.depth_state_count,
        "search_count": summary.search_count,
        "pretty_count": summary.pretty_count,
        "program_count": summary.program_count,
        "evidence_sha256": summary.evidence_sha256,
        "cli_sha256": cli_digests,
    }
    context.pins.expect(("native_run", "expected"), observed)
    # By execution case, the open values k-rust marked in its runs and searches; every case is pinned.
    context.pins.expect(("native_run", "implementation_chosen"), dict(summary.chosen_values))

    outcomes = table(context.pins.get("proof_outcomes"), "pins.proof_outcomes")
    divergences = table(context.pins.get("native_proof_divergences", {}), "pins.native_proof_divergences")
    with krs_gate.Session(gate, environment=z3_environment()) as session:
        session.load(definition_ir, MODULE)
        verdicts = {
            report["claim"].rsplit(".", 1)[1]: report["verdict"]
            for report in session.exec_prove(depth=NATIVE_PROOF_DEPTH)
        }
        [zero] = session.exec_prove(["addition-1"], depth=0)
        verdicts["addition-depth-zero"] = zero["verdict"]
    if set(verdicts) != set(outcomes):
        raise GateError(f"krs prove cases differ from proof_outcomes: {sorted(verdicts)}")
    diverging: dict[str, dict[str, str]] = {}
    for name, verdict in sorted(verdicts.items()):
        java = outcomes[name]["status"]
        if verdict not in AGREEING_VERDICTS.get(java, ()):
            diverging[name] = {"java": java, "native": verdict}
        context.pins.expect(("native_proof_verdicts", name), verdict)
    declared = {
        name: {"java": entry.get("java"), "native": entry.get("native")}
        for name, entry in divergences.items()
    }
    if diverging != declared:
        raise GateError(
            "krs prove and kore-exec disagree outside the named known divergences: "
            f"observed={canonical_json(diverging)}, declared={canonical_json(declared)}"
        )
    proven = sum(verdict == "proven" for verdict in verdicts.values())
    return (
        f"{summary.execution_count} krs run executions, {summary.depth_state_count} depth states, and "
        f"{summary.search_count} krs search sets equal krun; {summary.pretty_count} krs run prints equal "
        f"krun --output pretty and {summary.program_count} krs parse prints equal kast --output program; "
        f"{len(cli_digests)} CLI outputs pinned; "
        f"krs prove: {proven} of {len(verdicts)} proven, {len(diverging)} named known divergences"
    )


def phase_proofs(context: Context, rust_build: RustBuild) -> str:
    proof_pins = table(context.pins.get("proof_outcomes"), "pins.proof_outcomes")
    if len(proof_pins) != 21:
        raise GateError(f"expected 21 proof invocations, found {len(proof_pins)}")
    harness = HERE / "oracle/run_proofs.py"
    if not harness.is_file():
        raise GateError("complete source/native proof harness is missing")
    result = run(
        [
            sys.executable, harness, "--pins", PINS_PATH,
            "--workspace", context.workspace / "proofs",
            "--k-version", lock.k_version(), "--k-commit", lock.k_commit(),
            "--krs", rust_build.krs,
            *context.child_snapshot("proofs"),
        ],
        timeout=7200,
        environment={
            **context.environment,
            "CARGO_TARGET_DIR": os.fspath(context.target),
            "KRS_GATE_BIN": os.fspath(context.gate),
        },
    )
    expected_summary = (
        "PASS IMP proofs: reference_source=21 actual_source=21 "
        "dry_run_specs=21 native_haskell=21 native_unique_claims=20\n"
    )
    require_exact_summary(result, expected_summary, "proof harness")
    return result.stdout.strip()


def phase_compatibility(context: Context, rust_build: RustBuild, artifacts: Artifacts) -> str:
    env = {
        **context.environment,
        "CARGO_TARGET_DIR": os.fspath(context.target),
        "KRS_GATE_BIN": os.fspath(context.gate),
        "KRS_IMP_PROBE_TARGET_ROOT": os.fspath(context.target / "probes"),
    }
    commands = [
        [sys.executable, HERE / "compatibility/stable-names/probe.py", "--krs", rust_build.krs],
        [sys.executable, HERE / "compatibility/diagnostics/rust-expansion/probe.py"],
        [sys.executable, HERE / "compatibility/diagnostics/rust-expansion/lsp_probe.py"],
        [sys.executable, HERE / "compatibility/diagnostics/krs-analysis/probe.py", "--krs", rust_build.krs],
        [
            sys.executable, HERE / "compatibility/diagnostics/k-frontend/probe.py",
            "--spec", artifacts.paths / "spec.k",
            "--sources", artifacts.paths / "sources.json",
            "--authored", HERE / "rust-definition/src/claims.rs",
            "--source-relative-path", "src/claims.rs", "--token", "bool::and",
            "--frontend", "--module", MODULE,
            *context.child_snapshot("frontend-diagnostic"),
        ],
    ]
    # Each probe owns its Cargo target and scratch directories. Reports keep
    # this order.
    groups = [[command] for command in commands]

    def run_group(group: list[list[Any]]) -> list[str]:
        return [run(command, timeout=900, environment=env).stdout.strip() for command in group]

    outcomes = settle_all(
        [lambda group=group: run_group(group) for group in groups],
        worker_count("KRS_IMP_ORACLE_WORKERS", 4),
    )
    reports = [report for outcome in outcomes for report in outcome.get()]
    digest = sha256_text("\n".join(reports))
    if table(context.pins.get("compatibility"), "pins.compatibility").get("policy_version") != 1:
        raise GateError("compatibility policy version differs from 1")
    context.pins.expect(("compatibility", "report_sha256"), digest)
    return f"five live compatibility probes; policy=1; sha256={digest}"


PHASES = (
    "preflight",
    "rust-and-lsp",
    "deterministic-artifacts",
    "source-definition",
    "native-kore",
    "parser-execution-search",
    "bounded-proofs",
    "compatibility-reproduction",
    "native-run-and-proofs",
)
ARTIFACT_PHASES = 3
"""Preflight, the Rust checks, and every emitted artifact; `--artifacts-only` stops here."""


class StopPhases(Exception):
    """End the default gate after its first failed phase."""


PhaseResult = str | RustBuild | Artifacts | SourceDefinitions
T = TypeVar("T", bound=PhaseResult)


def run_phase(
    index: int,
    name: str,
    requires: tuple[str, ...],
    passed: set[str],
    failures: list[tuple[str, str]],
    audit_all: bool,
    function: Callable[[], T],
) -> T | None:
    for dependency in requires:
        if dependency not in passed:
            print(f"SKIP {name}: requires {dependency}", flush=True)
            return None
    try:
        result = function()
    except Exception as error:
        failures.append((name, str(error)))
        print(f"FAIL IMP.{index} {name}: {error}", file=sys.stderr, flush=True)
        if not audit_all:
            raise StopPhases from error
        return None
    passed.add(name)
    detail = result if isinstance(result, str) else result.detail
    print(f"PASS IMP.{index} {name}: {detail}", flush=True)
    return result


def default_target() -> Path:
    """The Cargo target IMP's packages and their collectors build in: `KRS_IMP_TARGET_DIR`, else checkout scratch."""

    return Path(os.environ.get("KRS_IMP_TARGET_DIR", os.fspath(checkout_scratch() / "imp-root-target")))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-all", action="store_true")
    parser.add_argument(
        "--record",
        action="store_true",
        help="run every phase and rewrite the output pins it measured",
    )
    parser.add_argument("--target-dir", type=Path, default=default_target())
    parser.add_argument(
        "--artifacts-only",
        action="store_true",
        help=(
            f"stop after IMP.{ARTIFACT_PHASES}, with every emitted artifact compared to its pin; "
            "skip the source, native KORE, behavior, proof, and compatibility comparisons"
        ),
    )
    add_refresh_argument(parser)
    arguments = parser.parse_args()
    if arguments.artifacts_only and (arguments.record or arguments.audit_all):
        parser.error("--artifacts-only cannot be combined with --record or --audit-all")
    pins = Ledger(PINS_PATH, record=arguments.record, artifacts_only=arguments.artifacts_only)
    corpus = load_json(CORPUS_PATH)
    failures: list[tuple[str, str]] = []
    passed: set[str] = set()
    artifacts: Artifacts | None = None
    with tempfile.TemporaryDirectory(prefix="krs-imp-root-") as temporary:
        context = Context(
            pins, corpus, Path(temporary), arguments.target_dir.resolve(),
            refresh=arguments.refresh_reference, artifacts_only=arguments.artifacts_only,
        )
        context.target.mkdir(parents=True, exist_ok=True)
        try:
            run_phase(1, PHASES[0], (), passed, failures, arguments.audit_all,
                      lambda: phase_preflight(context))
            rust_build = run_phase(2, PHASES[1], (PHASES[0],), passed, failures,
                                   arguments.audit_all, lambda: phase_rust(context))
            artifacts = run_phase(3, PHASES[2], (PHASES[1],), passed, failures,
                                  arguments.audit_all,
                                  lambda: phase_artifacts(context, cast(RustBuild, rust_build)))
            if not arguments.artifacts_only:
                definitions = run_phase(
                    4, PHASES[3], (PHASES[2],), passed, failures, arguments.audit_all,
                    lambda: phase_source_definition(context, cast(Artifacts, artifacts)),
                )
                run_phase(
                    5, PHASES[4], (PHASES[2], PHASES[3]), passed, failures,
                    arguments.audit_all,
                    lambda: phase_native(context, cast(Artifacts, artifacts),
                                         cast(SourceDefinitions, definitions)),
                )
                run_phase(
                    6, PHASES[5], (PHASES[3],), passed, failures, arguments.audit_all,
                    lambda: phase_behavior(context, cast(SourceDefinitions, definitions)),
                )
                run_phase(7, PHASES[6], (PHASES[1],), passed, failures, arguments.audit_all,
                          lambda: phase_proofs(context, cast(RustBuild, rust_build)))
                run_phase(
                    8, PHASES[7], (PHASES[1], PHASES[2]), passed, failures,
                    arguments.audit_all,
                    lambda: phase_compatibility(context, cast(RustBuild, rust_build),
                                                cast(Artifacts, artifacts)),
                )
                run_phase(
                    9, PHASES[8], (PHASES[1], PHASES[2], PHASES[5]), passed, failures,
                    arguments.audit_all,
                    lambda: phase_native_run(context, cast(RustBuild, rust_build),
                                             cast(Artifacts, artifacts)),
                )
        except StopPhases:
            pass
        if not failures:
            for snapshot in context.snapshots:
                try:
                    print(f"PASS IMP reference snapshot: {snapshot.finish()}", flush=True)
                except GateError as error:
                    failures.append(("reference-snapshot", str(error)))
                    print(f"FAIL IMP reference snapshot: {error}", file=sys.stderr, flush=True)
    if failures:
        if arguments.audit_all:
            print("IMP audit blockers:", file=sys.stderr)
            for name, error in failures:
                print(f"- {name}: {error}", file=sys.stderr)
        return 1
    if arguments.artifacts_only:
        print(
            f"PASS IMP artifacts only: IMP.1-IMP.{ARTIFACT_PHASES} passed and every emitted artifact "
            f"matches its pin; comparison layers IMP.{ARTIFACT_PHASES + 1}-IMP.{len(PHASES)} skipped"
        )
        return 0
    pins.finish("IMP complete IMP")
    summary = {
        "krs_schema": lock.krs_ir_schema(),
        "k": {"version": lock.k_version(), "commit": lock.k_commit()},
        "proof_bounds": pins["proof_policy"],
        "artifacts": cast(Artifacts, artifacts).hashes,
        "compatibility_policy": pins["compatibility"]["policy_version"],
    }
    print(f"PASS IMP complete IMP: {canonical_json(summary)}")
    return 0


if __name__ == "__main__":
    entry("IMP setup", main)
