#!/usr/bin/env python3
"""Patterns-and-functions feature gate: `name @ pattern` (KF-029), `A | B` (KF-030), `k::matches!` (KF-031), `let` blocks (KF-032), function contexts (KF-025), and the function shorthand and equation tables.

Each fixture package runs natively through k-rust and through Java K, and
the outcomes must agree:

- `aliases`: `name @ pattern` is K's `#as`. A readable clause
  `Dup(p @ Pair(a, b))` reuses the matched pair, so `dup(pair(1, 2))` is
  `pair(pair(1, 2), pair(2, 1))`; a `cells!` rule whose binder list declares
  the alias before the binders inside it turns `wrap(pair(1, 2))` into
  `pair(1, pair(1, 2))`; an equation that aliases the tail it returns makes
  `rest(cons(1, cons(2, nil)))` `cons(2, nil)`, and its `owise` fallback makes
  `rest(cons(1, nil))` `nil`. The emitted K writes each alias last and
  parenthesised, `( pair ( A:Exp , B:Exp ) #as P:Exp )`; `krs expand` is
  byte-pinned. The same programs run on Java K's LLVM backend from the
  hand-written `reference.k`, with the same outcomes. The native
  `definition.kore` equals the one Java K kompiles from the emitted K;
- `alternatives`: `A | B` is K's `#Or`, always parenthesised and left to
  right. A readable clause `Color(Red() | Green() | Blue())` makes
  `color(green())` `1` and leaves `color(3)` stuck; a readable clause whose
  whole subject is `Red() | Green() | Blue()` makes `red()` `1`; an
  equation `code(( red() #Or green() #Or blue() ))` makes `code(blue())` `1`;
  and `Pick(Pair(x, Red()) | Pair(x, Green()))`, whose alternatives both bind
  `x`, makes `pick(pair(5, green()))` `5`. The programs agree natively, on
  Java K's LLVM backend from the emitted K and from `reference.k`, and on
  Java K's Haskell backend from the emitted K. The native `definition.kore`
  equals the one Java K kompiles from the emitted K: both import only
  `INT-SYNTAX` and `BOOL-SYNTAX`, since no rule uses an Int or Bool
  operation;
- `matches`: `k::matches!(t, P)` is K's `( P :=K T )`, a Bool, with the
  pattern first and always parenthesised. Two readable clauses guarded by
  `k::matches!(e, Pair(_, _))` and its `bool::not` make `isPair(pair(1, 2))`
  `true` and `isPair(3)` `false`; guards `Pair(p @ Pair(_, _), p)` make
  `boxed(pair(pair(1, 2), pair(1, 2)))` `true` and
  `boxed(pair(pair(1, 2), pair(2, 1)))` `false`; the equation
  `twin(E) => ( pair ( X , X ) :=K E )`, whose local binder `x` occurs twice,
  makes `twin(pair(1, 1))` `true` and `twin(pair(1, 2))` `false`; and
  alternatives make `known(unit())` `true` and `known(3)` `false`. The
  programs agree natively, on Java K's LLVM backend from the emitted K and
  from `reference.k` (whose negations use `:/=K`), and on Java K's Haskell
  backend. The native `definition.kore` equals the one Java K kompiles from
  the emitted K, module `KRS-MATCHES`, once `krs-gate kore-compare` names the
  six generated `:=K` lambda symbols by their definitions and uses: the two
  frontends number the lambdas that share hints in different orders;
- `lets`: a block `{ let P = A; B }` is K's `( #let P = A #in B )`, always
  parenthesised, which K defines as `#fun(P => B)(A)`. A readable clause
  `Swap { e } => { let Pair(x, y) = e; Pair(y, x) }` makes `swap(pair(1, 2))`
  `pair(2, 1)`, and an equation whose body has a `let` statement makes
  `swapPair(pair(1, 2))` `pair(2, 1)`; two ascribed lets nest to the right,
  `( #let M:Int = E #in ( #let N:Int = M +Int 1 #in .. ) )`, so `scale(3)` is
  `12`; a `let` that shadows the rule's `e` takes a distinct name, so
  `shadow(1)` is `pair(pair(1, 1), 1)`; and a block as a condition makes
  `positive(5)` `1`. The defined programs agree natively, on Java K's LLVM
  backend from the emitted K and from `reference.k` (which writes
  `#fun(P => B)(A)`), and on Java K's Haskell backend. A refutable pattern
  that fails, `swap(3)` and `swapPair(3)`, and a failed ascription,
  `scale(pair(1, 2))`, make the term undefined on Java K's LLVM backend from
  both sources; natively the failed ascription leaves the generated lambda's
  application stuck (a pinned divergence; upstream
  k-rust/undefined-projection-stuck-leaf, reviewed, not a request), and the
  failed constructor patterns, on which neither the pinned native backend nor
  Java K's Haskell backend terminates, run on Java K's LLVM backend only. The
  native and Java `definition.kore` differ in a pinned divergence (upstream
  k-rust/let-lambda-signature): k-rust lifts a `#let` whose pattern is a
  variable into a lambda whose parameter sort is `K` and which it does not
  declare total, where K's `ResolveFun` takes the least upper bound of the
  pattern's and the argument's sorts and declares the lambda `functional` and
  `total`;
- `contexts`: an equation whose last parameter is
  `k::cells! { bar: Cell(b), baz: Cell(0), .. }: Machine` reads the
  configuration it is evaluated in, K's function context
  `rule [[ barPlus ( N ) => B +Int N ]] <bar> B </bar> <baz> 0 </baz>`.
  A readable rule calling `barPlus(1)` makes `readBar()` `43` from
  `<bar> 42 </bar>`, and `barTwice`, whose equation has no context but calls
  `barPlus` twice, makes `readTwice()` `86`: K threads the hidden
  configuration argument through every caller. The programs agree natively,
  on Java K's LLVM backend from the emitted K and from `reference.k`, and on
  Java K's Haskell backend. The native `definition.kore` equals the one Java
  K kompiles from the emitted K;
- negative fixtures: `ref` on an alias, an alias inside its own subpattern,
  an alias of a `..` remainder, `@` in a result, an alias of a whole rule
  subject, alternatives binding different names, alternatives that can bind
  differently (K's #Or would be ambiguous), `|` in a result, `|` beside a
  `..` remainder, a `k::matches!` name that shadows a rule binder, one read
  once, an `if` guard, std's bare `matches!`, `k::matches!` in a pattern, `@`
  in a `k::matches!` in a result, a pattern whose sort cannot meet its
  subject's, a term block whose result ends in a semicolon, `|`
  and `@` in a `let` pattern, a block in a pattern, a let-bound name used
  outside its block, a `let` pattern whose sort cannot meet its value's, a
  function context without its anonymous `..`, one
  binding `state @ ..`, a context on a `#[k::rule]` or a
  `#[k::simplification]`, a context that is not `k::cells!`, a binder list
  that omits a context binder, a context binder at a sort its cell does not
  have, a context that reads a whole nested cell, and a rule that writes a
  cell a function context reads, beside a rule calling that function (F2
  clause 5), each fail `krs check` with a pinned diagnostic.

The `sugar` package declares functions by `fn` items, with a body as their
one equation or without one, and defines them by `k::equations!` tables; its
emitted K equals that of `sugar-long`, the structs and `#[k::equation]` fns it
stands for, byte for byte, and `byteOf(300)` is `44`, `halfOf(9)` `4`,
`regOf(1)` `rb`, `regOf(-1)` `rhl`, `regOf(9)` `ra` (an `owise` row), and
`pickOf(true, 7)` `7` and `pickOf(false, 7)` `0`, natively and on Java K's LLVM
backend, whose `kompile` accepts the default templates `byte({value})` and
`pick({flag}, {value})`.

The `bits` package decodes SM83-style opcodes with `k::bits!` templates in
`k::equations!` rows, an `#[k::equation]` fn, and `k::rules!` transitions; its
emitted K equals that of `bits-long`, which writes each template's range and
fixed-run guard and its fields' `bitRangeInt` terms by hand, byte for byte once
the generated binder `Bits` of an unnamed template is renamed to `Op`; the
two `kindOf` transitions, whose templates differ in the top bit, pass the
overlap check; and `decodeOf(4)` is `inc rb`, `decodeOf(118)` `halt`,
`decodeOf(65)` `ld rb, rc`, `decodeOf(256)` and `decodeOf(-1)` `unknown`, and
`decodeCbOf(255)` `set 7 ra`, natively and on Java K's LLVM backend. Readable
clauses whose results read fields, with and without `op @`, make `regOf(5)`
`rl` and `regOf(147)` `alu 147 rc`; templates beside an authored top-level
`||` in a table row and an `#[k::equation]` fn, and `k::bits!(opcode, "..")`
tests in a condition and a result, make `edgeOf(56)` `3`, `edgeOf(245)` `13`,
and `edgeOf(112)` `6`. Field modifiers read RISC-V's immediates, signed,
in pieces, scattered, and shifted into place, so that `bits-long` writes
each as a sum of `bitRangeInt` terms times powers of two less the sign bit,
and `immOf` gives ADDI's `-1` and `2047`, SW's `-4`, BEQ's `-8` and `4094`,
LUI's `-2147483648`, and JAL's `-2048` and `1048574`, and `0` for an SW
word with another `funct3`. `krs check` warns that `DecodeCb`, whose templates
cover exactly `0..=255`, has no equation for `DecodeCb(256)`. Two negative
fixtures overlap equations of one function at one priority: SM83-style
`#[k::equation]` fns for HALT and `LD r, r'` without `op != 118`, and a fn
whose template meets a table row's.

Run it from the repository root; `--record` rewrites the measured pins after
every step passes, and `--refresh-reference` reruns Java K instead of
replaying the per-user reference cache.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from support import ROOT, GateError, entry, krs_gate  # noqa: E402
from support.fixture_gate import (  # noqa: E402
    ACCEPTED, JAVA_TOOLS, Emitted, Fixture, FixtureGate, Program, diagnostic_lines,
    java_run_outcome,
)
from support.kdefinition import without_source_comments  # noqa: E402
from support.krs import build  # noqa: E402
from support.packages import check_packages  # noqa: E402
from support.pins import Ledger  # noqa: E402
from support.reference import Key, Pin, Snapshot, add_refresh_argument, repository_inputs  # noqa: E402
from support.tools import target_environment, z3_environment  # noqa: E402


HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "Cargo.toml"
PINS = HERE / "pins.json"
FIXTURES = HERE / "fixtures"
REFERENCE = HERE / "reference.k"

ALIASES = Fixture(MANIFEST, "krs-patterns-functions-aliases")
ALIASES_PROGRAMS = (
    Program("dup", "dup(pair(1, 2))", "accepted", "pair(pair(1, 2), pair(2, 1))"),
    Program("wrap", "wrap(pair(1, 2))", "accepted", "pair(1, pair(1, 2))"),
    Program("rest-long", "rest(cons(1, cons(2, nil)))", "accepted", "cons(2, nil)"),
    Program("rest-short", "rest(cons(1, nil))", "accepted", "nil"),
)
# The hand-written K definition the emitted one must behave like.
ALIASES_REFERENCE = Fixture(MANIFEST, "krs-patterns-functions-aliases-reference")

ALTERNATIVES = Fixture(MANIFEST, "krs-patterns-functions-alternatives")
ALTERNATIVES_PROGRAMS = (
    Program("rgb", "color(green())", "accepted", "1"),
    Program("rgb-stuck", "color(3)", "accepted", "color(3)"),
    Program("primary", "red()", "accepted", "1"),
    Program("code-rgb", "code(blue())", "accepted", "1"),
    Program("pick", "pick(pair(5, green()))", "accepted", "5"),
)
ALTERNATIVES_REFERENCE = Fixture(MANIFEST, "krs-patterns-functions-alternatives-reference")

MATCHES = Fixture(MANIFEST, "krs-patterns-functions-matches")
MATCHES_PROGRAMS = (
    Program("is-pair", "isPair(pair(1, 2))", "accepted", "true"),
    Program("not-pair", "isPair(3)", "accepted", "false"),
    Program("boxed", "boxed(pair(pair(1, 2), pair(1, 2)))", "accepted", "true"),
    Program("unboxed", "boxed(pair(pair(1, 2), pair(2, 1)))", "accepted", "false"),
    Program("twin", "twin(pair(1, 1))", "accepted", "true"),
    Program("not-twin", "twin(pair(1, 2))", "accepted", "false"),
    Program("known", "known(unit())", "accepted", "true"),
    Program("unknown", "known(3)", "accepted", "false"),
)
MATCHES_REFERENCE = Fixture(MANIFEST, "krs-patterns-functions-matches-reference")

LETS = Fixture(MANIFEST, "krs-patterns-functions-lets")
LETS_PROGRAMS = (
    Program("swap", "swap(pair(1, 2))", "accepted", "pair(2, 1)"),
    Program("swap-pair", "swapPair(pair(1, 2))", "accepted", "pair(2, 1)"),
    Program("scale", "scale(3)", "accepted", "12"),
    Program("shadow", "shadow(1)", "accepted", "pair(pair(1, 1), 1)"),
    Program("positive", "positive(5)", "accepted", "1"),
    Program("scale-refuted", "scale(pair(1, 2))", "accepted", "undefined"),
    Program("swap-refuted", "swap(3)", "accepted", "undefined"),
    Program("swap-pair-refuted", "swapPair(3)", "accepted", "undefined"),
)
# Java K's Haskell backend leaves the failed ascription stuck rather than
# aborting, and does not terminate on the failed constructor patterns
# (upstream haskell-backend/let-refuted-constructor-pattern-diverges), so only
# the defined programs run there.
LETS_HASKELL_PROGRAMS = tuple(program for program in LETS_PROGRAMS if program.run != "undefined")
LETS_REFERENCE = Fixture(MANIFEST, "krs-patterns-functions-lets-reference")

CONTEXTS = Fixture(MANIFEST, "krs-patterns-functions-contexts")
CONTEXTS_PROGRAMS = (
    Program("read-bar", "readBar()", "accepted", "43"),
    Program("read-twice", "readTwice()", "accepted", "86"),
)
CONTEXTS_REFERENCE = Fixture(MANIFEST, "krs-patterns-functions-contexts-reference")

SUGAR = Fixture(MANIFEST, "krs-patterns-functions-sugar")
SUGAR_LONG = Fixture(MANIFEST, "krs-patterns-functions-sugar-long")
SUGAR_PROGRAMS = (
    Program("byte-of", "byteOf(300)", "accepted", "44"),
    Program("half-of", "halfOf(9)", "accepted", "4"),
    Program("reg-of", "regOf(1)", "accepted", "rb"),
    Program("reg-of-pair", "regOf(-1)", "accepted", "rhl"),
    Program("reg-of-other", "regOf(9)", "accepted", "ra"),
    Program("pick-true", "pickOf(true, 7)", "accepted", "7"),
    Program("pick-false", "pickOf(false, 7)", "accepted", "0"),
)

BITS = Fixture(MANIFEST, "krs-patterns-functions-bits")
BITS_WARNINGS = (
    "warning[krs::analysis::uncovered-total-function]: total function `DecodeCb` has no equation for `DecodeCb(256)`",
    "warning[krs::analysis::uncovered-total-function]: total function `R8` has no equation for `R8(8)`",
)
BITS_LONG = Fixture(MANIFEST, "krs-patterns-functions-bits-long")
BITS_PROGRAMS = (
    Program("decode-inc", "decodeOf(4)", "accepted", "inc rb"),
    Program("decode-dec", "decodeOf(61)", "accepted", "dec ra"),
    Program("decode-jr", "decodeOf(32)", "accepted", "jr 0"),
    Program("decode-halt", "decodeOf(118)", "accepted", "halt"),
    Program("decode-ld", "decodeOf(65)", "accepted", "ld rb, rc"),
    Program("decode-alu", "decodeOf(128)", "accepted", "alu 0 rb"),
    Program("decode-push", "decodeOf(197)", "accepted", "push 0"),
    Program("decode-rst", "decodeOf(255)", "accepted", "rst 56"),
    Program("decode-nop", "decodeOf(0)", "accepted", "nop"),
    Program("decode-wide", "decodeOf(256)", "accepted", "unknown 256"),
    Program("decode-negative", "decodeOf(-1)", "accepted", "unknown -1"),
    Program("decode-unlisted", "decodeOf(211)", "accepted", "unknown 211"),
    Program("decode-cb-set", "decodeCbOf(255)", "accepted", "set 7 ra"),
    Program("decode-cb-rot", "decodeCbOf(7)", "accepted", "rot 0 ra"),
    Program("kind-low", "kindOf(5)", "accepted", "0"),
    Program("kind-high", "kindOf(200)", "accepted", "1"),
    Program("reg-low", "regOf(5)", "accepted", "rl"),
    Program("reg-high", "regOf(147)", "accepted", "alu 147 rc"),
    Program("edge-jr", "edgeOf(56)", "accepted", "3"),
    Program("edge-jr-other", "edgeOf(40)", "accepted", "0"),
    Program("edge-ld", "edgeOf(112)", "accepted", "6"),
    Program("edge-ld-other", "edgeOf(70)", "accepted", "0"),
    Program("edge-push", "edgeOf(245)", "accepted", "13"),
    Program("edge-push-other", "edgeOf(213)", "accepted", "0"),
    Program("imm-addi-negative", "immOf(4293918867)", "accepted", "-1"),
    Program("imm-addi-max", "immOf(2146435219)", "accepted", "2047"),
    Program("imm-sw-negative", "immOf(4263620131)", "accepted", "-4"),
    Program("imm-sw-other", "immOf(4263616035)", "accepted", "0"),
    Program("imm-beq-backward", "immOf(4263546083)", "accepted", "-8"),
    Program("imm-beq-forward", "immOf(2116063203)", "accepted", "4094"),
    Program("imm-lui-high", "immOf(2147484343)", "accepted", "-2147483648"),
    Program("imm-lui-low", "immOf(305418935)", "accepted", "305418240"),
    Program("imm-jal-backward", "immOf(2149576815)", "accepted", "-2048"),
    Program("imm-jal-forward", "immOf(2147479791)", "accepted", "1048574"),
)
# The hidden binder of an unnamed template, and the long form's name for it.
BITS_HIDDEN_BINDER = ("Bits", "Op")

NEGATIVE = (
    "alias-ref",
    "alias-inside-itself",
    "alias-remainder",
    "alias-in-result",
    "alias-whole-subject",
    "or-unequal-binders",
    "or-ambiguous",
    "or-in-result",
    "or-remainder",
    "or-simplification",
    "matches-shadow",
    "matches-unread",
    "matches-guard",
    "matches-std",
    "matches-lhs",
    "matches-alias-result",
    "matches-sort",
    "let-shape",
    "let-or",
    "let-alias",
    "let-pattern",
    "let-scope",
    "let-sort",
    "context-remainder",
    "context-bound-rest",
    "context-on-rule",
    "context-on-simplification",
    "context-shape",
    "context-binders",
    "context-sort",
    "context-group",
    "context-overlap",
    "bits-halt-overlap",
    "bits-fn-overlap",
    "sorted-binder-overlap",
    "guard-overlap",
)


def materialize(name: str, workspace: Path) -> Path:
    """Copy one negative fixture into the workspace with the facade path filled in."""

    destination = workspace / "fixtures" / name
    shutil.copytree(FIXTURES / name, destination)
    facade = json.dumps(str((ROOT / "crates" / "krs").resolve()))
    for template in sorted(destination.rglob("Cargo.toml.in")):
        manifest = template.read_text(encoding="utf-8").replace("@KRS_CRATE_PATH@", facade)
        template.with_name("Cargo.toml").write_text(manifest, encoding="utf-8")
        template.unlink()
    return destination / "Cargo.toml"


def emitted_fragments(emitted: Emitted, fragments: tuple[str, ...]) -> None:
    source = emitted.source.read_text(encoding="utf-8")
    for fragment in fragments:
        if fragment not in source:
            raise GateError(f"{emitted.fixture.package}: emitted K omits {fragment!r}")


def unspaced(outcome: dict[str, object]) -> dict[str, object]:
    return {
        key: "".join(value.split()) if isinstance(value, str) else value
        for key, value in outcome.items()
    }


def agree_with_reference(
    harness: FixtureGate,
    workspace: Path,
    reference_fixture: Fixture,
    main_module: str,
    programs: tuple[Program, ...],
    observed: dict[str, dict[str, object]],
) -> None:
    """Run `programs` on Java LLVM from `reference.k` and require the observed outcomes."""

    reference_directory = workspace / "reference" / reference_fixture.package
    reference_directory.mkdir(parents=True)
    shutil.copyfile(REFERENCE, reference_directory / "definition.k")
    reference = Emitted(reference_fixture, reference_directory, main_module)
    java = harness._java_outcomes(reference, programs, sort="Exp")  # noqa: SLF001
    for program in programs:
        # reference.k declares no formats, so K prints its terms spaced out.
        if unspaced(java[program.name]) != unspaced(observed[program.name]):
            raise GateError(
                f"reference.k {program.name}: Java K observed {java[program.name]}, "
                f"the emitted definition {observed[program.name]}"
            )


def java_haskell_outcomes(
    harness: FixtureGate, emitted: Emitted, programs: tuple[Program, ...],
) -> dict[str, dict[str, object]]:
    """Kompile the emitted K with Java K's Haskell backend and run `programs` on it."""

    package = emitted.fixture.package
    directory = harness.workspace / "haskell-programs" / package
    directory.mkdir(parents=True, exist_ok=True)
    k = Snapshot(
        f"{harness.label}/{package}-haskell",
        Key(tools=JAVA_TOOLS, inputs=repository_inputs([])),
        workspace=harness.workspace, refresh=harness.refresh,
        pin=Pin(harness.pins, f"{package}-haskell"),
    )
    compiled = harness.workspace / "kompiled-haskell" / package
    kompiled = k.run(
        "kompile/definition", "kompile",
        [
            emitted.source, "--main-module", emitted.main_module,
            "--syntax-module", emitted.syntax_module,
            "--backend", "haskell", "--output-definition", compiled,
        ],
        timeout=900,
    )
    if kompiled.returncode != 0:
        raise GateError(f"{package}: kompile --backend haskell rejected the emitted definition:\n{kompiled.stderr}")
    outcomes: dict[str, dict[str, object]] = {}
    for program in programs:
        path = directory / f"{program.name}.pgm"
        path.write_text(program.text + "\n", encoding="utf-8")
        executed = k.run(f"krun/{program.name}", "krun", ["--definition", compiled, path], timeout=300)
        outcomes[program.name] = {"parse": ACCEPTED, "run": java_run_outcome(executed)}
    print(f"PASS patterns-functions {package} Haskell reference snapshot: {k.finish()}")
    return outcomes


def verify_alternatives(harness: FixtureGate, workspace: Path) -> None:
    """Or-patterns run natively, on Java LLVM from the emitted K and from `reference.k`, and on Java Haskell, and the KOREs agree."""

    harness.check(ALTERNATIVES)
    harness.expand(ALTERNATIVES)
    emitted = harness.emit(ALTERNATIVES)
    emitted_fragments(emitted, (
        "<k> color ( ( red ( ) #Or green ( ) #Or blue ( ) ) ) => 1 ... </k>",
        "<k> ( red ( ) #Or green ( ) #Or blue ( ) ) => 1 ... </k>",
        "<k> pick ( ( pair ( X:Exp , red ( ) ) #Or pair ( X:Exp , green ( ) ) ) ) => X:Exp ... </k>",
        "rule code ( ( red ( ) #Or green ( ) #Or blue ( ) ) ) => 1 [label(",
    ))
    observed = harness.compare(emitted, ALTERNATIVES_PROGRAMS, sort="Exp", kore=True)
    agree_with_reference(
        harness, workspace, ALTERNATIVES_REFERENCE, "ALTERNATIVES-REFERENCE",
        ALTERNATIVES_PROGRAMS, observed,
    )
    haskell = java_haskell_outcomes(harness, emitted, ALTERNATIVES_PROGRAMS)
    for program in ALTERNATIVES_PROGRAMS:
        if haskell[program.name] != observed[program.name]:
            raise GateError(
                f"{ALTERNATIVES.package} {program.name}: Java K Haskell observed "
                f"{haskell[program.name]}, the native and LLVM routes {observed[program.name]}"
            )


def verify_matches(harness: FixtureGate, workspace: Path) -> None:
    """Shape tests run natively, on Java LLVM from the emitted K and from `reference.k`, and on Java Haskell."""

    harness.check(MATCHES)
    harness.expand(MATCHES)
    emitted = harness.emit(MATCHES)
    emitted_fragments(emitted, (
        "requires ( pair ( _:Exp , _:Exp ) :=K E:Exp )",
        "requires notBool ( pair ( _:Exp , _:Exp ) :=K E:Exp )",
        "requires ( pair ( ( pair ( _:Exp , _:Exp ) #as P:Exp ) , P:Exp ) :=K E:Exp )",
        "rule twin ( E:Exp ) => ( pair ( X:Exp , X:Exp ) :=K E:Exp ) [label(",
        "rule known ( E:Exp ) => ( ( pair ( _:Exp , _:Exp ) #Or unit ( ) ) :=K E:Exp ) [label(",
    ))
    observed = harness.compare(emitted, MATCHES_PROGRAMS, sort="Exp", kore=True)
    agree_with_reference(
        harness, workspace, MATCHES_REFERENCE, "MATCHES-REFERENCE", MATCHES_PROGRAMS, observed,
    )
    haskell = java_haskell_outcomes(harness, emitted, MATCHES_PROGRAMS)
    for program in MATCHES_PROGRAMS:
        if haskell[program.name] != observed[program.name]:
            raise GateError(
                f"{MATCHES.package} {program.name}: Java K Haskell observed "
                f"{haskell[program.name]}, the native and LLVM routes {observed[program.name]}"
            )


def verify_lets(harness: FixtureGate, workspace: Path) -> None:
    """Let blocks run natively, on Java LLVM from the emitted K and from `reference.k`, and on Java Haskell."""

    harness.check(LETS)
    harness.expand(LETS)
    emitted = harness.emit(LETS)
    emitted_fragments(emitted, (
        "<k> swap ( E:Exp ) => ( #let pair ( X:Exp , Y:Exp ) = E:Exp #in pair ( Y:Exp , X:Exp ) ) ... </k>",
        "rule swapPair ( P:Exp ) => ( #let pair ( X:Exp , Y:Exp ) = P:Exp #in pair ( Y:Exp , X:Exp ) ) [label(",
        "rule scale ( E:Exp ) => ( #let M:Int = E:Exp #in ( #let N:Int = M:Int +Int 1 #in N:Int *Int M:Int ) ) [label(",
        "<k> shadow ( E:Exp ) => pair ( ( #let E_2:Exp = pair ( E:Exp , E:Exp ) #in E_2:Exp ) , E:Exp ) ... </k>",
        # The ascription is a sort test, which the condition states before the block (NT-37).
        "requires isInt(E:Exp) andThenBool ( #let M:Int = E:Exp #in M:Int >Int 0 )",
    ))
    # A refuted pattern is undefined natively too (k-rust `docs/compatibility.md`,
    # "Refuted local-function patterns"), so every program runs on both routes.
    observed = harness.compare(emitted, LETS_PROGRAMS, sort="Exp", kore=True)
    agree_with_reference(
        harness, workspace, LETS_REFERENCE, "LETS-REFERENCE", LETS_PROGRAMS, observed,
    )
    haskell = java_haskell_outcomes(harness, emitted, LETS_HASKELL_PROGRAMS)
    for program in LETS_HASKELL_PROGRAMS:
        if haskell[program.name] != observed[program.name]:
            raise GateError(
                f"{LETS.package} {program.name}: Java K Haskell observed "
                f"{haskell[program.name]}, the native and LLVM routes {observed[program.name]}"
            )


def verify_contexts(harness: FixtureGate, workspace: Path) -> None:
    """Function contexts run natively, on Java LLVM from the emitted K and from `reference.k`, and on Java Haskell, and the KOREs agree."""

    harness.check(CONTEXTS)
    harness.expand(CONTEXTS)
    emitted = harness.emit(CONTEXTS)
    emitted_fragments(emitted, (
        "rule [[ barPlus ( N:Int ) => B:Int +Int N:Int ]]\n"
        "    <bar> B:Int </bar>\n"
        "    <baz> 0 </baz>\n"
        "    requires 0 <=Int B:Int [label(",
        "rule barTwice ( N:Int ) => barPlus ( N:Int ) +Int barPlus ( N:Int ) [label(",
    ))
    observed = harness.compare(emitted, CONTEXTS_PROGRAMS, sort="Exp", kore=True)
    agree_with_reference(
        harness, workspace, CONTEXTS_REFERENCE, "CONTEXTS-REFERENCE", CONTEXTS_PROGRAMS, observed,
    )
    haskell = java_haskell_outcomes(harness, emitted, CONTEXTS_PROGRAMS)
    for program in CONTEXTS_PROGRAMS:
        if haskell[program.name] != observed[program.name]:
            raise GateError(
                f"{CONTEXTS.package} {program.name}: Java K Haskell observed "
                f"{haskell[program.name]}, the native and LLVM routes {observed[program.name]}"
            )


def verify_aliases(harness: FixtureGate, workspace: Path) -> None:
    """Aliases run natively, on Java LLVM from the emitted K, and from `reference.k`, and the KOREs agree."""

    harness.check(ALIASES)
    harness.expand(ALIASES)
    emitted = harness.emit(ALIASES)
    emitted_fragments(emitted, (
        "<k> dup ( ( pair ( A:Exp , B:Exp ) #as P:Exp ) ) => pair ( P:Exp , pair ( B:Exp , A:Exp ) ) ... </k>",
        "<k> wrap ( ( pair ( A:Exp , _:Exp ) #as P:Exp ) ) ~> Tail:K => pair ( A:Exp , P:Exp ) ~> Tail:K </k>",
        "rule rest ( cons ( _:Exp , ( cons ( _:Exp , _:Seq ) #as More:Seq ) ) ) => More:Seq [label(",
    ))
    observed = harness.compare(emitted, ALIASES_PROGRAMS, sort="Exp", kore=True)
    agree_with_reference(
        harness, workspace, ALIASES_REFERENCE, "ALIASES-REFERENCE", ALIASES_PROGRAMS, observed,
    )


def verify_sugar(harness: FixtureGate) -> None:
    """The function shorthand and equation tables emit the K of their long form, byte for byte, and run natively and on Java LLVM."""

    harness.check(SUGAR)
    harness.expand(SUGAR)
    emitted = harness.emit(SUGAR)
    harness.check(SUGAR_LONG)
    long_form = harness.emit_unpinned(SUGAR_LONG, harness.workspace / "emitted-long" / SUGAR_LONG.package)
    # The comments that name the Rust sources name each package's own items.
    sugar_source = without_source_comments(emitted.source.read_text(encoding="utf-8"))
    long_source = without_source_comments((long_form / emitted.source.name).read_text(encoding="utf-8"))
    if sugar_source != long_source:
        raise GateError(
            f"{SUGAR.package}: the emitted K differs from its long form {SUGAR_LONG.package}"
        )
    emitted_fragments(emitted, (
        'syntax Int ::= "byte" "(" Int ")" [symbol(byte), function, total]',
        'syntax Int ::= "pick" "(" Bool "," Int ")" [symbol(pick), function, total]',
        "rule r8 ( -1 ) => rhl [label(",
        "rule r8 ( _:Int ) => ra [owise, label(",
        "requires Value:Int >=Int 0 [label(",
    ))
    harness.compare(emitted, SUGAR_PROGRAMS, sort="Exp", kore=True)


def verify_bits(harness: FixtureGate) -> None:
    """Bit templates and tests emit the K of their hand-written long form, up to the hidden binder's name, and run natively and on Java LLVM."""

    checked = harness.check(BITS)
    # The coverage lint reads the templates' guards: `DecodeCb`'s four rows
    # cover 0..=255 exactly, so the first argument they miss is 256.
    warnings = diagnostic_lines(checked.stderr)
    if warnings != list(BITS_WARNINGS):
        raise GateError(f"{BITS.package}: krs check warned {warnings!r}, not {list(BITS_WARNINGS)!r}")
    expansion = harness.expand(BITS)
    # `krs expand` writes the long form, naming an unnamed template's value.
    for fragment in (
        "k::term![crate ::Decode(bits)]",
        "k::builtin::int::eq(k::builtin::int::bit_range(bits, 0, 3), 4)",
        "crate::Instruction::Inc(crate::R8(k::builtin::int::bit_range(bits, 3, 3)))",
        "k::term![crate ::Decode(118)]",
    ):
        if fragment not in expansion:
            raise GateError(f"{BITS.package}: krs expand omits {fragment!r}")
    emitted = harness.emit(BITS)
    harness.check(BITS_LONG)
    long_form = harness.emit_unpinned(BITS_LONG, harness.workspace / "emitted-long" / BITS_LONG.package)
    hidden, named = BITS_HIDDEN_BINDER
    sugar_source = without_source_comments(emitted.source.read_text(encoding="utf-8"))
    long_source = without_source_comments((long_form / emitted.source.name).read_text(encoding="utf-8"))
    if f"{named}:Int" not in long_source or f"{hidden}:Int" not in sugar_source:
        raise GateError(f"{BITS.package}: the binders the comparison renames are absent")
    if sugar_source.replace(hidden, named) != long_source:
        raise GateError(
            f"{BITS.package}: the emitted K differs from its long form {BITS_LONG.package}"
        )
    emitted_fragments(emitted, (
        "rule decode ( 118 ) => halt [label(",
        "rule decode ( Bits:Int ) => inc r8 ( bitRangeInt(Bits:Int, 3, 3) )",
        "requires (((Bits:Int >=Int 0) andThenBool (Bits:Int <Int 256)) andThenBool ((bitRangeInt(Bits:Int, 6, 2)) ==Int 0)) andThenBool ((bitRangeInt(Bits:Int, 0, 3)) ==Int 4) [label(",
    ))
    harness.compare(emitted, BITS_PROGRAMS, sort="Exp", kore=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="run the gate and rewrite the output pins it measured")
    add_refresh_argument(parser)
    arguments = parser.parse_args()
    pins = Ledger(PINS, record=arguments.record)
    if pins.get("schema") != 1:
        raise GateError("pins.json is not the schema-1 patterns-functions ledger")

    environment = {**z3_environment(), **target_environment(), "CARGO_TERM_COLOR": "never"}
    krs = build(environment)
    gate = krs_gate.configured_or_build()
    check_packages("patterns-functions", krs=krs, env=environment)

    with tempfile.TemporaryDirectory(prefix="krs-patterns-functions-") as temporary:
        workspace = Path(temporary)
        harness = FixtureGate(
            "patterns-functions", pins, workspace, krs, gate, environment,
            refresh=arguments.refresh_reference,
            divergences=pins.get("known_divergences", {}),
        )

        verify_aliases(harness, workspace)
        print("PASS aliases: dup, wrap, and rest agree natively, on Java LLVM, and with reference.k")

        verify_alternatives(harness, workspace)
        print("PASS alternatives: rgb, primary, code-rgb, and pick agree natively, on Java LLVM, with reference.k, and on Java Haskell")

        verify_matches(harness, workspace)
        print("PASS matches: isPair, boxed, twin, and known agree natively, on Java LLVM, with reference.k, and on Java Haskell")

        verify_lets(harness, workspace)
        print("PASS lets: swap, swapPair, scale, shadow, and positive agree natively, on Java LLVM, with reference.k, and on Java Haskell; the refuted lets are undefined on Java LLVM")

        verify_contexts(harness, workspace)
        print("PASS contexts: readBar and readTwice agree natively, on Java LLVM, with reference.k, and on Java Haskell")

        verify_sugar(harness)
        print("PASS sugar: the function shorthand and equation tables emit their long form's K; byteOf, halfOf, regOf, and pickOf agree natively and on Java LLVM")

        verify_bits(harness)
        print("PASS bits: bit templates and tests emit their long form's K up to the hidden binder's name; decodeOf, decodeCbOf, kindOf, regOf, edgeOf, and immOf agree natively and on Java LLVM")

        for name in NEGATIVE:
            manifest = materialize(name, workspace)
            message = harness.diagnostic(name, Fixture(manifest, f"krs-patterns-functions-{name}"))
            print(f"PASS negative {name}: {message.splitlines()[0]}")

    pins.finish("patterns-functions")
    print("PASS patterns-functions")
    return 0


if __name__ == "__main__":
    entry("patterns-functions", main, errors=(OSError,))
