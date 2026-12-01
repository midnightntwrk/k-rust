# Fuzzing test programs: `kink-flow fuzz` and `krust fuzz`

This guide is for an author, a person or an LLM agent, who has a K definition and a test program and wants to do one of three jobs:

- **Kill a survivor.** A mutation of the definition survives because no test program tells it apart from the definition. Find an input on which the two give different results.
- **Reach an unmatched rule.** No test program matches some rule (its run never begins to decide the rule's condition). Find an input whose run does.
- **Cover an open obligation.** `coverage` lists an obligation no test program covers: a guard no program refuted, an operand never seen `false`, a production no step touched, a position no run heated. Find an input whose run covers it.
- **Hit a pattern.** You want a program that gets into some situation (a division by zero about to run, a balance above a limit). Find an input whose run reaches a configuration matching a K pattern.

You do not hand the tool a blank page. You give it a program you already have, with some of its literals marked as *holes*, and the tool searches for hole values that do the job.
That program with its holes is called a *template*.
When the search succeeds, you get the instantiated program (the *witness*), which you add to your tests.

Two commands run these searches:

- `kink-flow fuzz` (crate `kink-flow`) works on a kink flow: a `FLOW.toml` with its programs, a `MUTATIONS.toml`, and a `TEMPLATES.toml` holding your templates. It checks every candidate with kink's own rules, has kink confirm the witness, and prints it as a `[[program]]` table to append to `FLOW.toml`. Use it whenever kink admits your definition.
- `krust fuzz` (crate `k-rust-fuzz`) works on compiled definitions and a campaign file. It runs on any definition `krust kcompile` compiles, including the ones kink does not admit (WebAssembly, KEVM), and it records a witness file you can replay.

The references for every option, field and reason are [kink-flow's README, section "Killing a survivor with `fuzz`"](../kink/crates/kink-flow/README.md#killing-a-survivor-with-fuzz) and [k-rust-fuzz's README](../crates/k-rust-fuzz/README.md).
This guide teaches the jobs and links there for details.

## What the tools do not do

- They do not write programs. Random or grammar-driven programs are nothing a person would write, and you already write the programs. The tool only chooses values for the holes you mark.
- They do not prove that no input exists. "No witness" means none was found within the budget. No input may kill a mutation that keeps surviving, or your template may be unable to show the difference; the tool cannot tell which.
- They do not decide a mutation's status. `kink-flow run` decides it with kink's own oracle, on the program you append. The fuzz searches for a program that `run` will confirm.
- They do not change the definition or its claims.
- They do not search an implementation's code. An input that matters only to an implementation's internals is found by an implementation fuzzer (cargo-fuzz, LibAFL, bolero, proptest) and brought into a corpus with `kink-flow admit`; the site's guide [Fuzzing an implementation](../docs-site/src/pages/verification/implementation-fuzzing.mdx) walks through it.

## Before you start

Build `kink-flow` from the root of k-rust's checkout, in the portable profile recommended for kink's loop: `cargo build --release -p kink-flow --no-default-features` (kink's README, "Using kink-flow").
`krust` and `krust-fuzz` come as release archives, or from source (README, "Install and build"); `krust fuzz` runs the `krust-fuzz` built from the same sources.
Put the executables on your `PATH`.

The examples use two small flows over the IMP language of the K tutorial, kept in the repository:

- `kink/testdata/flow/fuzz/imp`: two programs (`sum`, `primes`), seven mutations of `imp.k` that no program kills, four templates, and a pattern.
- `kink/testdata/flow/fuzz/impu`: three programs that leave three rules of `imp.k` and the strictness of its `!` unmatched, and three templates.

Commands run from the repository root. `kink-flow run` and `kink-flow coverage` write a cache next to `FLOW.toml`, so copy a flow out of the repository before working in it.
Each example shows the command, then the part of its output that matters. Every command prints one JSON document; save it to a file and read it with any JSON viewer.

## Marking holes

A template is a program plus `[[template.hole]]` tables. Each hole names a literal of the program by a `find` text that occurs exactly once and the `literal` inside it, gives its sort, and optionally a range or a list of `choices`.
The hole keys are `krust fuzz`'s `[[hole]]` keys ([Hole declarations](../crates/k-rust-fuzz/README.md#hole-declarations)).
This is the `primes` program with four of its literals marked:

```toml [kink/testdata/flow/fuzz/imp/TEMPLATES.toml]
[[template]]
id = "primes-holes"
program = "primes"

  [[template.hole]]
  name = "M"
  sort = "Int"
  find = "m = 4;"
  literal = "4"
  range = { min = 0, max = 8 }

  [[template.hole]]
  name = "N"
  sort = "Int"
  find = "n = 2;"
  literal = "2"
  range = { min = 0, max = 8 }

  [[template.hole]]
  name = "I"
  sort = "Int"
  find = "i = 2;"
  literal = "2"
  range = { min = 0, max = 8 }

  [[template.hole]]
  name = "T"
  sort = "Int"
  find = "t = 1;"
  literal = "1"
  range = { min = 0, max = 3 }
```

`program = "primes"` takes the text of a `[[program]]` of `FLOW.toml`; `file = "templates/x.imp"` or `text = "..."` give a new program instead.

**Mark every data literal**, operands and initial values included, not only the ones you suspect.
In the trials behind this guide the killing value was usually in a hole the author would not have chosen: `i = 0` below, `t = 0` for another IMP mutation, the dividend `100` of a WebAssembly division.
Holes cost little when they do not matter: the first case runs the program as written (each hole at its literal, the *anchor*), and a witness is shrunk so that every hole it does not need ends at its least value.
They are not free: each one widens the space the search draws from, and a value of an extra hole can take the run off the path that reaches the edited rule (in `primes`, `m = 0` with `n = 2` as written skips the loop that holds the division).

Keep ranges small when the values have no meaning beyond their size (0 to 8 for a loop bound): when every hole has finitely many values and there are at most 4096 assignments, the campaign never repeats one, and once it has tried them all it says `Domain exhausted`.

Some limits of holes:

- A hole holds data, never program syntax. A sort in which programs are written (`AExp`, `Stmt`) is refused, and so is `Id`, since a name refers to a declaration; `allow-refused-sort = true` overrides the refusal for a value you know is data (the `sum-redeclare` template does it for an `Id`), and the values of an admitted program sort are then built from its own constructors.
- Every value is printed into the program and read back. IMP's grammar has no negative literals (`-1` is the unary minus applied to `1`), so a negative value cannot be written at an `Int` hole; the campaign narrows such a hole to start at 0 and warns. Write the minus into the program (`w = -0;` in `straight.imp`) and keep the hole on the digits.
- kink compares a `String` value only when it is ASCII. Generated strings rarely are: `kink-flow fuzz` repairs a refused candidate by replacing its non-ASCII characters, and you can also give the hole ASCII `choices`.
- A value beyond 64 bits is written as a decimal string, for example a range bound `max = "115792089237316195423570985008687907853269984665640564039457584007913129639935"`.

## Kill a survivor

Copy the flow and run the mutation search, so that the fuzz can read which programs witness each mutation:

```sh
cp -r kink/testdata/flow/fuzz/imp /tmp/fuzz-imp
cd /tmp/fuzz-imp
kink-flow run FLOW.toml MUTATIONS.toml > run.json # exit 1
```

```json
{
  "counts": { "killed": 0, "survived": 4, "unknown": 3 },
  "mutations": [
    { "id": "div-guard-dropped", "status": "survived", "witnesses": ["primes"] },
    { "id": "and-true-ignores-rhs", "status": "survived", "witnesses": ["primes"] }
  ]
}
```

It exits 1, a finding, which outranks the 3 of the `unknown` mutations: the survivors are unaccounted; kill them, mark one equivalent with `expect = "survive"`, or waive it with a citation (kink-flow's README, "Every survivor is accounted for").
`and-true-ignores-rhs` rewrites `true && B` to `true` whatever `B` is.
`primes` matches the rule (it is the mutation's witness), but on its input both definitions give the same result.
Fuzz the template built on it:

```sh
cd /tmp/fuzz-imp
kink-flow fuzz FLOW.toml TEMPLATES.toml --template primes-holes --kill and-true-ignores-rhs --mutations MUTATIONS.toml --cases 50 > kill.json
```

```json
{
  "stopped": null,
  "program": { "id": "primes-holes-fz-f377f8ff", "confirmed": true, "premises": [] },
  "attempts": [
    {
      "candidate": {
        "case": "shrunk",
        "kill": "added-end",
        "holes": [
          { "name": "M", "k-text": "1" },
          { "name": "N", "k-text": "0" },
          { "name": "I", "k-text": "1" },
          { "name": "T", "k-text": "0" }
        ]
      },
      "confirmation": { "confirmed": true, "status": "killed", "killer": "primes-holes-fz-f377f8ff" }
    }
  ],
  "action": "append the [[program]] fragment to FLOW.toml…"
}
```

On the shrunk input the mutant ends at a configuration the definition cannot reach, an *added end*: the inner loop's guard `i<=q && 1<=t` meets a true left operand and a false right one, which the mutant reads as true.
A *removed end* is a final configuration the definition reaches and the mutant cannot; an *added end* is one the mutant reaches and the definition cannot.
`confirmation` is kink's own `run`, made on the flow with this program as its only program: it killed the mutation.

`div-guard-dropped` deletes the guard `requires I2 =/=Int 0` of IMP's division rule, so that `I1 / 0` would step to `I1 /Int 0`, which has no value.
It survives, and no template kills it:

```sh
cd /tmp/fuzz-imp
kink-flow fuzz FLOW.toml TEMPLATES.toml --template primes-holes --kill div-guard-dropped --mutations MUTATIONS.toml --cases 50 > guard.json # exit 3
```

```json
{
  "stopped": "budget",
  "program": null,
  "action": "no witness: No witness was found in 50 cases…"
}
```

A rule enters the theory restricted to the instances whose result has a value (the result restriction, `kk:t02-step-successors` `[ruling.kore]` (3)), so the mutant's rule applies at `0 / 0` but its result has no value, and it gives the configuration holding `0 / 0` no successor: that configuration exists and has no successor, as in the definition, where the guard refuses the step, and rewriting goes no further there (`kk:t06-final-configuration`). Both definitions end at that configuration, and both the fuzz and kink compare the mutant's undefined step's configuration as an end, so a mutant whose run ends, defined or not, at the definition's configuration is not killed, and one that ends at another is. (Before the ruling of 2026-11-26 both tools read the undefined step as no final configuration and killed `div-guard-dropped` by a removed end.)
`program.fragment` holds the `[[program]]` table to append (shown for the next example).

### When the template cannot show the difference

`add-becomes-sub` turns IMP's addition into a subtraction. It is `unknown`: both corpus programs match the rule, but in each a loop counter moves by an addition (`n = n + -1;` in `sum`, `n = n+1;` in `primes`), which the mutant turns the other way, so the loop never ends and kink cannot compare the runs.
Fuzzing `sum` does not help:

```sh
cd /tmp/fuzz-imp
kink-flow fuzz FLOW.toml TEMPLATES.toml --template sum-holes --kill add-becomes-sub --mutations MUTATIONS.toml --cases 20 --max-work 2000 > sum.json # exit 3
```

```json
{
  "stopped": "budget",
  "action": "…10 cases stopped at max-work 2000 on the mutant, where the baseline reached all its ends within 161 work at most: the mutant may not terminate on this program…",
  "attempts": [
    { "fuzz": { "totals": { "classes": { "baseline-incomplete": 5, "miss": 5, "work-bound": 10 } } } }
  ]
}
```

The statement in `action` says what went wrong: on 10 cases the mutant ran out of work where the definition had finished, and on 5 more the definition itself did not finish (those are `D = 0`, where `n = n + -0` never decreases, so the advice to raise `max-work` there cannot help).
Raising `--cases` or `--max-work` will not change this; the template has to change.
Write a program in which the edited rule's result goes straight to the end, without a loop:

```sh
cd /tmp/fuzz-imp
kink-flow fuzz FLOW.toml TEMPLATES.toml --template straight-holes --kill add-becomes-sub --mutations MUTATIONS.toml --cases 50 > straight.json
```

```json
{
  "stopped": null,
  "warnings": [{ "kind": "template-not-a-witness" }],
  "program": {
    "id": "straight-holes-fz-602cd8b6",
    "confirmed": true,
    "fragment": "[[program]]\nid = \"straight-holes-fz-602cd8b6\"\ntext = \"\"\"\nint x, y, z, w;\nx = 5;\ny = 1;\nz = x + y;\nw = -0;\n\"\"\"\n"
  },
  "attempts": [
    {
      "candidate": {
        "kill": "added-end",
        "holes": [{ "name": "Y", "k-text": "1" }, { "name": "W", "k-text": "0" }]
      }
    }
  ]
}
```

`template-not-a-witness` says that this program is not among the mutation's witnesses in the last `run`, the programs whose coverage witnesses its edit. That is expected for a new program, and harmless.

### Turning the witness into a test

Append the fragment to `FLOW.toml` and run the mutation again:

```sh
cd /tmp/fuzz-imp
cat >> FLOW.toml <<'EOF'

[[program]]
id = "straight-holes-fz-602cd8b6"
text = """
int x, y, z, w;
x = 5;
y = 1;
z = x + y;
w = -0;
"""
EOF
kink-flow run FLOW.toml MUTATIONS.toml --only add-becomes-sub > run2.json
```

```json
{
  "counts": { "killed": 1 },
  "mutations": [
    { "id": "add-becomes-sub", "status": "killed", "killer": "straight-holes-fz-602cd8b6" }
  ]
}
```

`program.file` suggests a file name if you prefer to write the text to a file and give `file = ...` instead.
When the document lists `premises` (below, [Premises](#premises-findings-you-assume)), add each to `[spec] assume_joined` first.

### Survivors no input kills

`add-commuted` swaps the operands of `+Int`, which changes nothing: no input kills it, and the fuzz ends `budget` however long it runs.
Its status stays `survived`: `equivalent` is only the status of a mutant kink shows to be the specification, one that compiles to the specification's own definition or whose edits only add conditions that hold of every value, and kink shows neither here.
The tool cannot tell a mutation no input kills from a template that cannot show the difference. Read the edited rule: when every input that matches it gives the same result, say so and drop the mutation.
A mutation `run` decides from its edit alone, `unkillable` or `equivalent` with reason `valid-condition`, is refused before any case (refusal stage `mutation`): no search can change a fact of the axioms.

## Reach an unmatched rule

`kink-flow coverage` lists every rule with the programs that match it (`matched_by`) and fire it (`fired_by`), and each rule no program fires as a target, with the fuzz job that looks for a program for it:

```sh
cp -r kink/testdata/flow/fuzz/impu /tmp/fuzz-impu
cd /tmp/fuzz-impu
kink-flow coverage FLOW.toml > coverage.json
```

```json
{
  "families": {
    "rules": { "counts": { "matched": 0, "unmatched": 4, "heating": { "obligations": 10, "fired": 9 } } }
  },
  "targets": [
    { "item": "rule:!__IMP-SYNTAX_BExp_BExp:heat:1", "file": "imp.k", "line": 17,
      "pattern": null, "fuzz": "…--cover 'rule:!__IMP-SYNTAX_BExp_BExp:heat:1'" },
    { "item": "rule:imp.k:47", "file": "imp.k", "line": 47,
      "pattern": "<k> - I1:Int ...</k>", "fuzz": "…--matched imp.k:47" },
    { "item": "rule:imp.k:50", "file": "imp.k", "line": 50,
      "pattern": "<k> ! T:Bool ...</k>", "fuzz": "…--matched imp.k:50" },
    { "item": "rule:imp.k:52", "file": "imp.k", "line": 52,
      "pattern": "<k> false && _:BExp ...</k>", "fuzz": "…--matched imp.k:52" }
  ]
}
```

The rules family also has one heating item per argument position that a `strict` or `seqstrict` attribute names: the compile turns each position into a heating rule, which moves a subterm that is not yet a result to the front of the computation, and the item is covered where some run did so.
`imp.k` has ten such positions (`counts.heating`), and the corpus's runs heat all of them but the operand of `!`, which no program uses, so the fourth unmatched item is that heating rule, `rule:!__IMP-SYNTAX_BExp_BExp:heat:1` on line 17.
Its target has no `pattern`, and its `fuzz` job is `--cover` with the item's id ("Cover an open obligation", below); a program that reaches rule 50 with an operand to evaluate covers it too.

Each authored rule's target has a `pattern`, the rule's left-hand side as a `PATTERNS.toml` pattern, with the sorts the rule's parse inferred for its variables and in the `<k>` cell where the rule runs, so `query` can check whether a program reaches it and `fuzz --pattern` can look for one.
Name the rule by `FILE:LINE`, as a `coverage` target spells it (a label works too, but these rules have none):

```sh
cd /tmp/fuzz-impu
kink-flow fuzz FLOW.toml TEMPLATES.toml --template clamp-holes --matched imp.k:47 --cases 100 > matched47.json
```

```json
{
  "stopped": null,
  "job": { "kind": "matched", "rule": { "file": "imp.k", "start_line": 47 } },
  "program": { "id": "clamp-holes-fz-0b8148cc", "confirmed": true },
  "attempts": [
    {
      "candidate": { "holes": [{ "name": "X", "k-text": "0" }, { "name": "LO", "k-text": "1" }] },
      "confirmation": { "confirmed": true, "status": "matched", "reason": "listed" }
    }
  ]
}
```

Rule 47 is `- I1 => 0 -Int I1`. `clamp` writes `r = -1;` only when `x < lo`, which its literals never made true; `X = 0, LO = 1` does.
The confirmation is kink's `coverage` on the fragment: the program is comparable and listed in the rule's `matched_by`.
`--matched RULE` asks for a program that matches the rule (its run begins to decide the rule's condition, as `matched_by` counts); `--fired RULE` asks for one that fires it (some path takes the rule's step: a step built a successor of the rule that denotes a configuration, as `fired_by` counts; a step whose result was empty, rolled back or undefined does not fire the rule).

Rule 50 is `! T => notBool T`. No hole value of `clamp` matches it, since `clamp` has no `!`:

```sh
cd /tmp/fuzz-impu
kink-flow fuzz FLOW.toml TEMPLATES.toml --template clamp-holes --matched imp.k:50 --cases 100 > matched50.json # exit 3
```

```json
{
  "stopped": "budget",
  "attempts": [{ "fuzz": { "totals": { "classes": { "miss": 100 } } } }]
}
```

The statement suggests more cases or more holes, but the template is what fails here. A three-line program with a `!` matches the rule on its first case, and since its `!` applies to `x <= 3`, which is no result yet, the program's run also heats `!`'s operand and covers that heating item:

```text [kink/testdata/flow/fuzz/impu/templates/bang.imp]
// Flag x when it is not small.
int x, r;
x = 5;
if (!(x <= 3)) { r = 1; } else { r = 0; }
```

```sh
cd /tmp/fuzz-impu
kink-flow fuzz FLOW.toml TEMPLATES.toml --template bang-holes --matched imp.k:50 --cases 100 > matched50b.json
```

```json
{
  "stopped": null,
  "program": { "id": "bang-holes-fz-3feceba6", "confirmed": true },
  "attempts": [{ "fuzz": { "totals": { "cases": 1 } } }]
}
```

kink counts a program as matching or firing a rule only when its run on every path ends in values kink can compare, so the witness must end naturally, on every path, in data.
`--matched` and `--fired` target rewrite rules only: a function's equation is refused before any case (`equation-target`), although `coverage` lists it; its target's job is `--cover` with its id, which looks for a program in whose run the equation gives a result.
Which rules coverage is meant to cover, and which rule targets are not built yet, are stated in [kink's README, section "What coverage covers"](../kink/README.md#what-coverage-covers): an `unmatched` simplification, `symbolic` or ceil equation is out of scope and needs no witness.

## Cover an open obligation

Beside the rules, `coverage` lists the requirements of each guard (each operand seen `true` and `false`, the condition held and refuted), the productions of the specification's own sorts, and the heating rules, and gives each open one a target.
Every such target, but a unique-cause requirement's (a pair of entries covers it, which no one run states), has a `fuzz` job: `--cover` with the obligation's id.
The impu corpus never heats the operand of `!`, never divides by zero (`requirement:imp.k:45:refuted`, the refutation of rule 45's `I2 =/=Int 0`), and never builds `- I`:

```sh
cd /tmp/fuzz-impu
kink-flow coverage FLOW.toml --tier 1 > coverage.json
kink-flow fuzz FLOW.toml TEMPLATES.toml --template bang-holes --cover 'rule:!__IMP-SYNTAX_BExp_BExp:heat:1' --cases 100 > heat.json
```

```json
{
  "stopped": null,
  "job": { "kind": "cover", "item": { "id": "rule:!__IMP-SYNTAX_BExp_BExp:heat:1", "family": "rules", "kind": "heating", "facts": 1 } },
  "program": { "id": "bang-holes-fz-3feceba6", "confirmed": true },
  "attempts": [{ "confirmation": { "confirmed": true, "status": "covered", "reason": "listed" } }]
}
```

The job states the obligation as the facts of a run's records that cover it, any one of which suffices: for a requirement, its operand reached with the missing truth (or the condition held or refuted); for a production, a step that takes it as an operand, inspects it or builds it; for a heating rule or a rule, its step.
The search reads the records `coverage` reads (k-rust's guard outcomes, bindings and steps), and its distance is how near they come to a fact: how far the guard's recorded truths are from the valuation that reaches the operand, or the bound values from the wanted ones; the climb follows it beside blind sampling.
kink's own `coverage` on the fragment confirms the program covers the obligation (`covered`), and, as for a rule job, only a program whose run on every path ends in values counts.
`--refuted RULE` is `--cover` of `requirement:<RULE's name>:refuted`, with `RULE` named as for `--matched`.
A krs front end's field value (`syntax:crate::decode_ld:r=2`) is covered by a run whose instance of the template's sentence binds an encoding the item lists (its `binder`).

## Hit a pattern

A pattern is written in `PATTERNS.toml` as for `kink-flow query`:

```toml [kink/testdata/flow/fuzz/imp/PATTERNS.toml]
[[pattern]]
id = "divzero"
pattern = "<k> _:Int / 0 ~> _ </k>"
```

```sh
cd /tmp/fuzz-imp
kink-flow fuzz FLOW.toml TEMPLATES.toml --template primes-holes --pattern divzero --patterns PATTERNS.toml --cases 50 > divzero.json
```

```json
{
  "stopped": null,
  "job": { "kind": "pattern" },
  "program": { "id": "primes-holes-fz-b92f03bf", "confirmed": true },
  "attempts": [
    { "confirmation": { "confirmed": true, "answer": "hit", "status": "holds" } }
  ]
}
```

The pattern is matched against every configuration the run reaches, on every path, not only at the end, and kink's `query` with this program claimed confirms the hit.
A configuration reached on a real path is a hit even if the program later loops or is cut by the work bound: what follows cannot unmake it.
An invalid pattern is refused before any case (`invalid-pattern`), with k-rust's parse error.

## Budgets and options

`kink-flow fuzz` takes `--cases N` (1000 by default) or `--work W`, `--seed S` (0 by default) and `--max-work N`, the work bound of each run (100000 by default); each run is also bounded by the flow's `[budget] max_depth` and `time_ms`.
The same inputs and seed give the same document, so a small budget and a fixed seed make a job cheap to repeat; the examples above take a few seconds each.
The exceptions are clocks and the stack: a case that a step's time limit (the flow's `time_ms`), a solver `unknown` or a stop for lack of stack decided is outside the determinism contract, counted in the fuzz report's `totals.outside-determinism`, and since every later case depends on the cases before it, a re-run may differ from the first such case on (`totals.first-outside-determinism`, which also counts a candidate whose confirmation the clock stopped and, with the solve proposer, the case proposed after a solve run the clock or the stack stopped; the statement in `action` says so). `--time-limit-ms` and kink's confirmation, which runs under the flow's `time_ms`, are clocks too.
`--one-path` follows one path of the mutant instead of all; `--time-limit-ms T` stops the campaign after `T` ms; `--stack-stops N` ends the search after `N` cases in a row that stopped for lack of native stack (25 by default), since such a case can be no witness and no option bounds the stack; `--no-confirm` skips kink's confirmation (the witness then has `confirmed: false`); `--no-filter` turns off kink's rules inside the campaign; `--assume-joined NAME` adds a premise for this command.

## Choosing a template

The template decides more than the search does.
In trials on IMP, SIMPLE, WebAssembly and KEVM, every mutation some input kills, on a template whose run matched the edited rule and ended on both definitions, was killed within 1 to 25 cases of blind sampling. Every miss came from the template:

- **A loop the mutant never leaves** (`add-becomes-sub` above): the definition finishes and the mutant runs out of work. The statement says "the mutant may not terminate on this program".
- **A masking expression.** `x < y && !(x == y)` gives the same result whether `<` means `<` or `<=`. Write one comparison or connective per line.
- **A discarded value.** `++i;` as a statement throws away the value a mutation of `++` changes; `var j = ++i;` keeps it.
- **A fixed operand.** Truncating and Euclidean division agree when the dividend is a positive constant; mark the dividend as a hole too.
- **Absent syntax.** No value can add a `!` to a program that has none (rule 50 above).
- **A second event that never happens.** A mutant that keeps an exception handler too long shows only if the program throws twice.

So when a survivor survives a template that matches its rule, read the edited rule and write a short program, three to eight lines, in which its result flows straight to the output. Do not just raise `--cases`.
Start from the programs the last `run` lists in the mutation's `witnesses`: the programs whose coverage witnesses the mutant's compiled edit, and the document suggests templates built on them (`template.last_run.suggested_templates`).
A program witnesses an edit confined to a rule's right-hand side or `ensures` only when it applied the rule: a program that only refutes the rule's guard never runs what the rule does. It witnesses any other edit of a rewrite rule (its condition, its left-hand side, an attribute, its deletion) and an edit of an equation's condition when it matched the rule: such an edit changes whether the rule applies. After an edit of the condition or the left-hand side, a program that matched the rule and refuted its old guard can take the edited rule's step. At a state where the rule matched, an attribute edit or a deletion shows only where a program applied the rule or left its guard undecided, since a rule whose guard is refuted takes no step and blocks no lower priority rule wherever it is placed; a program that matched the rule is the closest the recorded coverage comes to those. An attribute edit that raises the rule in its site's trial order (a higher priority, a removed `owise`) can also show at a state where the rule was not tried, and a deletion or an edit that lowers the rule at one where its match was left undecided, which blocks the lower priority rules; the coverage kink records does not name those states (k-rust's `offered` does), so such a program is no witness and runs after the witnesses.
Every program witnesses an edit whose effect is not confined to the edited rule's own steps (an edit of an equation's left-hand side, of an `owise` equation or of a declaration, an inserted or deleted equation, ...), since an equation whose pattern changes can match terms no baseline run tried; the row's `witnesses_global` is then true, and `fuzz` warns `global-witnesses`. A program whose cached coverage is incomplete witnesses every edit ([kink-flow's README](../kink/crates/kink-flow/README.md), `run` step 3).
A mutation `run` decided from the outcome cache, with no compile, still has its `witnesses`: the outcome file keeps the compiled edit of the call that wrote it, and the row lists the programs whose cached coverage witnesses that edit.
A row with neither a compiled edit of its own nor one in the outcome cache (a `baseline-findings` row, say) has `witnesses` `null`, which names no program, not an empty set; the warning `witnesses-not-computed` says so, and no template is suggested.
Avoid a template whose program kink cannot compare (`unusable-template`).

## Reading the document

`kink-flow fuzz` prints one document (version 6). The fields to read first:

- `stopped`: `null` when there is a witness; otherwise why not (table below).
- `action`: the next step, in words. For a search that found nothing it quotes the campaign's statement.
- `warnings`: `{kind, detail}` entries (list below).
- `program`: the witness as a `[[program]]` table (`fragment`), its `id`, a suggested `file`, `confirmed`, and the `premises` it rests on.
- `attempts[0]`: `candidate` (the hole values, the program, the kind of kill), `confirmation` (kink's verdict) and `fuzz`, the full k-rust-fuzz report, with its `totals` (case classes, reasons) and `outcome`.
- `job`: what was run (`kind`, the mutation, rule or pattern, `path_mode`, the witness filter's identity), or why it was refused (`job.refusal` with `stage`, `reason` and `detail`).
- `template.last_run`: what the last `run` said about this template's program and the mutation.

| `stopped` | Meaning | What to do | Exit |
| --- | --- | --- | --- |
| `null` | A witness, confirmed by kink unless `--no-confirm`. | Append `program.fragment`. | 0 |
| `budget` | No witness within the budget. Not a proof of anything. | Read the statement in `action` (below). | 3 |
| `domain-exhausted` | No witness, and every assignment of the holes ran (each hole has finitely many values), so more cases cannot help. | Mark more literals as holes, widen their ranges, or write another template. | 3 |
| `client-refused` | Candidates were found, and kink's rules refused every one of them inside the campaign. | Read the fuzz report's `client-refusals` for kink's reason and remedy; change the template or the hole ranges. | 3 |
| `unconfirmed` | A candidate passed the campaign, and kink's confirmation refused it. | Read `attempts[0].confirmation.cause`; try another seed, template or range. | 3 |
| `assembly-mismatch` | kink assembles the instantiated program to another initial configuration than the campaign ran. | Report it with the document. | 3 |
| `not-comparable` | The definition has findings you have not named, so no end of it can be compared. | See [Premises](#premises-findings-you-assume). | 2 |
| `stack-stops` | No witness, and the last `--stack-stops` cases in a row each stopped for lack of native stack, which no budget bounds. | Read `action`: write a case the mutant ends on, or write the misunderstanding as a mutant that ends, or drop the mutation; never a larger budget. | 3 |
| `equivalent` | The two definitions denote one theory: equal execution digests and equal program assembly. | Drop or change the mutation. | 0 |
| `rejected-out` | Too many hole values were refused (they do not read back, or violate their sort). | Fix the holes. | 2 |
| `time-limit` | `--time-limit-ms` stopped the campaign. | Give it more time or fewer cases. | 3 |
| `aborted` | The campaign could not go on (a solver that does not start, backends that do not rebuild after a crash). | Read `action`. | 2 |
| `refused` | The job was refused before any case. | Read `job.refusal`. | 2 |

The exit status says what to do next, as for every kink-flow command (kink-flow's README, "Exit status"): 0 when the job has its answer (a witness, or `equivalent`), 3 when the search ended without a witness kink accepts (none within the budget or the holes' domain, candidates kink refused, a run of stack stops, or the time limit), and 2 when the job could not be asked (an input, the template or the job refused, hole values the rejection cap stopped, which the holes must be fixed for, a definition that is not comparable, an aborted campaign, or a usage error such as an unknown template, mutation or pattern id). `kink-flow --version` prints its version and k-rust's build and exits 0.

**The statement of a search that found nothing** lists why cases could not decide anything, largest first, with a remedy:

- `Domain exhausted`: every assignment of the holes ran. This template cannot do it.
- "the mutant may not terminate on this program": change the program, not the bounds.
- `baseline-incomplete` with `work-bound`: the definition itself did not finish. Raise `--max-work` only if the program terminates for those values.
- `not-ceil-free` naming a function: an end holds an application of that partial function that is not shown to be defined; avoid the construct.
- `implementation-chosen-value (hook FLOAT.float2int [float-rounding] …)`: the run read a value k-rust chose where the definition leaves it open (the integer a `Float2Int` tie rounds to, here); the hook and the class are named. Choose values or a program whose run does not read it. The classes a run can note ([Implementation-chosen hook values](compatibility.md#implementation-chosen-hook-values); `order` and `item`, the listing order of `keys_list`, `values` or `Set2List` and the member `choice` takes of two or more items, are no marks in a run: there a case stops at the open point `collection-member-order`, `halt-open-point`; so does the case of the letter digits `Base2String` writes, the open point `base2string-letter-case`; the byte map of `Bytes2String` and `String2Bytes` is no mark and no open point, since the settled `kk:t461-bytes-string-char-map` states it):
  - `float-destination`: the result format of a `Float` operation over a binary32 and a binary64 operand, `minFloat` and `maxFloat` (the seven arithmetic hooks of `kk:t145-float-arith-two-formats` are the registry point `float-arith-mixed-formats` there, which no seed changes).
  - `signed-zero`: `minFloat` or `maxFloat` of `+0.0` and `-0.0`.
  - `fresh-name`: the binder names `substOne` chooses.
  - `effect-order`: whether the console effects of an operand that a decided `andBool`, `orBool`, `impliesBool` or `#if` made irrelevant are performed; the hook is the connective's.
  - `float-rounding`: `Float2Int` at a tie (the other conversions and the roots are IEEE 754's, [AM-4](amendments.md#am-4-float-conversions-and-roots-round-to-nearest-ties-to-even)).
  - `outside-domain`: a partial hook's value, or its `\bottom`, outside the inputs its description covers: a failed ECDSA recovery, a BN128 sum, product or pairing of a non-point, a search from outside the string, an out-of-range list update, and the other sites of [Hook values at the edges of their domains](compatibility.md#hook-values-at-the-edges-of-their-domains).
  - `literal`: a rule or equation applied or attempted that holds a literal whose element the literal rules leave open (a machine integer its width cannot hold; every `Float` literal names one element, [AM-8](amendments.md#am-8-a-float-literal-is-its-rational-correctly-rounded)); the hook is the sentence's `UNIQUE_ID`, or the literal itself for one in the input.
  - `fresh-association`: the run applied a rule with two or more `!` variables, and which of them gets which fresh value is the compiler's choice (or a rule that sets `<generatedCounter>` in a form k-rust cannot read as an advance by zero or one, which it marks too); the hook is the rule's `UNIQUE_ID` (64 hex digits). Choose values or a program whose run does not apply that rule.
- `client-refused`: kink's rules refused the hit; see `client-refusals`.

A run without a mark is evidence because k-rust marks every value it chooses where the definition leaves it open; a test-only chooser in k-rust checks this by computing another admitted value at every site of every class but two (`literal`, whose marks are its only record, and `effect-order`, which is no value), except two sites (`String2Token` of a text naming no element of its sort, and the matcher's refutation of a list-update pattern), and requiring every unmarked run to stay the same ([Marks in executions](compatibility.md#marks-in-executions)).

The reasons are counted in the fuzz report's `totals.unsupported-reasons` and `totals.baseline-incomplete-reasons`, and the hooks behind them in `totals.unsupported-hooks` and `totals.baseline-incomplete-hooks` ([Why a case is unsupported](../crates/k-rust-fuzz/README.md#why-a-case-is-unsupported)).

**Warnings** are information, not refusals:

- `template-not-a-witness`, `no-witness`: in the last `run` this template's program does not witness the mutant's edit, or no program does. Expected for a new program.
- `global-witnesses`: the mutant's edit is not site-local (an equation's left-hand side or attribute, a deleted or inserted equation, a declaration, ...), so in the last `run` every program is a witness by default, the template's among them, not because its coverage reaches an edited rule: a changed pattern can match terms no baseline run tried. Prefer a template whose program reaches the edited rule, one that `coverage` lists in the rule's `matched_by`.
- `witnesses-not-computed`: the last `run` neither compiled the mutant nor found its compiled edit in the outcome cache (a `baseline-findings` row, say), so the row's `witnesses` are `null`: it names no program to start from and no template is suggested. This is not the empty set `no-witness` reports. The detail gives the row's reason.
- `unusable-template`: the template's program is not comparable in the last `run`, or kink refuses its input. Choose another.
- `already-killed`, `stale-run-document`: the last `run` killed the mutation already, or was made for another specification.
- `client-refused`: kink's rules refused some candidates, counted per cause.
- `crash`: k-rust or k-rust-fuzz failed on a case (a defect to report; the case kills nothing). The fuzz report's `crashes` holds the case.
- `stack-stop`: the last `run` left the mutation `unknown` with reason `stack-stop`, so a case on which the mutant recurses the same way is no witness either; the search ends after `--stack-stops` such cases in a row.
- `not-ceil-free`: a case ended on an application of the named function that no equation evaluates and whose definedness k-rust does not show, so the case was not judged. On a mutant from which kink withdrew the function's `total` claim (`job.claims.removed`), it is often the application the narrowed equation leaves open: choose hole values whose runs avoid it.
- `witness-not-terminating`: the pattern witness's run of every path was cut by `--max-work`, the depth bound or a clock. It reaches the pattern, but as a test it may never end, so every `run` and `coverage` runs it to the budget. Prefer hole values or a template whose run ends.
- `time-limit-scope`: `--time-limit-ms` bounds the campaign, not the setup before it.

## What kink refuses, and why

kink kills a mutation only by comparing final configurations as values that mean the same thing in every model of the definition. The fuzz refuses a candidate that `run` could not use, at three points.

Final configurations are compared without the content of the `<generatedCounter>` cell, which only counts the fresh values (`!X`) minted so far: a mutant that only mints more values is not killed, while one whose fresh values reach a cell of the configuration is. A run through a rule with two or more `!` variables rests on how the compiler numbered them, so it is no evidence (`implementation-chosen-value`, class `fresh-association`).

**Before any case** (exit 2; `stopped` is `refused` or `not-comparable`):

- The specification itself, as `kink-flow check` reports it: one whose declarations kink's census flags (stage `declaration-census`, reason `vi-t13`), and one the representation gate refuses (stage `representation`: a token-creating hook into a builtin or hooked sort, `G-T`; a String token with two readings, `G-S`; a non-canonical literal of a sort hooked `INT.Int` under another name, `G-I`). Float and MInt literals of a hooked sort are admitted: k-rust stores each as the canonical text of its value, so a respelled literal is the same element in every rule k-rust applies. An end that holds a Float or MInt value is not compared yet, and a test state may not hold one. The census reads blockchain-k-plugin's `krypto.md` (pinned) as the reference for its hooks, so KEVM, upstream or KRS-emitted, passes `declaration-census` and is admitted. Since rtb2 RTB2-1 a definition that applies one of the `KRYPTO`, `HASH` or `SECP256K1` hooks k-rust evaluates is not excluded for it: k-rust's crypto contract determines their values but the ones `krypto.md` leaves open (`outside-domain`: an ECDSA failure value, a BN128 sum, product or pairing off the points), which a run that reads one lists on `implementationChosenValues`, so only that run is excluded (`implementation-chosen-value`, below). A definition whose rules apply a hook the census still reads is excluded whole (`implementation-chosen-hook`, so `kink-flow fuzz` refuses it at stage `exclusions`, below): upstream KEVM applies `String2Bytes`, so use `krust fuzz` for it (below).
- A mutation `run` decides from its edit alone (refusal stage `mutation`, reason the status): `unkillable`, an edit that only weakens the specification, or `equivalent` with reason `valid-condition`, an edit that only adds conditions that hold of every value. No case can change either.
- A mutation `run` refuses: `invalid-mutation` (the mutation does not resolve), `equivalent`, `not-admitted` (kink did not admit the mutant for judging: it does not compile, or k-rust's critical-pair check does not show its equations to have a model: `inconsistent-mutant` when it shows two of them to give one function two values, and `consistency-open` when it could not decide whether they agree), or claims it cannot remove.
- A definition exclusion on either side (`job.refusal.stage` is `exclusions`): a construct whose result k-rust chooses or reads in one of several ways K allows (an implementation-chosen hook, an equality condition, a stack stop in the load). The exclusion names it. A rule whose result depends on whether a backend skips an undefined operand of a short-circuit operator is no definition exclusion: kink judges each run by k-rust's list of the operands that run read, so the job runs, and the witnesses are confirmed by their own runs.
- A mutant that parses the template differently (`mutant-assembly-differs`), for example after an edit of a `[macro]` rule.
- A template whose own input the witness filter excludes (`initial-state-excluded`): it applies an implementation-chosen hook, or a function whose value depends on a short-circuit reading, which the filter reads without a run's list and so refuses in every candidate that keeps the template's text outside its holes (with `--no-filter`, kink's confirmation judges such a witness by its runs' lists).
- Findings no name assumes (`not-comparable`, below).
- For a rule job (`--matched`, `--fired`), a rule that is no rewrite rule (`equation-target`, `no-coverage-signal`) or that names nothing (refusal stage `rule`); for a pattern, an invalid pattern.

**Inside the campaign.** Unless `--no-filter` is given, every candidate is judged by kink's own rules before it is offered: the initial state's exclusions, each side's undefined steps, kink's test of every end as a value (TV-01), and, for a removed end, whether the mutant's run fits kink's work budget (`[budget] work_factor`).
A refused candidate is no witness, and the search goes on. Each cause is counted (the warning `client-refused`) and its first case kept in the fuzz report's `client-refusals`, with kink's detail and remedy.
A candidate refused only because a `String` end is not ASCII is repaired: its non-ASCII characters are replaced by ASCII letters or digits, keeping lengths and distinctness, and the witness records the refused case it came from (`repaired-from`). A value kink refuses whatever it holds (`Float`, `MInt`) cannot be repaired; a `Bytes` value is compared since kink27 R5-BYTES-ENDS.
With `--no-filter` such candidates reach the confirmation, which refuses them, and the job stops `unconfirmed`.

**At confirmation** (`stopped: unconfirmed`). Some of kink's judgement is not repeated inside the campaign: the work budget for an added end, kink's own clocks and stack, leaf differences that come from kink's run options (`max_depth`), which match a query finds first, and per-candidate assembly. A refused candidate is never offered.

## Premises: findings you assume

To compare two ends as different values, the definition must not identify them, and an equation pair that gives one input two results identifies those results, and through them possibly other terms.
So before any case, each definition's full critical-pair check runs; a finding it reports makes no end of that definition comparable, and the job is `not-comparable`, listing every finding with its `name` and whether it is **genuine** (the check found an input with two results) or undecided.

You can name an undecided finding to read the definition as if it did not hold: `--assume-joined NAME` for one command, `[spec] assume_joined` in `FLOW.toml` for every command, `NAME` as the document prints it (its kind, its sentences and a digest of the compiled sentences, `root:A,B#D`; no position, so an edit elsewhere leaves it). Every verdict then holds for that reading only. A genuine finding's name is refused (`decided`): its premise would be known to be false.
Fix a genuine finding in the definition when you can. A pattern job reads no compared end and takes no name.

## `krust fuzz` on its own

Use `krust fuzz` when kink does not admit the definition, when you have a mutant as a K file rather than a `MUTATIONS.toml` edit, or when you want a property checked without kink.
It needs both definitions compiled with `krust kcompile`, the program, and a campaign file holding the holes (the same keys as a template's) and, optionally, the target and options ([Command line](../crates/k-rust-fuzz/README.md#command-line)).
By default it follows one path of each run (k-rust's first applicable rule at each step; for a kill, the mutant's, while the definition always runs on all paths); `--all-paths` explores every path, as `kink-flow fuzz` does.

The fixture `crates/k-rust-fuzz/tests/data/imp-diff` holds the same IMP and some of its mutants as K files. `div-guard-dropped` is no kill here, for the reason above (both definitions end where the program divides by zero), so the example kills `and-true-ignores-rhs`, which rewrites `true && B` to `true` whatever `B` is:

```sh
cp -r crates/k-rust-fuzz/tests/data/imp-diff /tmp/fuzz-krust
cd /tmp/fuzz-krust
krust kcompile imp.k -m IMP -o imp-kompiled
krust kcompile imp-and-true-ignores-rhs.k -m IMP -o mutant-kompiled
cat > primes.toml <<'EOF'
definition = "imp-kompiled"
program = "primes.imp"
seed = 0
cases = 100

[options]
max-work = 20000

[[hole]]
name = "M"
sort = "Int"
find = "m = 4;"
literal = "4"
range = { min = 0, max = 8 }

[[hole]]
name = "N"
sort = "Int"
find = "n = 2;"
literal = "2"
range = { min = 0, max = 8 }

[[hole]]
name = "I"
sort = "Int"
find = "i = 2;"
literal = "2"
range = { min = 0, max = 8 }

[[hole]]
name = "T"
sort = "Int"
find = "t = 1;"
literal = "1"
range = { min = 0, max = 3 }
EOF
krust fuzz --campaign primes.toml --mutant mutant-kompiled --witness witness.json
```

```text
witness found
cases: 25, work: 11122 (hit 1, miss 19, stuck 5)
shrunk witness:
  M = 1
  N = 0
  I = 1
  T = 0
kill: added end (the mutant reaches an end the baseline cannot)
```

The summary goes on with the program, each side's ends as K text, and a `krust krun` line per side that re-runs it. `--json` prints the report instead, and `--report FILE` writes it.
The witness file records the campaign as resolved and the report. Replay checks that the definitions and program are the ones recorded, then re-runs the first and the shrunk witness:

```sh
cd /tmp/fuzz-krust
krust fuzz --replay witness.json
```

```text
first witness: reproduced
shrunk witness: reproduced
```

Replay compares the whole witness, the program, the krun lines and each side's work included, each crash's values, program and krun line, and the report's fields fixed before any case (the definition findings, the sort overrides, the normal end, the load records and the warnings the campaign starts with), so an edit of any of them does not reproduce.
It cannot certify what the campaign's search recorded, since it runs only the recorded cases: the totals, the statement, the other warnings, the incidental findings, each crash's phase, case, count, re-runs and shrunk values, a repaired witness's `repaired-from`, the witness filter's identity and the proposers' parameters. Its last line says so.
The identity names the k-rust-fuzz build by its sources, a comment included, so a witness kept across commits replays only with `--force` (status 3 when its cases reproduce), or is found again.

`krust fuzz` exits with 0 for a witness (with `--replay`, when every case reproduced), 1 for none: no witness within the budget, `Domain exhausted`, `equivalent`, `not comparable`, the rejection cap or an aborted campaign (with `--replay`, a case that did not reproduce), 2 on an error (a usage error, a refused campaign or replay, an unreadable input or environment variable), and 3 for a replay forced past identity mismatches (`--force`) whose cases reproduced, which confirms nothing the file claims.
The two commands agree where their meanings agree: 0 for a witness, 2 for a refused campaign or a usage error. `kink-flow fuzz` follows kink's convention, where a search that ended without a witness has no answer: it is 3 there and 1 here; `equivalent`, which proves no input kills the mutation, is 0 there and 1 here; and `not-comparable` and an aborted campaign, which ask nothing, are 2 there and 1 here.

The same campaign file serves the other jobs; flags override it. A pattern matched at any state:

```sh
cd /tmp/fuzz-krust
krust fuzz --campaign primes.toml --pattern '<k> _:Int / 0 ~> _ </k>' --at any-state
```

```text
witness found
cases: 2, work: 1261 (hit 1, miss 1)
```

A rule named by its position, as kink's `coverage` prints it:

```sh
cd /tmp/fuzz-krust
krust fuzz --campaign primes.toml --reach-rule imp.k:52 --run-to-completion
```

```text
witness found
target rule: imp.k:52 unique id aad2bcfd509bccd60d7e25b0eec1c400a385c8a8ddd49c668f15f83eeac44567
```

A rule witness becomes a test only when its program ends cleanly: `--run-to-completion` asks for a natural end, and by default also that the end be data; `--comparable` asks for every path to end in data, the configuration before an undefined step included, which is an end with no successor; kink also accepts an undefined step from a configuration that exists but is not data, so this is the stricter reading.

### Not comparable, and naming findings

`crates/k-rust-fuzz/tests/data/r3-plainq` is a definition with the equations `q(_) => a` and `q(_) => bb` of a total function `q`, and a mutant that stores `bb` where the definition stores `a`:

```sh
cp -r crates/k-rust-fuzz/tests/data/r3-plainq /tmp/fuzz-pq
cd /tmp/fuzz-pq
krust kcompile b.k -m PQ -o b-kompiled
krust kcompile m.k -m PQ -o m-kompiled
cat > go.toml <<'EOF'
definition = "b-kompiled"
mutant = "m-kompiled"
program = "go.pgm"
cases = 4

[[hole]]
name = "N"
sort = "Int"
literal = "3"
EOF
krust fuzz --campaign go.toml # exit 1
```

```text
not comparable: no case can be judged
baseline critical-pair findings: 1 genuine, 0 undecided
  [genuine] b.k:16:3 and b.k:17:3
    name: root:id:612f2407e44180b7f48c12d4d2c97430593daca029a1484e87313f7a1464a88a,id:7854a591a1983a3705a3bb41a04a5434b18b57e4c78770a85140b1d147dbbdac#20cb20ef4ad323cf7d90ef03a8b6b289
    instance: at q ( 0 ) both equations apply; its two normal forms: a and bb
```

`q(0)` equals both `a` and `bb`, so in every model of the definition `a` and `bb` are equal, and the mutant's end `bb` is no different from the definition's `a`. The refusal is right.
So is the refusal of the finding's name: `--assume-joined` with it stops the campaign (exit 2) with the reason `decided`, since a genuine pair's premise is known to be false of the definition as written. Fix such a pair in the definition.

A finding the check cannot decide is another matter. `crates/k-rust-fuzz/tests/data/r4-empty` has `f(_) => a` beside `f(_) => bb` over a sort `S` with no element: no ground input applies `f`, so the pair is undecided. Naming it with `--assume-joined NAME`, `NAME` as the summary prints it, makes the campaign read both definitions as if the pair joined, and a warning states the premise. One name covers both sides: a name is the finding's kind (`root:`), its sentences (each by its K label, here `id:` and its `UNIQUE_ID`, since the rules are unlabelled) and a digest of the compiled sentences (`#` and 32 hexadecimal digits), never a position, so the mutant's edit of another rule leaves it. Label the rules (`rule [f-a]: f(_) => a`) and the name reads `root:RE.f-a,RE.f-b#...`; a reformatting or a line inserted above leaves it, and an edit of either equation refuses it with the new name to review (`changed`).
A kill under a premise holds for the definition read that way only: whether that reading serves your purpose is your decision, and the report states it. On WebAssembly's `test.md` the check reports two genuine `getOrDefault` pairs (a lookup at index -1 has two results, although no WebAssembly program looks up a negative index), whose names are refused, and two undecided ones.

### Definitions kink does not admit

On WebAssembly and KEVM, compile the definition and the mutant with `krust kcompile` and write a campaign file over a program of the language.

- A pattern target needs no premise and works as written.
- A kill, or a rule target with `comparable`, stops `not-comparable` until you name the undecided findings listed (a genuine one's name is refused), and then holds for that reading only.
- Mark every literal, operands included: the WebAssembly kill of a mutant that divides with `divInt` in place of truncating division needed a hole on the dividend, since the two agree on a positive dividend.
- KEVM's test driver ends naturally only when the test's `post` block matches the final state; otherwise the run gets stuck at its `check`. A test whose expected storage is `0x2a` and whose code stores `CHAINID` is hit only at `CHAINID = 42`; the other cases are `stuck`, and the summary reports the first as an incidental stuck case.
- A case whose run reads a value k-rust chooses is `unsupported` with `implementation-chosen-value`, and the summary names the hook. A case whose run lists a collection of two or more items, as a KEVM test storing several slots does with `Set2List`, is at the open point `collection-member-order`. Under strict readings it stops there and is `unsupported` with `halt-open-point`. Under the default reading the run records `value-order` only where the collection is closed and its members are constructor-like `KItem`s; at any other collection (another element sort, a symbolic member, an opaque rest) the listing stays unevaluated as a defined value (`Unspecified`, `defined: true`), recording nothing ([compatibility.md](compatibility.md#backend-scope), `collection-member-order`). This follows from the semantics of the point; KEVM was not re-run after it landed.

## Checklist for an agent

1. Run `kink-flow run` (kill) or `kink-flow coverage` (`--matched`, `--fired`) first, and pick the job from the document: a `survived` or `unknown` mutation, or an `unmatched` rule by `FILE:LINE`.
2. Template: start from a program in the mutation's `witnesses` (or one near the rule). Mark every data literal, with small ranges.
3. Run with a small budget and a fixed seed: `--cases 50` to `300`, `--max-work 20000`, default `--seed 0`.
4. `stopped: null`: append `program.fragment` (and any `premises` to `[spec] assume_joined`), run `kink-flow run --only ID` or `coverage`, and check the status.
5. `stopped: budget` or `domain-exhausted`: read `action`. `Domain exhausted`, "may not terminate", or 100 % `miss` with no progress means: write a new three-to-eight-line program in which the edited rule's result reaches the end directly. Then consider whether any input can kill the mutation. `stopped: stack-stops` means the mutant recursed without end on the last cases: write a case it ends on, or write the misunderstanding as a mutant that ends, or drop it.
6. `client-refused` or `unconfirmed`: read the cause; change the template or ranges (ASCII strings), or try another seed.
7. `not-comparable`: do not name findings by reflex. Name one only if you accept it as a premise, and say so beside the test.
8. Never claim that no input kills a mutation, or that a rule is unreachable, because the fuzz found nothing; say what you tried.

## How this guide is checked

Every command in this guide runs as written in two tests: `kink/crates/kink-flow/tests/guide.rs` runs the `kink-flow` blocks and `crates/k-rust-fuzz/tests/cli.rs` the `krust` blocks, each in a scratch directory standing for `/tmp`.
Each JSON block after a command must be contained in the document the command printed (strings with `…` match by the text they show), each `text` block's lines must appear in its output in order, and each block titled with a file must quote lines of that file.
