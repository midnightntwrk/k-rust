# A vending machine: a K flow, feature by feature

This directory is a small K flow (kink-flow's own front end, a K definition and no krs package) that uses kink-flow's newer features together, each declared and commented where it is written:
declared ends, case expectations as K patterns, an `accepts` projection and an `end` projection (one with a `domain`), rule mutations with verdicts per projection, a generated grammar set with a parse negative that kills its row, candidate cases for `admit`, and another implementation of the machine that `compare` judges by acceptance, by K cells its answer states as K text, and by a metric whose baselines `accept` writes.
The walkthrough below runs the commands in the order a corpus author runs them and shows an abridged part of each output, saying what it means and which line of which file causes it.
[`crates/kink-flow/README.md`](../../crates/kink-flow/README.md) is the reference for every field; the sections named below are its.

| File | Content | Feature |
| --- | --- | --- |
| `vending.k` | The definition: a session of `coin`, `slug`, `buy` and `refund` commands, and three functions of the configuration, `served`, `unpaid` and `shortfall`. | the functions the declared ends name |
| `FLOW.toml` | The manifest. | `[[end]]`, `[[projection]]` (`kind = "accepts"` with `domain`, an `end` projection and a `metric` projection), `[[program]] cases`, a parse negative, `[[implementation]]` |
| `cases/*.toml` | Three case documents, each a session and its expected ends. | `[expect] ends`, one with two acceptable ends |
| `malformed/missing-semicolon.vend` | `coin 2 buy 2`: a session with a `;` missing. | `expect = { rejected = "parse" }` |
| `MUTATIONS.toml` | Six rule mutations and one generated grammar set. | `expect` per projection, `grammar = "default"` |
| `candidates/found.toml` | Two candidate cases found elsewhere, outside the corpus. | `admit` |
| `vending.sh` | Another implementation of the machine: an interpreter of one session in POSIX `sh` and `awk`, with no other dependency. | `compare` (`kink-implementation/6`), `accept` |

Every output below is real: [`crates/kink-flow/tests/all/examples.rs`](../../crates/kink-flow/tests/all/examples.rs) follows this file on a fresh copy of the directory, runs each command shown, checks its exit status and checks that each JSON block is contained in the command's document at the JSON pointer its marker names (an object may leave keys out; an array lists every element, or ends in `"..."` where it lists the first ones), and that each line of a text block is a line of the command's `--output text`, in order.
It also checks that each manifest excerpt is the file's text.
A walkthrough that no longer matches the tool fails that test, which is in the kink tier (`examples::kink_tier::the_vending_walkthrough_works_as_written`, `#[ignore = "kink"]`; from the root of k-rust's checkout, `cargo test -p kink-flow --no-default-features --test all -- --include-ignored examples::`).

## Running it

Build kink-flow's portable profile ([`crates/kink-flow/README.md`](../../crates/kink-flow/README.md), "Building"), put `target/release/kink-flow` on your `PATH`, and run each command from this directory.
The commands write the cache `.kink-flow/` here (ignored by `.gitignore`; deleting it is always safe), and step 8's `accept` writes `snapshots/`, the metric's baselines (also ignored, below).
No corpus record (`kink.lock`) is committed: no command below passes `--lock`, so every verdict is computed from the definition, the cases, the cache and, in step 8, the baselines.

The definition is `vending.k`: a session is commands separated by `;` (`syntax Cmds ::= Cmd | Cmd ";" Cmds`), and the configuration holds `<k>`, `<credit>`, `<vended>` (items sold) and `<returned>` (coins given back).
`buy P` has a rule only where the credit covers the price (`requires P <=Int C`), so a run ends at a `buy` the credit does not cover, with that `buy` unrun.
`slug N` has two rules, kept and returned, so a session with a slug has two runs.

## 1. `check`: admit the specification and the cases

<!-- example: run -->
```sh
kink-flow check FLOW.toml
```

The specification is admitted, and with it each `[[end]]`: its label resolves to a function of the configuration returning `Bool` (a label that resolved to nothing, or to a function of other parameters, would refuse it here at stage `ends`).

<!-- example: output /spec -->
```json
{"outcome": "admitted", "stage": null, "reason": null}
```

Each case of `cases/*.toml` is a program whose id is its path (`[[program]] cases = "cases/*.toml"`).
`check` runs nothing, so a case's expectation is `inconclusive` until `coverage` has run it.
The parse negative is `rejected` at `inputs`/`parse`, as its entry states, so its expectation `holds`:

<!-- example: excerpt FLOW.toml -->
```toml
[[program]]
files = "malformed/*.vend"
expect = { rejected = "parse" }
```

<!-- example: output /programs -->
```json
[
  {"id": "cases/exact.toml", "outcome": "ok", "expectation": {"verdict": "inconclusive"}},
  {"id": "cases/short.toml", "outcome": "ok", "expectation": {"verdict": "inconclusive"}},
  {"id": "cases/slug.toml", "outcome": "ok", "expectation": {"verdict": "inconclusive"}},
  {"id": "malformed/missing-semicolon.vend", "outcome": "rejected", "stage": "inputs",
   "reason": "parse", "expectation": {"verdict": "holds"}}
]
```

The document names the three projections as the manifest declares them (`commands`, a metric of the other implementation, is step 7's), and the implementation is one `compare` can run (`ok`):

<!-- example: output /projections -->
```json
[
  {"name": "session", "kind": "accepts", "domain": {"exclude": ["cases/slug.toml"]}},
  {"name": "till", "kind": "end", "compare": ["credit", "vended"]},
  {"name": "commands", "kind": "metric", "metric": "commands", "direction": "lower",
   "relation": "snapshot"}
]
```

<!-- example: output /implementations -->
```json
[{"implementation": "vending-sh", "outcome": "ok"}]
```

## 2. `check --mutations`: resolve the mutation list

<!-- example: run -->
```sh
kink-flow check FLOW.toml --mutations MUTATIONS.toml
```

Every mutation resolves (`ok`), and the generated set `grammar` expands after the written ones:

<!-- example: excerpt MUTATIONS.toml -->
```toml
[[mutation]]
id = "grammar"
grammar = "default"
```

<!-- example: output /mutations -->
```json
[
  {"id": "buy-forgets-count", "outcome": "ok"},
  {"id": "refund-needs-credit", "outcome": "ok"},
  {"id": "buy-needs-surplus", "outcome": "ok"},
  {"id": "buy-guard-dropped", "outcome": "ok"},
  {"id": "refund-keeps-credit", "outcome": "ok"},
  {"id": "slug-always-returned", "outcome": "ok"},
  {"id": "grammar/alternative-without-terminal/VENDING-SYNTAX/seq/1", "outcome": "ok",
   "generated": {"set": "grammar", "form": "alternative-without-terminal", "site": "seq"}}
]
```

`grammar_sets` says what each default form gave.
`alternative-without-terminal` adds a production's text without one of its literals, as a macro of the production, so the mutant's grammar accepts more texts with the same meaning: only `seq`'s `;` can go, since dropping `coin` from `"coin" Int` would leave one nonterminal alone and dropping `refund` would leave nothing, and the form writes no variant of either.
The three regex forms have no site: the only tokens are K's own `INT-SYNTAX`, which is K's grammar, not this definition's.

<!-- example: output /grammar_sets/0/forms -->
```json
[
  {"form": "alternative-without-terminal", "no_rows": null,
   "rows": ["grammar/alternative-without-terminal/VENDING-SYNTAX/seq/1"]},
  {"form": "loosen-regex", "rows": [], "no_rows": {"reason": "no-authored-site"}},
  {"form": "narrow-regex", "rows": [], "no_rows": {"reason": "no-authored-site"}},
  {"form": "drop-anchor", "rows": [], "no_rows": {"reason": "no-authored-site"}}
]
```

No case has run yet, so `check` cannot say whether a case reaches each edited rule, and gives no warning of one; step 3 asks again.
The parse negative is not listed: it runs nothing, so it never has a record.

<!-- example: output /coverage -->
```json
{"decides": false, "without_record": ["cases/exact.toml", "cases/short.toml", "cases/slug.toml"]}
```

The row's `rules` entry shows what the patch writes: the production kept, and beside it the copy without `;` with the macro rule that rewrites the copy to `seq`.

<!-- example: output /mutations/6/rules/0 -->
```json
{"kind": "grammar", "label": "seq", "file": "vending.k", "start_line": 13,
 "before": "Cmd \";\" Cmds [symbol(seq)]",
 "after": "Cmd \";\" Cmds [symbol(seq)]\nsyntax Cmds ::= Cmd Cmds [symbol(seq-kink-without-1), macro]\nrule `seq-kink-without-1`(X0:Cmd, X1:Cmds) => `seq`(X0:Cmd, X1:Cmds)"}
```

## 3. `coverage`: run the baselines; declared ends and expectations

<!-- example: run -->
```sh
kink-flow coverage FLOW.toml
```

Each case runs once on the specification.
Every end now carries the class its declared end's function gives there (`declared`, `declared_by`), and a refused end its reason as K text (`reason_text`):

<!-- example: excerpt FLOW.toml -->
```toml
[[end]]
class = "finished"
function = "served"      # served(TCell): every command ran

[[end]]
class = "refused"
function = "unpaid"      # unpaid(TCell): stopped at a `buy` the credit does not cover
reason = "shortfall"     # the refusal's reason, a function of the same configuration
```

`cases/exact.toml` ends with `<k>` empty, so `served` holds; `cases/short.toml` stops at `buy 2` with a credit of 1, so `unpaid` holds and `shortfall` gives `"short by 1"`; `cases/slug.toml` has one end of each class, one per run of the slug.
Each case's `[expect] ends` is checked against its ends, and every one `holds`.
The parse negative has no run, so its class is `rejected` and it has no ends.

<!-- example: output /programs -->
```json
[
  {"id": "cases/exact.toml", "class": "comparable",
   "ends": [{"declared": "finished", "declared_by": "served", "head": {"text": ".K"}}],
   "expectation": {"verdict": "holds"}},
  {"id": "cases/short.toml", "class": "comparable",
   "ends": [{"declared": "refused", "declared_by": "unpaid", "head": {"text": "buy 2"},
             "reason_text": "\"short by 1\""}],
   "expectation": {"verdict": "holds"}},
  {"id": "cases/slug.toml", "class": "comparable",
   "ends": [{"declared": "finished", "declared_by": "served", "head": {"text": ".K"}},
            {"declared": "refused", "declared_by": "unpaid", "head": {"text": "buy 2"},
             "reason_text": "\"short by 2\""}],
   "expectation": {"verdict": "holds"}},
  {"id": "malformed/missing-semicolon.vend", "class": "rejected",
   "expectation": {"verdict": "holds"}}
]
```

The slug's expectation lists two patterns; it holds because each of the run's two ends matches one of them (a list of patterns is a set of acceptable ends, [kink-flow's README](../../crates/kink-flow/README.md#expectations-of-a-k-flow)):

<!-- example: excerpt cases/slug.toml -->
```toml
[expect]
ends = [
  "<k> .K </k> <vended> 1 </vended>",
  "<k> buy 2 ~> _ </k> <vended> 0 </vended>",
]
```

A pattern is the content of a rule over the final configuration, and the cells it leaves out (`<credit>`, `<returned>` here) say nothing.
Had an end matched neither pattern, the case's `expectation` would be `does-not-hold` with the end and the patterns in `difference`, and `coverage` would exit 1.

No obligation is open, and the five equations of `served`, `unpaid` and `shortfall` are no obligation (`declared_end`): an edit of one of them changes no comparison of two runs (the search compares configurations, and `session` classes both sides' ends by the specification's own functions), so no case could kill such an edit, and none is asked to cover them.

<!-- example: output /families/rules/counts -->
```json
{"fired": 6, "declared_end": 5, "unmatched": 0}
```

<!-- example: output /summary -->
```json
{"programs": 4, "comparable": 3, "covered": 13, "open": 0}
```

With every case's result now cached, `check --mutations` can say which edited rules no case reaches.
Its `coverage` decides: every case that runs has a current record, and the parse negative, which runs nothing, has none to wait for and witnesses no rule.
Every edited rule is matched and applied by some case, so no mutation has an `unmatched-rule` or `unapplied-rule` warning:

<!-- example: run -->
```sh
kink-flow check FLOW.toml --mutations MUTATIONS.toml
```

<!-- example: output /coverage -->
```json
{"decides": true, "without_record": [], "incomplete": [], "detail": null}
```

<!-- example: output /mutations/0/warnings -->
```json
[]
```

## 4. `run --full`: the kill matrix, under each projection

<!-- example: run 1 -->
```sh
kink-flow run FLOW.toml MUTATIONS.toml --full
```

It exits 1: one mutation, `refund-keeps-credit`, survives, and nothing accounts for it (see the rows below).
`--full` runs every comparable case on every mutation instead of stopping at the first kill, so each row lists every killer (`killed_by`) and the document holds the matrix.
A row's own status is the search's, which compares the union of the cells the projections need: `till` names `<credit>` and `<vended>`, and `session` needs every cell, since a run's acceptance is the class of its end, which the declared ends' functions read from the end's cells. So the search compares the whole configuration (`whole-term`):

<!-- example: output /result -->
```json
{"slots": ["exit-stop", "whole-term"], "compared": ["T"], "not_compared": []}
```

Beside it each row has one status per projection (`projections`), which is what the two projections of `FLOW.toml` that judge the definition add (`commands`, a metric the other implementation states, has no specification side, so `run` does not judge it):

<!-- example: excerpt FLOW.toml -->
```toml
[[projection]]
name = "session"
kind = "accepts"
domain = { exclude = ["cases/slug.toml"] }
```

<!-- example: excerpt FLOW.toml -->
```toml
[[projection]]
name = "till"
compare = ["credit", "vended"]
```

<!-- example: output /mutations -->
```json
[
  {"id": "buy-forgets-count", "status": "killed",
   "killed_by": ["cases/exact.toml", "cases/slug.toml"],
   "projections": [{"name": "session", "status": "survived", "killer": null},
                   {"name": "till", "status": "killed", "killer": "cases/slug.toml"}]},
  {"id": "refund-needs-credit", "status": "killed", "killed_by": ["cases/exact.toml"],
   "projections": [{"name": "session", "status": "killed", "killer": "cases/exact.toml"},
                   {"name": "till", "status": "survived", "killer": null}]},
  {"id": "buy-needs-surplus", "status": "killed",
   "killed_by": ["cases/exact.toml", "cases/slug.toml"],
   "projections": [{"name": "session", "status": "killed", "killer": "cases/exact.toml"},
                   {"name": "till", "status": "killed", "killer": "cases/slug.toml"}]},
  {"id": "buy-guard-dropped", "status": "killed",
   "killed_by": ["cases/short.toml", "cases/slug.toml"],
   "projections": [{"name": "session", "status": "killed", "killer": "cases/short.toml"},
                   {"name": "till", "status": "killed", "killer": "cases/short.toml"}]},
  {"id": "refund-keeps-credit", "status": "survived", "killed_by": [],
   "projections": [{"name": "session", "status": "survived"},
                   {"name": "till", "status": "survived"}]},
  {"id": "slug-always-returned", "status": "killed", "killed_by": ["cases/slug.toml"],
   "projections": [{"name": "session", "status": "survived", "killer": null},
                   {"name": "till", "status": "killed", "killer": "cases/slug.toml"}]},
  {"id": "grammar/alternative-without-terminal/VENDING-SYNTAX/seq/1", "status": "killed",
   "killer": "malformed/missing-semicolon.vend", "killer_source": "alone",
   "direction": "mutant-accepts",
   "projections": [{"name": "session", "status": "killed", "direction": "mutant-accepts"},
                   {"name": "till", "status": "killed", "direction": "mutant-accepts"}]}
]
```

Row by row, from the edit and the cases:

- `buy-forgets-count` leaves `<vended>` at 0 after a sale. Every session still ends where it did, so `session` agrees on every case of its domain (survived), and `till` sees `<vended>` 0 where the specification counts the sale, in `cases/exact.toml` and in `cases/slug.toml`, which `till`'s search tries first (killed by `cases/slug.toml`).
- `refund-needs-credit` gives a refund of no credit no rule, so `cases/exact.toml` (`refund` at a credit of 0) ends at `refund`. That end is of neither declared class, a gap, and since the flow declares a `finished` end a gap is a rejection: the specification accepts the session and the mutant rejects it (killed under `session`). Its credit and items sold are those of the specification's end, so `till` survives.
- `buy-needs-surplus` and `buy-guard-dropped` move both the acceptance and the till: killed under both.
- `refund-keeps-credit` survives: the only refund of the corpus is of a credit of 0, where clearing the credit and keeping it agree. It states no `expect` and no waiver names it, so it is unaccounted, and that is why the run exits 1 (kink-flow's README, "Every survivor is accounted for"). To account for it, kill it with a case, mark it equivalent with `expect = "survive"`, or waive it with a citation. Step 5 finds a case that kills it.
- `slug-always-returned` deletes the rule that keeps a slug, so `cases/slug.toml` has only its refused end. That case is the only one that runs a slug, and `session`'s domain leaves it out, so no case of that domain can tell the mutant apart (survived under `session`); `till` compares the sets of ends and sees one end where the specification has two (killed).
- The grammar row is killed by the parse negative, direction `mutant-accepts`: the mutant's grammar parses `coin 2 buy 2` (as `coin 2 ; buy 2`), and the mutant's run alone of it (`killer_source` `alone`; the specification has no run of a text it does not parse) ends at an end where `served` holds, so the mutant accepts a text the specification rejects. A verdict decided by acceptance alone holds under every projection whose domain holds the case.

The mutations that state `expect` are checked against these columns, and each claim holds (a claim the corpus did not bear out would fail `run`, exit 1):

<!-- example: excerpt MUTATIONS.toml -->
```toml
id = "buy-forgets-count"
misunderstanding = "a sale does not count the item sold"
expect = { session = "survive", till = "kill" }
```

<!-- example: output /expectations -->
```json
{"holds": ["buy-forgets-count", "refund-needs-credit", "buy-needs-surplus"],
 "does-not-hold": [], "inconclusive": [], "unaccounted": ["refund-keeps-credit"],
 "waived": [], "lapsed": [], "unchecked": []}
```

The counts per projection, and the matrix of the comparable cases (a case is the sole killer of a mutation no other case kills):

<!-- example: output /projection_counts -->
```json
[
  {"name": "session", "counts": {"killed": 4, "survived": 3},
   "survivors": ["buy-forgets-count", "refund-keeps-credit", "slug-always-returned"]},
  {"name": "till", "counts": {"killed": 5, "survived": 2},
   "survivors": ["refund-needs-credit", "refund-keeps-credit"]}
]
```

<!-- example: output /matrix/programs -->
```json
[
  {"id": "cases/exact.toml",
   "kills": ["buy-forgets-count", "refund-needs-credit", "buy-needs-surplus"],
   "sole_killer_of": ["refund-needs-credit"]},
  {"id": "cases/short.toml", "kills": ["buy-guard-dropped"], "sole_killer_of": []},
  {"id": "cases/slug.toml",
   "kills": ["buy-forgets-count", "buy-needs-surplus", "buy-guard-dropped",
             "slug-always-returned"],
   "sole_killer_of": ["slug-always-returned"]}
]
```

<!-- example: output /survivors -->
```json
["refund-keeps-credit"]
```

## 5. `admit`: judge candidate cases before adding them

<!-- example: run -->
```sh
kink-flow admit FLOW.toml candidates/found.toml --mutations MUTATIONS.toml
```

`candidates/found.toml` is a case document of two named cases, each one candidate with its `provenance`; it is under the corpus root, and no `cases` pattern reads it.
`admit` runs each candidate's baseline as `coverage` would, says what the declared ends make of it (both end where `served` holds: `accepted`), and, with `--mutations`, which mutation each kills under each projection (`kills`) and which of those no corpus case kills there today (`newly_killed`).
It writes nothing: no case, cache entry or report.

`refund-change` (`coin 3 ; refund`) refunds a credit of 3, so under `refund-keeps-credit` its end keeps `<credit>` 3 where the specification's has 0: a kill under `till`, the projection that compares the credit, and the corpus's survivor, so the kill is new.
Both sides still serve the session, so `session` sees no difference.

<!-- example: output /candidates/0 -->
```json
{"id": "candidates/found.toml#refund-change", "outcome": "accepted",
 "ends": [{"declared": "finished", "declared_by": "served"}],
 "kills": [{"mutation": "refund-keeps-credit", "projection": "till", "direction": null}],
 "newly_killed": [{"mutation": "refund-keeps-credit", "projection": "till", "corpus": "survived"}],
 "kills_undecided": []}
```

`two-coins` kills three cells, each of a mutation the corpus already kills under that projection, so it adds nothing:

<!-- example: output /candidates/1 -->
```json
{"id": "candidates/found.toml#two-coins", "outcome": "accepted",
 "kills": [{"mutation": "buy-forgets-count", "projection": "till"},
           {"mutation": "buy-needs-surplus", "projection": "session"},
           {"mutation": "buy-needs-surplus", "projection": "till"}],
 "newly_killed": []}
```

Each row's `fragment` is the case as a document of one case, ready to save under `cases/`; after that, `run` kills `refund-keeps-credit` with it.

<!-- example: output /candidates/0/fragment -->
```json
"provenance = { found_by = \"a field report\", reason = \"a customer pressed refund with credit left\" }\n\n[inputs]\nPGM = \"coin 3 ; refund\"\n"
```

## 6. What the domain and the finished end are for

Two edits of `FLOW.toml` show what each declaration decides; the walkthrough's test makes them on its copy and restores the file after each.

Without `session`'s domain, `cases/slug.toml` is judged under `session` too.
Its two runs end one accepted and one rejected, so the specification's acceptance of the session is not one answer, and no mutant's can be compared with it: the case is `unknown` under `session`, and so is every mutation it does not kill there.
`buy-forgets-count`'s claim to survive under `session` is then `inconclusive` (exit 3, and a line on stderr):

<!-- example: delete FLOW.toml -->
```toml
domain = { exclude = ["cases/slug.toml"] }
```

<!-- example: run 3 -->
```sh
kink-flow run FLOW.toml MUTATIONS.toml --only buy-forgets-count
```

<!-- example: output /mutations/0/projections/0 -->
```json
{"name": "session", "status": "unknown",
 "reason": "the definition's run accepts the program on some path and rejects it on another: one answer against both is a question of inclusion, which compare does not decide"}
```

<!-- example: output /mutations/0/expectation -->
```json
{"verdict": "inconclusive",
 "projections": [{"name": "session", "verdict": "inconclusive"}, {"name": "till", "verdict": "holds"}]}
```

<!-- example: restore FLOW.toml -->

Without the `finished` end, an end of no declared class is no longer a rejection: with no end declared to be a completed session, an end where no rule applies is not told from one the definition has no rule for, so acceptance is decided only by a refused end.
The parse negative then decides nothing: the grammar mutant's run of it ends at such an end, so whether the mutant accepts the text is not known, and the row is `unknown` where it was killed.
`refund-needs-credit`'s kill under `session` read the same gap, and is `unknown` too:

<!-- example: delete FLOW.toml -->
```toml
[[end]]
class = "finished"
function = "served"      # served(TCell): every command ran
```

<!-- example: run 3 -->
```sh
kink-flow run FLOW.toml MUTATIONS.toml --only refund-needs-credit --only grammar
```

<!-- example: output /mutations -->
```json
[
  {"id": "refund-needs-credit", "status": "killed",
   "projections": [{"name": "session", "status": "unknown", "reason": "no-finished-end"},
                   {"name": "till", "status": "survived"}]},
  {"id": "grammar/alternative-without-terminal/VENDING-SYNTAX/seq/1", "status": "unknown",
   "reason": "grammar-mutant-acceptance-not-decided"}
]
```

<!-- example: restore FLOW.toml -->

So the declared `finished` end is what lets a parse negative kill a grammar mutant, and what lets `session` read an end with commands left as a rejection.

## 7. `compare`: another implementation, judged against the definition

`vending.sh` is a second implementation of the machine: an interpreter of one session in POSIX `sh` and `awk`, with no other dependency.
`FLOW.toml` declares it ([kink-flow's README](../../crates/kink-flow/README.md), "Comparing implementations"):

<!-- example: excerpt FLOW.toml -->
```toml
[[implementation]]
name = "vending-sh"
command = ["sh", "vending.sh"]
given = "inputs"
identity = { file = "vending.sh" }   # its answers are cached under this file's digest
views = [
  { projection = "session", required = true },
  { projection = "commands" },
  { projection = "till" },
]
```

`compare` runs it once per case, in this directory, with one JSON request on its stdin: the case's inputs, here the session's text by configuration variable (`"inputs": {"PGM": {"$text": "coin 2 ; buy 2 ; refund"}}`), and no case id, since an answer may depend on nothing but what the request states.
It answers with one JSON document on its stdout, which it computes by its own reading of `vending.k`'s semantics: `final` where it ran every command, with the end's `<credit>` and `<vended>` as K text (`"cells": {"credit": "0", "vended": "1"}`); `rejected` where it stopped at a `buy` its credit does not cover, with its own `message` and the declared refused end it names (`refused`, `unpaid`); and `rejected` with a message and no `refused` where the text does not parse, since that rejection is no end of a run.
Every such answer states a metric of its run, `commands`, the number of commands it executed.
A slug is always returned: the definition lets the machine keep or return a worn coin, and `vending.sh` is the machine that returns it.
Every answer also lists the readings of K's open points its run took (`"readings": []`: `vending.sh` is no K tool and takes none), which no comparison reads.
Its protocol (`kink-implementation/6`, the one kink speaks) lets it answer `{"end": "unavailable", "readings": [], "reason": ...}`: `vending.sh` says so where `awk` is not on `PATH`, and `compare` then reports a failure of the run, as for a command that cannot be started, never a verdict about the case.

kink-flow's own front end gives `vending-sh` the inputs alone (`given = "inputs"`) and compares it under three views: an acceptance view, the `session` projection; an end view of K cells, the `till` projection (`compare = ["credit", "vended"]`), whose cells the answer states as K text, each read as the content of its cell as a case's `ends` pattern is and matched against the definition's end ([kink-flow's README](../../crates/kink-flow/README.md), "Comparing implementations on a K flow"); and a metric view, `commands`:

<!-- example: excerpt FLOW.toml -->
```toml
[[projection]]
name = "commands"
kind = "metric"
metric = "commands"
direction = "lower"
```

<!-- example: run -->
```sh
kink-flow compare FLOW.toml
```

Under `session` both sides accept `cases/exact.toml`, and both reject `cases/short.toml`, where the implementation's refusal is the definition's own declared end there, so the entry has `refused`.
The parse negative is rejected by the definition before it runs and by `vending.sh` as no session, so it is `equal` too; its answer names no refused end, and none would be compared, since a text that does not parse has no end.
`cases/slug.toml` is outside `session`'s domain, so that view is `not-compared` there (`outside-domain`, status 0); its metric view applies to every case, so the implementation is still asked.
Under `till`, `cases/exact.toml`'s answer states `<credit>` 0 and `<vended>` 1, and both match the definition's end (`distance` counts the two cells); a case the definition rejects at every end, `cases/short.toml` and the parse negative, is judged by acceptance, as under `session`.
`cases/slug.toml` is `not-compared` under `till` (`several-ends`): the definition's run has two ends, one where the slug was kept and the item sold (finished) and one where it was returned and the sale refused (`unpaid`), so it accepts the session on one path and rejects it on the other, and `vending.sh`, which returns the slug and rejects, answers one of the definition's outcomes; one answer against both is a question of inclusion, which `compare` does not decide.
No baseline of `commands` is accepted yet, so each metric entry is `pending`: no answer, but the view is reported only (a metric without `max_regression` decides no exit status), so `compare` exits 0.

<!-- example: output /rows -->
```json
[
  {"program": "cases/exact.toml", "cached": false, "answer_source": "run",
   "answer": {"end": "final", "metrics": {"commands": 3}},
   "views": [{"view": "session", "verdict": "equal"},
             {"view": "commands", "verdict": "pending", "metric": {"value": 3, "baseline": null}},
             {"view": "till", "verdict": "equal",
              "distance": {"differing_cells": 0, "compared_cells": 2}}]},
  {"program": "cases/short.toml",
   "answer": {"end": "rejected", "message": "short by 1", "refused": {"end": "unpaid"}},
   "views": [{"view": "session", "verdict": "equal", "refused": {"end": "unpaid"}},
             {"view": "commands", "verdict": "pending", "metric": {"value": 1}},
             {"view": "till", "verdict": "equal", "refused": {"end": "unpaid"}}]},
  {"program": "cases/slug.toml",
   "views": [{"view": "session", "verdict": "not-compared", "reason": "outside-domain"},
             {"view": "commands", "verdict": "pending", "metric": {"value": 1}},
             {"view": "till", "verdict": "not-compared", "reason": "several-ends"}]},
  {"program": "malformed/missing-semicolon.vend",
   "answer": {"end": "rejected", "refused": null},
   "views": [{"view": "session", "verdict": "equal"},
             {"view": "commands", "verdict": "pending", "metric": {"value": 0}},
             {"view": "till", "verdict": "equal"}]}
]
```

<!-- example: output /summary/views -->
```json
[{"implementation": "vending-sh", "view": "session", "required": true, "compared": 3, "agreeing": 3},
 {"implementation": "vending-sh", "view": "till", "required": false, "compared": 3, "agreeing": 3}]
```

The text output prints, on a line of the row before its verdicts, a rejection's `message`, which no verdict compares: the implementation's own diagnostic, on one line and cut after 160 characters (the document holds it whole):

<!-- example: run -->
```sh
kink-flow compare FLOW.toml --output text
```

<!-- example: printed -->
```text
vending-sh cases/exact.toml session (required): equal
vending-sh cases/exact.toml till (reported): equal
vending-sh cases/short.toml: rejected: short by 1
vending-sh cases/short.toml session (required): equal
vending-sh malformed/missing-semicolon.vend: rejected: the session does not parse: `buy` at character 8 follows a command with no `;` between them
vending-sh malformed/missing-semicolon.vend session (required): equal
vending-sh session (required): 3 of 3 programs compared agree
vending-sh till (reported): 3 of 3 programs compared agree
```

`vending.sh` agrees with the definition on every case, so the flow declares nothing more of its verdicts.
A view waiver and a `[[check]]` state what the flow claims of them ([kink-flow's README](../../crates/kink-flow/README.md), "Waived views", "Checks between subjects").
A `[[waiver]]` with `check = "view"` (`implementation`, `program`, `view`, `cites`, `reason`) would say that its answer on one case differs from the definition under one view for a known reason: that `different` would then pass (`different (waived)`, status 0) while the lock still pins its first difference, and once `vending.sh` agreed there the waiver would have `lapsed`, a finding (status 1).
A `[[check]]` naming the specification, `vending.sh` and a second implementation of the machine (a port of the interpreter to another language, say) under one projection would say that all three give one value there: `compare` would then partition them on each case by the value they give, and a case on which the two interpreters agree while the specification stands alone (`specification_apart`) would point at `vending.k` rather than at either interpreter.
The example has one interpreter, so it declares no check.

## 8. `accept`: the metric's baselines, then `stayed`

`accept` runs `compare`'s own comparison of the implementation whose view names the projection and writes each case's value as its baseline, `snapshots/commands/<case id>.json`, `{metric, value}`:

<!-- example: run -->
```sh
kink-flow accept FLOW.toml --projection commands
```

<!-- example: output /cases -->
```json
[
  {"case": "cases/exact.toml", "snapshot": "snapshots/commands/cases/exact.toml.json",
   "outcome": "created", "verdict": "pending"},
  {"case": "cases/short.toml", "snapshot": "snapshots/commands/cases/short.toml.json",
   "outcome": "created", "verdict": "pending"},
  {"case": "cases/slug.toml", "snapshot": "snapshots/commands/cases/slug.toml.json",
   "outcome": "created", "verdict": "pending"},
  {"case": "malformed/missing-semicolon.vend",
   "snapshot": "snapshots/commands/malformed/missing-semicolon.vend.json",
   "outcome": "created", "verdict": "pending"}
]
```

<!-- example: output /summary -->
```json
{"created": 4, "replaced": 0, "unchanged": 0, "not_accepted": 0, "skipped": 0, "stale": 0}
```

`compare` now judges each count against its baseline in the projection's direction, and every one `stayed`.
`vending.sh` declares `identity`, so every answer since step 7's first `compare` is read from the cache (`answer_source: "cache"`), keyed by `vending.sh`'s digest and the request; an edit of `vending.sh` is another build, which runs again:

<!-- example: run -->
```sh
kink-flow compare FLOW.toml
```

<!-- example: output /rows/0 -->
```json
{"program": "cases/exact.toml", "cached": true, "answer_source": "cache",
 "views": [{"view": "session", "verdict": "equal"},
           {"view": "commands", "verdict": "stayed",
            "snapshot": "snapshots/commands/cases/exact.toml.json",
            "metric": {"name": "commands", "direction": "lower", "value": 3, "baseline": 3,
                       "change": 0}},
           {"view": "till", "verdict": "equal"}]}
```

<!-- example: output /summary/metrics -->
```json
[{"implementation": "vending-sh", "projection": "commands", "metric": "commands",
  "measured": 4, "stayed": 4, "improved": 0, "regressed": 0, "pending": 0}]
```

The cache is this host's and disposable.
An implementation whose answers are expensive (a reference K run of minutes per case) or that is not set up on every host also declares `answers = "answers"` beside `identity`: `compare` then writes each answer as a record under `answers/`, one canonical JSON file per request named by its key's digest, which you commit; every later `compare`, on any host, reads a request's record before the cache and the cache before it runs the implementation (`answer_source: "record"`), and `compare --lock kink.lock --locked` exits 1 where a record is missing, so CI checks that the records are complete ([kink-flow's README](../../crates/kink-flow/README.md), "Committed answer records").
`vending.sh` answers in milliseconds, so this walkthrough commits no records and keeps the cache alone.

A build of `vending.sh` that executed more commands for a case would be `regressed` there, with the change, and one that executed fewer `improved`; the baselines move only when `accept` runs again.
The snapshots are not committed here: this directory is the walkthrough's starting state, so step 8 writes them, and `.gitignore` leaves `snapshots/` out.
In a corpus of your own they are committed beside `FLOW.toml`: they are the values a user accepted, which every later `compare` judges against.
