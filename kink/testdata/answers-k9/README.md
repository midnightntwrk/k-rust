# K9 answer-interface fixtures

What kink reads in the native kore.k's committed `kink-implementation/6` answers, written as the bytes a Lean leg targets (KCore's K9).
The test is `kink/crates/kink-flow/tests/all/answers_k9.rs`, in the kink tier (`kink_tier`, `#[ignore = "kink"]`).

## What is here

- `cases.toml`: written by hand. It names the flow (`krs/semantics/kore/native/FLOW.toml`, read only), the implementation and view whose records are read, the map from each declared refused end to the Answer constructor it holds for, and one `[[case]]` per program.
  `[[protocol_case]]` holds an answer with no K and no record (`exhausted`).
- `cut.json`: written by the recut. The kore.k key the goldens were cut at (the key of the `kompiled.toml` kore-k row of the committed kore.k at the recut), the build identity of the records (`identity_sha256`), the record file each case was cut from (`answers/<name>.json`, so other tests can share the records), and the recut command.
- `<case>.json`: written by the recut. The golden decoded document of each case.

No record is copied here: the test reads the committed records, so a copy could only agree with them or drift from them.

## The golden document

`format` `kink-k9-answer/1`, `protocol`, `case`, `program`, `end` (the record's `end`: `final` or `rejected`), and:

- `cell_text`: the answer value in k-rust's one canonical form, as textual KAST. This is the comparison key.
  The answer value is the Answer term `t` of the answer cell. The record's K text is read by kink's cell reader (`EndMatcher::read_cell`, the reader `compare` uses), and the cell's content must be exactly `kseq(inj{SortAnswer, SortKItem}(t), dotk)`: anything else fails the test, naming the case. That check is what licenses taking `t` out of the cell.
  `t` is converted to KAST (`kast::convert::Converter`) and put in canonical form by `k_rust::canonical_term::TermCanonicalizer` (`of` the compiled `definition.kore`, `canonical` in the main module): the KORE pattern the term denotes, its injections added at its own top sort, every collection in k-rust-kore's one form (`canonical::order_collections` under the definition's collection laws: kore.k's SET flattened, its unit dropped, its operands ordered, right-nested), read back as KAST.
  `cell_text` is that KAST term printed by k-rust's KAST printer (`try_print_term`), the call the binding's `canonicalTerm` makes, so its bytes are `canonicalTerm`'s `text` for the same term.
  For a rejected record it is the case document's expected cell, read the same way (the record states no cell).
- `cell_kore`: the canonical KORE pattern of the same canonicalization, Answer-sorted (e.g. `Lblopen{}(..)`, its inner injections written), printed by k-rust-kore's compact printer (`Printer::compact`).
  The compact printer is chosen because its bytes depend on the term alone: a pretty printer's line breaks depend on a width, which a second printer would have to reproduce.
- `refused`: `null` for a final record. For a rejected record, `end` (the declared refused end the record names), `reason_kore` (the reason read by `KEnds::reason_reading` and `EndMatcher::read_reason`, in its normal form, its collections ordered, printed by the compact printer), `reason_k` (its KAST print) and `canonical` (kink's canonical refused document, `read_refusal_of`, the one kink.lock holds; a display, cut at kink's value cap).
  Lean targets the pair (`end`, `reason_kore`).
- `answer`: the answer in SCHEMA 2.3's end vocabulary: `{"finals": [..]}` (each final as object KORE, in `cell_kore`'s order), `{"open": [..]}`, `{"nomodel": [..]}` (the Set of the entries' full ids, in the canonical pattern's order, as `open`'s), `{"refused": ..}` or `{"unsupported": ..}`, ids and tickets as their full strings.
  A final's object KORE is the final's yield through kore.k's program grammar (krs-unparse, `Mode::Program`), parsed and printed by k-rust-kore.
- `checked_against_run`: `true` on the cases `cases.toml` marks `run` (below); absent elsewhere.

There is no `cell_k` any more: it was the K cell's content converted to KAST and printed, which is `cell_text`'s bytes on every case (the test asserts it).

The `exhausted` golden is `{end, failure: {kind, detail}, status: "unanswered", answer: null}`: the protocol reads it as a failure with no verdict, never as an Answer.

## What the test checks

It fails, never skips: when `cases.toml` names no `[[case]]`, no `[[protocol_case]]`, no case marked `run` or no `open-two`, when `cut.json` and `cases.toml` name different sets of cases, or when the directory holds a golden of no case.
For each case, after finding its record through kink.lock's `answer` row (the row must be `equal`, or `agree-incomplete` for a case whose end FLOW.toml declares `incomplete`, where nothing is compared and the record's end and ticket are held to the case document by item 3 below):

1. The protocol reads the record (`read_answer`), and the K flow's vocabulary reads its cells or its refusal as `compare` does.
2. The cell's content is exactly `kseq(inj{SortAnswer, SortKItem}(t), dotk)`, and `TermCanonicalizer`'s pattern is `t` with only its collections ordered (`order_collections` under `CollectionLaws::of`). kink's normal form of the whole content (`EndMatcher::normal_form`), collections ordered, holds the same pattern, so what kink's match compares is what the key states.
3. The ruled end: the case document's `[expect] ends` cell, read the same way, has the same `cell_text` and canonical pattern (on `open-two` the two K texts write the Set's operands in opposite orders). For a rejected record, that cell applies the constructor `cases.toml` maps the record's declared end to, and its argument is `reason_kore`. So refused and unsupported are kept apart by the envelope's end, checked against the ruled end, for both.
4. Round trip (a): `cell_text`, read as the answer cell, gives back the same canonical answer, and kink's match finds it one with the record's reading in both orders; `reason_k` reads back to the same reason.
5. Round trip (b): each final's yield, encoded as a `$PGM` at `KorePattern` (`ConfigurationAssembler::program_kore`), is the final's term injected from the same sort.
6. The key, one direction: `open-two`'s Set of two ids, taken apart from its canonical KAST term, is built again as KAST terms (never from text) with the ids in both orders and padded with the Set's unit (the constant hooked `SET.unit`); the writings are distinct terms, and each canonicalizes to `open-two`'s `cell_text` and canonical pattern.
7. The key, both directions: across every pair of cases, `cell_text` equal ⇔ canonical pattern equal ⇔ kink's match (`match_reading`) a hit; and every two rejected records agree by `judge_answer_refusals` exactly where their (end, reason) are equal.
8. Checked against a run (the cases marked `run`): kink runs kore.k on the program on k-rust's backend (`BaselineRunner`). The run's answer cell must hold exactly one Answer term, which with only its collections ordered (no normal form of kink's) is the canonical pattern, and canonicalized by `TermCanonicalizer` is `cell_text` and `cell_kore` byte for byte. This is what lets Lean compare its own run's answer, canonicalized, with the golden.
9. The goldens and `cut.json` are compared byte for byte.

List order is not exercised: kore.k's Answer carries no List. Its evidence is k-rust's binding test "terms equal by the collection laws have one canonical text, and others do not" (`crates/k-rust-napi/test/runnable_definition.test.mts`), skipped when no krust binary is found ([`kink/trust.md`](../../trust.md), "What the K9 answer fixtures state").

The test first finds the `kompiled.toml` kore-k row of `cut.json`'s key (a row by key: the rows are history, `current` only one of them); a key no row has fails.
When that row's `file_sha256` are the digests of the committed kore.k and kore-syntax.k, every check above runs.
When kore.k has moved since the last record, the goldens and the records describe the earlier kore.k: the test prints one line to stderr (`K9 goldens describe kore.k …, the tree has …: stale until the next record and recut`) and passes without admitting kore.k, since reading those records with the tree's kore.k, or running it, would compare two kore.k texts.
This is not a skip to green: it is the honest state between a kore.k edit and the next record (kink.lock's records only move with a record run), and it still fails unless kink.lock's rows name one build equal to `cut.json`'s identity, each case's record (found through the lock) exists under the name `cut.json` pins, `cut.json`'s cases are `cases.toml`'s, the directory holds exactly their goldens and the protocol cases', and the protocol goldens match byte for byte.
So a lock re-recorded without a recut fails.

## Recut

After kore.k's records are made again (or a case is added), cut the goldens again with one command from the repository root:

```sh
KINK_K9_RECUT=1 KRUST_GATE_Z3=system with-z3-static-5.3.3 cargo test -p kink-flow --test all -- --ignored answers_k9::
```

The recut is the test itself: under `KINK_K9_RECUT=1` it runs every check above and writes `cut.json` and the goldens instead of comparing them, so the bytes written are exactly the bytes the test later checks.
It cuts at the key of the one kore-k row whose files are the committed kore.k and kore-syntax.k (no such row: record first), and it refuses unless kink.lock's records are the committed build's: their `identity_sha256` must be the implementation's identity of the tree (`kink_flow::compare::identity_of`, the digest of the committed adapter, pin, kore.k and kore-syntax.k), so goldens are never cut from records of another kore.k under the tree's key.
Review the diff of the goldens before committing it: a changed `cell_text` or `cell_kore` is a changed answer of kore.k, a changed reading by kink, or a changed canonical form of k-rust's.
A recut for a moved key or re-recorded answers should change only `cut.json` (the key, the identity and the record names).
If any golden's `cell_text`, `cell_kore`, `end`, `refused` or `answer` changes too, that is a finding: report it to kink's owner with the diff, and don't commit it as a routine recut.
State in the recut's commit message either "patterns unchanged" or the cases whose values moved and why.

## Cases

| case | program | constructor | pins |
|---|---|---|---|
| done-empty | native/controls/c17-t07-start-empty | done | the empty set of finals |
| done-one | native/controls/c23-bare-equals-value | done | one constant final; KCore's duplicate-finals record (two equal finals are one Set element); checked against a run |
| done-nested | native/controls/c25-t14-uninspected | done | g(f(c)), nested `kore'Patterns` |
| done-dv | native/controls/c29-h0-int-add | done | an object `\dv` and its KoreString token; checked against a run |
| done-int-negative | native/controls/c33-h0b-int-negative | done | a negative Int literal |
| open-one | native/controls/c12-t03-false-ensures | open | one full id |
| open-two | native/controls/c19-two-open-points | open | two ids in the other order than the case document's; its Set written again in both orders and padded with the unit has one key; checked against a run |
| nomodel | native/controls/c22-bare-equals-conflict | nomodel | a full id |
| refused | malformed/n24-import-after-sentence | refused | (`answerRefused`, an entry id) |
| refused-dup-symbol | malformed/n23-dup-symbol | refused | (`answerRefused`, another entry id) |
| unsupported | native/controls/c26-t14-inspected | unsupported | (`answerUnsupported`, a ticket) |
| exhausted | protocol only | none | a failure, unanswered, no Answer |

KCore's K5 tests read the records of done-empty, done-one, done-int-negative, nomodel, refused-dup-symbol and unsupported; `cut.json` names each record file.
Conditioned finals have no case: no executor emits one until SCHEMA.md's normal form of a conditioned end is ruled. When a record holds one, add it as a case; the test needs no change.
