# K9 answer-interface fixtures

What kink reads in the native kore.k's committed `kink-implementation/5` answers, written as the bytes a Lean leg targets (KCore's K9).
The test is `kink/crates/kink-flow/tests/answers_k9.rs`, in the kink tier (`kink_tier`, `#[ignore = "kink"]`).

## What is here

- `cases.toml`: written by hand. It names the flow (`krs/semantics/kore/native/FLOW.toml`, read only), the implementation and view whose records are read, the map from each declared refused end to the Answer constructor it holds for, and one `[[case]]` per program.
  `[[protocol_case]]` holds an answer with no K and no record (`exhausted`).
- `cut.json`: written by the recut. The kore.k key the goldens were cut at (`kompiled.toml`'s `current`), the build identity of the records (`identity_sha256`), the record file each case was cut from (`answers/<name>.json`, so other tests can share the records), and the recut command.
- `<case>.json`: written by the recut. The golden decoded document of each case.

No record is copied here: the test reads the committed records, so a copy could only agree with them or drift from them.

## The golden document

`format` `kink-k9-answer/1`, `protocol`, `case`, `program`, `end` (the record's `end`: `final` or `rejected`), and:

- `cell_kore`: the answer cell's content as KORE over kore.k's compiled signature. This is the normative object.
  It is the record's K text read by kink's cell reader (`EndMatcher::read_cell`, the reader `compare` uses), the one term of `<answer>` brought to its normal form (`EndMatcher::normal_form`), every collection of the signature written in k-rust-kore's one form (`canonical::order_collections` under `CollectionLaws::of` the compiled `definition.kore`: kore.k's SET flattened, its unit dropped, its operands ordered, right-nested), and printed by k-rust-kore's compact printer (`Printer::compact`).
  The compact printer is chosen because its bytes depend on the term alone: a pretty printer's line breaks depend on a width, which a second printer would have to reproduce.
  For a rejected record it is the case document's expected cell, read the same way (the record states no cell).
- `cell_k`: `cell_kore` converted to KAST (`kast::convert::Converter`) and printed by k-rust's KAST printer, the printer the reference leg writes records with. It is a display and a check, not a target: it reads back to `cell_kore`.
- `refused`: `null` for a final record. For a rejected record, `end` (the declared refused end the record names), `reason_kore` (the reason read by `KEnds::reason_reading` and `EndMatcher::read_reason`, in its normal form, printed as `cell_kore` is), `reason_k` (its KAST print) and `canonical` (kink's canonical refused document, `read_refusal_of`, the one kink.lock holds; a display, cut at kink's value cap).
  Lean targets the pair (`end`, `reason_kore`).
- `answer`: the answer in SCHEMA 2.3's end vocabulary: `{"finals": [..]}` (each final as object KORE, in `cell_kore`'s order), `{"open": [..]}`, `{"nomodel": ..}`, `{"refused": ..}` or `{"unsupported": ..}`, ids and tickets as their full strings.
  A final's object KORE is the final's yield through kore.k's program grammar (krs-unparse, `Mode::Program`), parsed and printed by k-rust-kore.
- `checked_against_run`: `true` on the cases `cases.toml` marks `run` (below); absent elsewhere.

The `exhausted` golden is `{end, failure: {kind, detail}, status: "unanswered", answer: null}`: the protocol reads it as a failure with no verdict, never as an Answer.

## What the test checks

For each case, after finding its record through kink.lock's `answer` row (the row must be `equal`):

1. The protocol reads the record (`read_answer`), and the K flow's vocabulary reads its cells or its refusal as `compare` does.
2. The ruled end: the case document's `[expect] ends` cell, read by the same reader, has the same `cell_kore` (on `open-two` the two K texts write the Set's operands in opposite orders). For a rejected record, that cell applies the constructor `cases.toml` maps the record's declared end to, and its argument is `reason_kore`. So refused and unsupported are kept apart by the envelope's end, checked against the ruled end, for both.
3. Round trip (a): `cell_k` reads back to `cell_kore`, and kink's match finds it one with the record's reading in both orders; `reason_k` reads back to the same reason.
4. Round trip (b): each final's yield, encoded as a `$PGM` at `KorePattern` (`ConfigurationAssembler::program_kore`), is the final's term injected from the same sort.
5. Distinctness: every two readings match by kink's match (`match_reading`) exactly where their `cell_kore` are equal, and every two rejected records agree by `judge_answer_refusals` exactly where their (end, reason) are equal.
6. Checked against a run (the cases marked `run`): kink runs kore.k on the program on k-rust's backend (`BaselineRunner`). The run's answer cell with only its collections ordered (`order_collections`, no normal form of kink's) must be `cell_kore`, and canonicalized the same way as the record it must be `cell_kore` byte for byte. This is what lets Lean compare its own run's cell, collections ordered, with `cell_kore`.
7. The goldens and `cut.json` are compared byte for byte.

The test first checks that `cut.json`'s key is `kompiled.toml`'s `current`, and that the current kore-k row's `file_sha256` are the digests of the committed kore.k and kore-syntax.k.
It fails there, before admitting kore.k, when the key moved.

## Recut

When kore.k's key moves (or a case is added), cut the goldens again with one command from the repository root:

```sh
KINK_K9_RECUT=1 KRUST_GATE_Z3=system with-z3-static-5.3.3 cargo test -p kink-flow --test answers_k9 -- --ignored
```

The recut is the test itself: under `KINK_K9_RECUT=1` it runs every check above and writes `cut.json` and the goldens instead of comparing them, so the bytes written are exactly the bytes the test later checks.
Review the diff of the goldens before committing it: a changed `cell_kore` is a changed answer of kore.k, or a changed reading by kink.

## Cases

| case | program | constructor | pins |
|---|---|---|---|
| done-empty | native/controls/c17-t07-start-empty | done | the empty set of finals |
| done-one | native/controls/c23-bare-equals-value | done | one constant final; KCore's duplicate-finals record (two equal finals are one Set element); checked against a run |
| done-nested | native/controls/c25-t14-uninspected | done | g(f(c)), nested `kore'Patterns` |
| done-dv | native/controls/c29-h0-int-add | done | an object `\dv` and its KoreString token; checked against a run |
| done-int-negative | native/controls/c33-h0b-int-negative | done | a negative Int literal |
| open-one | native/controls/c12-t03-false-ensures | open | one full id |
| open-two | native/controls/c19-two-open-points | open | two ids in the other order than the case document's; checked against a run |
| nomodel | native/controls/c22-bare-equals-conflict | nomodel | a full id |
| refused | malformed/n24-import-after-sentence | refused | (`answerRefused`, an entry id) |
| refused-dup-symbol | malformed/n23-dup-symbol | refused | (`answerRefused`, another entry id) |
| unsupported | native/controls/c26-t14-inspected | unsupported | (`answerUnsupported`, a ticket) |
| exhausted | protocol only | none | a failure, unanswered, no Answer |

KCore's K5 tests read the records of done-empty, done-one, done-int-negative, nomodel, refused-dup-symbol and unsupported; `cut.json` names each record file.
Conditioned finals have no case: no executor emits one until SCHEMA.md's normal form of a conditioned end is ruled. When a record holds one, add it as a case; the test needs no change.
