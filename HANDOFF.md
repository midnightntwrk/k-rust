# EQPRIO handoff (lane EQPRIO for a8, 2026-12-12)

Branch `eqprio`, worktree `/artifacts/worktrees/k-rust-eqprio`, based on main `327760732a`. Commit `86ad0ca1a2` holds the fix and the controls. It is not merged.

## Done

All three T3 findings are fixed, and each has a control whose document holds.

| finding | control | main | eqprio | true end |
| --- | --- | --- | --- | --- |
| REV3-01 | c6904-eqprio-cc-priority-withdrawn | done({c}) | done(t423's two conditioned finals) | the t423 finals |
| REV4-01 | c6905-eqprio-hook-equality-priority-withdrawn | nomodel(t836) | done({9}) | {9} |
| REV4-02 | c6906-eqprio-hook-anywhere-priority-mark | nomodel(t340) | done({-2}) | {-2} |

The "main" column comes from VERIFIED.toml. The "eqprio" column was measured with `kink-flow run --baselines-only`, using the `kink-flow-7990363eea` binary.

### The shared reader

It is `hbRankBy` / `hbBelowOf` in kore.k section 9, which gives the restriction at an axiom's place. Two pieces were added:
- `eqRankAt`: finds the axiom at place I under its left side's head.
- `eqRestrStatic`: decides A_p without evaluation.

`rankUnread` (section 6) makes an unread mark (`unreadNum`), on the axiom or on any sibling, leave the rank open (`hbRankOpen`).

Each path that reads an equation axiom as a fact now asks this reader:
- **Hook sentences** (`hbKeep`, `keqKeep`, `hlKeep`): these already used the reader. REV4-02 is fixed by `rankUnread`. The undecided sentence then yields to the hook's own value at literal arguments (HOOKEQP3), so the answer is {-2}.
- **Congruence closure** (section 5b): `ccSenRanked` reads `\implies(\top, \equals(f(..), Q))` three ways:
  - as written, where f has no sibling of a smaller number;
  - as stating nothing (`ccFact`), where a smaller nullary sibling with a `\top` premise exists;
  - as unread (`ccBad`, so `ccOff` and the gate's ticket), otherwise.
- **Equalities held at g from a hooked f's axiom** (`equalities`): `rankedJd` judges A_p by running `jdgEq` on each smaller sibling at f's arguments.
  - The arguments are substituted by Th. They must be ground `ctorTerms`; otherwise the answer is the `KK-WAVE0-S2-HOOK-EQ` ticket.
  - The verdict is per sibling: holds gives "states nothing"; all fail gives the written premise; a stop gives that stop.
  - Only the call line in `equalities` changed; that line is inside EQWIT's range.
- **The written equation axioms** are kept in the context's attribute map under `eqAxKey` (`cxEx`, `exFa`). The evaluation's map is sifted by `hbKeep` and drops a hooked function's axioms that are true of the hook, but those axioms still restrict their siblings. Missing this was the first cause of REV4-01 surviving.

### Pitfall found

`evArgsOf` gave `argNone` at `\dv` arguments in this position. The cause was not investigated. The equality reader therefore matches the substituted arguments directly and does not evaluate them.

## Checks

- **Selection:** 737 controls whose `end.toml` or `kore-k.toml` cites `kk:t12-`, `kk:t340`, `kk:t836` or `kk:t423`, or mentions priority or hook equations. The selector is the scratchpad's `select.ts`, which parses the TOML with Bun. Together with their reading documents that makes 758 documents.
- **How it ran:** scratch corpora of main's kore.k and eqprio's kore.k, each with `--baselines-only --jobs auto --memory-reserve 24`, `nice 19` and `KRUST_GATE_Z3=system`.
- **Result:** 758 of 758 are identical (determination, expectation verdict, and each end's kind, count and reason), so there is no regression. Main's 35 does-not-hold documents are unchanged. The 3 new controls hold.

## Not done

- The comparison matched verdicts and end facts, not the full answer text. Documents that hold their exact `kore-k.toml` strings are equal by construction.
- No mutation was written for the three new branches (`rankUnread`, `ccSenRanked`, `rankedJd`).
- c6906's end rests on t12's number bullet, which says `anywhere{}()` is no number mark, together with t818 (7). kore.k still reads `anywhere` on an equation as `unreadNum`, and the ordinary evaluator stops there (`ticketAttr`). If a8 does not accept that reading of t12, c6906's end needs a ruling. The kore.k fix does not depend on it.
- `eqRestrStatic` decides "states nothing" only for nullary f with a `\top`-premised sibling. Any other restricted ground equation makes the closure decide nothing.
- No README table row was added for c6904 to c6906.
