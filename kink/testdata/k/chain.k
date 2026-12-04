// discard.k with first steps that count in `<m>`, for kink-campaign's chain of a mutant's
// requests (`runner.rs`, `a_chain_the_clock_stops_keeps_the_kill_at_its_mark`). From a count of
// 20, `begin` leaves `bump`; `bump` adds 1 to `<m>` and leaves `ready`, `skip` leaves `ready`
// where `bump` does not apply, and `ready` leaves `run` (a rule every mutant keeps, after which a
// point class reads `<m>`). Then as in discard.k: `build` puts the residue `f(20)` in `<junk>`,
// `clear` replaces it by 0, `finish` leaves the count as it is, and `spin` advances the count
// forever, so a run that passes `build` is cut by the depth bound. The baseline's `f(20)` is
// `20 /Int 0` by `fundef`, which has no value, so its run from 20 is an undefined step at `build`.
// The mutation the test makes deletes `bump` and `fundef`, which leaves no equation for `f(20)`:
// the mutant's `<m>` after `ready` is 0 where the baseline's is 1, in a state that exists, and its
// state after `finish`, which reads 20 where the baseline's run ended, still holds `⌈f(20)⌉`,
// which nothing decides.
module CHAIN-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= "begin" [symbol(begin)]
               | "bump" [symbol(bump)]
               | "ready" [symbol(ready)]
               | "run" [symbol(run)]
               | "clear" [symbol(clear)]
               | "go" [symbol(go)]
               | "spin" [symbol(spin)]
endmodule
module CHAIN
  imports CHAIN-SYNTAX
  imports INT
  imports BOOL
  imports ML-SYNTAX
  configuration <k> $PGM:Cmd </k> <m> 0 </m> <n> 0 </n> <junk> 0 </junk>
  syntax Int ::= f(Int) [function, symbol(f)]
  rule [f]: f(X) => X requires X <Int 10
  rule [fundef]: f(X) => X /Int 0 requires X >=Int 10
  rule [begin]: <k> begin => bump </k>
  rule [bump]: <k> bump => ready </k> <m> M => M +Int 1 </m>
  rule [skip]: <k> bump => ready </k> [owise]
  rule [ready]: <k> ready => run </k>
  rule [build]: <k> run => clear </k> <n> N </n> <junk> _ => f(N) </junk>
  rule [clear]: <k> clear => go </k> <junk> _ => 0 </junk>
  rule [finish]: <k> go => spin </k>
  rule [spin]: <k> spin </k> <n> N => N +Int 1 </n>
endmodule
