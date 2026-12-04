// chain.k with two paths, for kink-campaign's scouting of a mutant's chain of requests
// (`runner.rs`, `a_scouted_chain_is_the_restarted_one`). From a count of 20, `begin` leaves `left`
// or `right`. On the left path `build` puts the residue `f(20)` in `<junk>`, and `one` to `four`
// then each set one of `<c1>` to `<c4>` to 1 and end at `done`. On the right path `bump` adds 1 to
// `<m>` and leaves `ready` (`skip` leaves `ready` where `bump` does not apply), and `ready` ends at
// `done`. The baseline's `f(20)` is `20 /Int 0` by `fundef`, which has no value, so its left path
// is an undefined step at `build`. The mutation the test makes deletes `bump` and `fundef`, which
// leaves no equation for `f(20)`: on the left path each of `<c1>` to `<c4>` is set, where the
// baseline's path ended at `build`, in a state that still holds `⌈f(20)⌉`, which nothing decides;
// on the right path `<m>` after `ready` is 0 where the baseline's is 1, in a state that exists.
module SCOUT-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= "begin" [symbol(begin)]
               | "left" [symbol(left)]
               | "right" [symbol(right)]
               | "one" [symbol(one)]
               | "two" [symbol(two)]
               | "three" [symbol(three)]
               | "four" [symbol(four)]
               | "bump" [symbol(bump)]
               | "ready" [symbol(ready)]
               | "done" [symbol(done)]
endmodule
module SCOUT
  imports SCOUT-SYNTAX
  imports INT
  imports BOOL
  imports ML-SYNTAX
  configuration <k> $PGM:Cmd </k> <m> 0 </m> <c1> 0 </c1> <c2> 0 </c2> <c3> 0 </c3> <c4> 0 </c4>
                <n> 0 </n> <junk> 0 </junk>
  syntax Int ::= f(Int) [function, symbol(f)]
  rule [f]: f(X) => X requires X <Int 10
  rule [fundef]: f(X) => X /Int 0 requires X >=Int 10
  rule [toleft]: <k> begin => left </k>
  rule [toright]: <k> begin => right </k>
  rule [build]: <k> left => one </k> <n> N </n> <junk> _ => f(N) </junk>
  rule [one]: <k> one => two </k> <c1> _ => 1 </c1>
  rule [two]: <k> two => three </k> <c2> _ => 1 </c2>
  rule [three]: <k> three => four </k> <c3> _ => 1 </c3>
  rule [four]: <k> four => done </k> <c4> _ => 1 </c4>
  rule [start]: <k> right => bump </k>
  rule [bump]: <k> bump => ready </k> <m> M => M +Int 1 </m>
  rule [skip]: <k> bump => ready </k> [owise]
  rule [ready]: <k> ready => done </k>
endmodule
