// Mutant of HOOKNAME (UNNAMED-HOOK): the same definition without the rule `exp`, so `exp(N)`
// only ends with N in <out>. The baseline's other path halts on `FLOAT.exp`.
//
// Reasons that name the hook their fact names (UNNAMED-HOOK).
//
// `pick(N)` has two rules of one priority. `plain` ends with 0 in <out>. `steer` writes `f(N)`,
// whose equation `fa` requires `(1 <<Int N) >Int 0` and `fb` requires `N >Int 0`. For N of
// 33554432 or more the shift is left unevaluated as an unsupported hook (`INT.shl`), `fb`
// applies, and the path ends with 2 and nothing on its leaf but the run's `unsupportedHooks`
// record (as STEER's `big.pgm`). Unlike STEER's, both equations give 2, so their overlap joins,
// the definition has data, and every end is data. One path follows `plain` and ends cleanly; the
// program's run of every path records the hook and nothing else.
//
// `exp(N)` has two rules of one priority: `calm` ends with N in <out>, `exp` leaves
// `r(expFloat(...))`, an application of `FLOAT.exp`, which k-rust does not evaluate, so that path
// halts `unsupported-hook` with the hook in its cause. One path follows `calm`.
//
// `which(N)` reads an implementation-chosen value of a different hook by the sign of N: the
// rounding of the tie `Float2Int(2.5)` (`FLOAT.float2int`, class `float-rounding`) for N > 0, and
// otherwise `rootFloat(-4.0, 2)`, an even root of a negative value (`FLOAT.root`, class
// `outside-domain`), read by `minFloat(2.0, _)`, which is 2.0 at k-rust's NaN. The first ends with
// 2 in <out> whichever value the model gives, the second with 2 at k-rust's value, both marked.
// (Moved: the N <= 0 half read the zero `minFloat(0.0, --Float 0.0)` gives of the two zeros, class
// `signed-zero`, now no class: a zero whose sign the text does not state, left unevaluated,
// kk:t814-float-max-min-zero (4). Before that it read the sign of the NaN
// `signFloat(NaN)`, now the decided point float-nan-literal-identity, a recorded reading that
// marks nothing; before that they read the letter case of `Base2String`, now the open point
// base2string-letter-case, and `substrString` over an empty range strictly inside its string, now
// the open point substr-empty-range-inside, both recorded readings; before that the listing orders
// of `MAP.keys_list` and `SET.set2list`, now the open point collection-member-order.)

module HOOKNAME-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= pick(Int)  [symbol(pick)]
               | exp(Int)   [symbol(exp)]
               | which(Int) [symbol(which)]
endmodule

module HOOKNAME
  imports HOOKNAME-SYNTAX
  imports INT
  imports BOOL
  imports FLOAT
  imports STRING
  imports K-EQUAL

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  syntax Int ::= f(Int)  [function, symbol(f)]
  rule [fa]: f(N) => 2 requires (1 <<Int N) >Int 0
  rule [fb]: f(N) => 2 requires N >Int 0

  rule [plain]: <k> pick(_) => .K ... </k> <out> _ => 0 </out>
  rule [steer]: <k> pick(N) => .K ... </k> <out> _ => f(N) </out>

  syntax KItem ::= r(Float)  [symbol(r)]
  rule [calm]: <k> exp(N) => .K ... </k> <out> _ => N </out>

  rule [which-case]:  <k> which(N) => .K ... </k>
                      <out> _ => Float2Int(2.5) /Int 2 +Int 1 </out>
    requires N >Int 0
  rule [which-range]: <k> which(N) => .K ... </k>
                      <out> _ => Float2Int(minFloat(2.0, rootFloat(-4.0, 2))) </out>
    requires N <=Int 0
endmodule
