// kink27 R3-CENSUS-RUNLEVEL fix round 1 (review should-fix 1): a kill through two NaNs a run
// computes by different operations on symbolic operands. From `go(1)`, with `Inf` the positive
// infinity `(1.0 *Float 1.0e200) *Float 1.0e200`, `(1.0 *Float 0.0) *Float Inf` and
// `(1.0 *Float Inf) -Float (2.0 *Float Inf)` are both NaN; `alike` gives 7 when its arguments are
// one term (`==K`), else 0. k-rust reads one NaN per format (kink README, premise P-F3), so the
// baseline ends in `done(7)`; a mutant that respells `2.0` to `-2.0` makes the second argument
// `Inf -Float -Inf`, the positive infinity, and ends in `done(0)`. In a model where the two NaNs
// differ both sides end in `done(0)`. No run reads a k-rust class value (one format, no sign, min
// or max, no t143 point), so the census and the run lists admit the comparison.
// Every value is one-format `*Float` or `-Float` of symbolic operands (`Int2Float(1, 53, 11)` is
// the one binary64 element of value 1), which their `smt-hook`s `fp.mul` and `fp.sub` under
// roundNearestTiesToEven fix (domains.md 1565, 1570): `1.0 *Float 0.0` is +0.0, the exact product
// of the element `1.0e200` names (AM-8) with itself (about 1.0e400) overflows to the positive
// infinity, and a zero times an infinity and an infinity minus itself are invalid, so NaN.
// GAP K1: the run divided by a zero, `Int2Float(0, 53, 11)` from `go(0)` (whose sign no text
// fixed then), and then `Int2Float(I, 53, 11) -Float Int2Float(I, 53, 11)` from `go(1)`, as
// `0.0 /Float Z` and `(1.0 /Float Z) -Float (2.0 /Float Z)`. Since k-rust floatrows
// (`7d80343976`) that zero difference (point zero-result-sign of `kk:t143-float-special-operands`,
// class `signed-zero`: only binary64's `0.0 -Float 0.0` is given a sign, domains.md 1553) and
// every quotient by a zero (point zero-divisor, class `outside-domain`) are marked, so the
// baseline was refused (`implementation-chosen-value`). The two NaNs, and the mutant's infinity,
// are the elements they were, in every model, and the kill stands as before.
// Since k-rust FLOATROWS-4 (`d15e88a970`) and FLOATINF (`395ad750f9`) the two NaNs are the points
// zero-times-infinity and indeterminate of kk:t849-float-arith-infinite-operand, whose
// `indeterminate-nan` gives a NaN of the format and leaves which datum open. k-rust names neither,
// so `==K` of them is undecided, the baseline's end is no compared value, and the baseline is
// refused: no kill rests on one NaN per format here any more (kink-campaign
// `two_computed_nans_whose_data_k_rust_does_not_name_kill_nothing`).
module ONENAN-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= go(Int) [symbol(go)] | done(Int) [symbol(done)]
endmodule
module ONENAN
  imports ONENAN-SYNTAX
  imports INT
  imports FLOAT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:Prog </k>
  syntax Int ::= alike(Float, Float) [function, total, symbol(alike)]
  rule [alike]: alike(A, B) => 7 requires A ==K B
  rule [alikeow]: alike(_, _) => 0 [owise]
  rule [go]: <k> go(I) => done(alike((Int2Float(I, 53, 11) *Float 0.0) *Float ((Int2Float(I, 53, 11) *Float 1.0e200) *Float 1.0e200), (1.0 *Float ((Int2Float(I, 53, 11) *Float 1.0e200) *Float 1.0e200)) -Float (2.0 *Float ((Int2Float(I, 53, 11) *Float 1.0e200) *Float 1.0e200)))) </k>
endmodule
