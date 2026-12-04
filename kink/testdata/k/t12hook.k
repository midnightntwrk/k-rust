// Float-free hook computations, restricted to exact test values.
module T12HOOK-SYNTAX
  imports INT-SYNTAX
  imports FLOAT-SYNTAX
  syntax Prog ::= square(Int) [symbol(square)] | widen(Int) [symbol(widen)]
                | nan(Int) [symbol(nan)] | negzero(Int) [symbol(negzero)] | done(Int) [symbol(done)]
endmodule
module T12HOOK
  imports T12HOOK-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports FLOAT
  imports K-EQUAL
  configuration <k> .K </k>
  // VI-T13 D6: natural signature, falsely declared total for division by zero.
  syntax Int ::= totalQuotient(Int, Int) [function, total, symbol(totalQuotient), hook(INT.tdiv)]
  syntax Int ::= alike(Float, Float) [function, total, symbol(alike)]
  rule [alike]: alike(A, B) => 7 requires A ==K B
  rule [alikeow]: alike(_, _) => 0 [owise]
  rule [square]: square(I) => done(alike(Int2Float(I *Int I, 53, 11), Int2Float(I, 53, 11) *Float Int2Float(I, 53, 11))) requires I ==Int 1
  rule [widen]: widen(I) => done(alike(Int2Float(I, 53, 11), roundFloat(Int2Float(I, 24, 8), 53, 11))) requires I ==Int 1
  // `nan` and `negzero` compute every special value by one-format `*Float` and `-Float` on
  // symbolic operands (`Int2Float(I +Int 1, 53, 11)` is 1.0 at I = 0), whose `smt-hook`s
  // `fp.mul` and `fp.sub` under roundNearestTiesToEven fix them (domains.md 1565, 1570): the zero
  // is `1.0 *Float 0.0`, +0.0, and the infinity `(1.0 *Float 1.0e200) *Float 1.0e200`, whose
  // exact product (about 1.0e400) overflows to the positive infinity. `nan` compares the NaN of
  // +0.0 times that infinity with that of the infinity minus itself (two invalid operations, so
  // two NaNs, and a format has one NaN), `negzero` the -0.0 of `--Float` of binary64's +0.0
  // (domains.md 1554: "`--Float 0.0` is negative zero") with that of `fp.mul` of +0.0 and -1.0.
  // GAP K1 to floatrows: the zero was `1.0 -Float 1.0`, and `nan` divided by it (+0.0 over +0.0,
  // and 1.0 over +0.0 for the infinity); since k-rust floatrows (`7d80343976`) a zero difference
  // other than binary64's `0.0 -Float 0.0` (point zero-result-sign of
  // `kk:t143-float-special-operands`, class `signed-zero`) and a quotient by a zero (point
  // zero-divisor, class `outside-domain`) are marked, so both baselines were refused. Each
  // computation below is the element it was, in every model.
  // Since k-rust FLOATROWS-4 (`d15e88a970`) and FLOATINF (`395ad750f9`) `nan`'s two NaNs are the
  // points zero-times-infinity and indeterminate of kk:t849-float-arith-infinite-operand, whose
  // `indeterminate-nan` gives a NaN of the format and leaves which datum open: k-rust names
  // neither, `==K` of them is undecided, and the `nan` baseline is refused (no kill).
  rule [nan]: nan(I) => done(alike((Int2Float(I +Int 1, 53, 11) *Float 0.0) *Float ((Int2Float(I +Int 1, 53, 11) *Float 1.0e200) *Float 1.0e200), ((Int2Float(I +Int 1, 53, 11) *Float 1.0e200) *Float 1.0e200) -Float ((Int2Float(I +Int 1, 53, 11) *Float 1.0e200) *Float 1.0e200))) requires I ==Int 0
  rule [negzero]: negzero(I) => done(alike(--Float (Int2Float(I +Int 1, 53, 11) *Float 0.0), (Int2Float(I +Int 1, 53, 11) *Float 0.0) *Float Int2Float(I -Int 1, 53, 11))) requires I ==Int 0
endmodule
