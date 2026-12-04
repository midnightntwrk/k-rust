// R3-ADMIT-FLOAT: Float literals are compared by value. `start(I)` reaches `chk` with
// `Int2Float(I, 53, 11) *Float 0.0`, from `start(1)` the binary64 +0.0 (`fp.mul` of 1.0 and +0.0,
// exact, its sign the exclusive or of the operands' signs, domains.md 1565); `point` matches the
// binary64 zero. A respelling of `0.0` that names the
// same element (`0.00e5`, `0e+00p53x11`) is the baseline's rule. `0.0f` names the binary32 zero,
// another element by K's text (the suffix fixes the format, and `precisionFloat` is a function).
// `-0.0` names the other signed zero only by k-rust's reading that a zero literal keeps the sign
// written (kink README, premise P-F2): K's text reads `-0.0` as the rational 0, which both zeros
// are equally near.
//
// R3-ADMIT-FLOAT fix round 1 (TB-03 without the census): the rows below reach Infinity,
// `==K`, a function equation and the route V5b through `Int2Float` of 1 (the one binary64 element
// of value 1) and one-format `*Float` (since k-rust floatrows, `7d80343976`; NaN is written as a
// literal since k-rust FLOATINF, see F8 below), whose values its
// `smt-hook` fixes (`fp.mul` under roundNearestTiesToEven, domains.md 1565), so no rule applies a
// hook the census reads and no run takes a value k-rust marks. From kink27 GK-0 to floatrows the
// rows went through one-format `/Float` and `-Float` (`1.0 -Float 1.0` and quotients by it); since
// floatrows k-rust marks a zero difference other than binary64's `0.0 -Float 0.0` (point
// zero-result-sign of `kk:t143-float-special-operands`, class `signed-zero`) and every quotient by
// a zero (point zero-divisor, class `outside-domain`), so each of those baselines read a marked
// value and was refused (`implementation-chosen-value`). Every row reaches the element it did.
// kompile folded `fold`'s `0.1 +Float 0.2` into a literal until k-rust FLOATBATCH; the sum is
// inexact, the point `kk:t804-float-inexact-arithmetic` decided `nearest-even`, which the fold now
// leaves to the run: the run computes the same element and records that reading.
// FLOATMIXED's sum of a binary32 and a binary64 literal is not folded; since k-rust FLOATBATCH
// its run records the decided reading `kk:t145-float-arith-two-formats#some-value` and leaves the
// sum unevaluated, so whether `mpoint` applies is undecided and the baseline's end is unknown.
module FLOATZERO-SYNTAX
  imports INT-SYNTAX
  imports FLOAT-SYNTAX
  syntax Prog ::= start(Int) [symbol(start)] | chk(Float) [symbol(chk)] | done(Int) [symbol(done)]
  syntax Prog ::= nans(Int) [symbol(nans)] | nanc(Float) [symbol(nanc)]
  syntax Prog ::= infs(Int) [symbol(infs)] | infc(Float) [symbol(infc)]
  syntax Prog ::= eqs(Int) [symbol(eqs)] | eqc(Float) [symbol(eqc)]
  syntax Prog ::= eqns(Int) [symbol(eqns)] | eqnc(Float) [symbol(eqnc)]
  syntax Prog ::= lstart(Int) [symbol(lstart)]
  syntax Prog ::= fold(Int) [symbol(fold)] | mixed(Int) [symbol(mixed)] | fchk(Float) [symbol(fchk)]
  syntax Float ::= one() [function, total, symbol(one)]
  syntax Int ::= eqk(Float, Float) [function, total, symbol(eqk)]
endmodule
module FLOATMIXED
  imports FLOATZERO-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports FLOAT
  configuration <k> .K </k>
  rule [mixed]: mixed(_) => fchk(0.1f +Float 0.2)
  rule [mpoint]: fchk(0.30000000000000004) => done(7)
  rule [mpointow]: fchk(_) => done(0) [owise]
endmodule
module FLOATZERO
  imports FLOATZERO-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  imports FLOAT
  imports K-EQUAL
  configuration <k> .K </k>
  // GAP K1: `start` reached the zero as `Int2Float(0, 53, 11)`, whose sign no text fixed then
  // (both zeros hold the integer 0; AM-5 fixes it as +0.0 since); it then reached it as
  // `1.0 -Float 1.0`, which floatrows (`7d80343976`) marks (point zero-result-sign: a zero
  // difference has the value 0, which both zeros have, and only binary64's `0.0 -Float 0.0` is
  // given a sign, domains.md 1553, 1638). `1.0 *Float 0.0` is +0.0 in every model (`fp.mul`), the
  // element both routes reached, so every row keeps its verdict.
  rule [start]: start(I) => chk(Int2Float(I, 53, 11) *Float 0.0)
  rule [point]: chk(0.0) => done(7)
  rule [pointow]: chk(_) => done(0) [owise]
  // F8: the binary64 NaN, written as the literal `NaN`, whose every occurrence and spelling in one
  // format name one element (kk:t90-float-literal-forms (3)). It was computed, as +0.0 times F9's
  // infinity, and before that as `(1.0 -Float 1.0) /Float (1.0 -Float 1.0)` (floatrows' marked
  // zero difference and zero divisor). Since k-rust FLOATROWS-4 (`d15e88a970`) and FLOATINF
  // (`395ad750f9`) none of `+Float`, `-Float`, `*Float` and `/Float` names a NaN datum: zero
  // times an infinity reads
  // kk:t849-float-arith-infinite-operand's zero-times-infinity, whose `indeterminate-nan` gives
  // a NaN of the format and leaves which datum unnamed, and a quotient by a zero is likewise a
  // NaN no row names. k-rust leaves such an application unevaluated, so whether `nanp` applies
  // is undecided and the baseline is refused. F8 is named for the literal's spellings, not for
  // a computation, so `nans` writes the literal.
  rule [nans]: nans(_) => nanc(NaN)
  rule [nanp]: nanc(NaN) => done(7)
  rule [nanow]: nanc(_) => done(0) [owise]
  // F9: the binary64 infinity, `(1.0 *Float 1.0e200) *Float 1.0e200`: the exact product of the
  // element `1.0e200` names (AM-8) with itself, about 1.0e400, is past the largest finite value
  // by more than half an ulp, so `fp.mul` under roundNearestTiesToEven overflows it to the
  // positive infinity (domains.md 1565). It was 1.0 over `1.0 -Float 1.0`, which reads
  // floatrows' marked zero difference and zero divisor.
  rule [infs]: infs(I) => infc((Int2Float(I, 53, 11) *Float 1.0e200) *Float 1.0e200)
  rule [infp]: infc(Infinity) => done(7)
  rule [infow]: infc(_) => done(0) [owise]
  // F11: `==Float` against a literal (the mutant writes `==K`).
  rule [eqs]: eqs(I) => eqc(Int2Float(I, 53, 11))
  rule [eqp]: eqc(F) => done(7) requires F ==Float 1.0
  rule [eqow]: eqc(_) => done(0) [owise]
  // F12: a literal in a function equation's right-hand side, compared with `==K`.
  rule [onee]: one() => 1.0
  rule [eqns]: eqns(I) => eqnc(Int2Float(I, 53, 11))
  rule [eqnp]: eqnc(F) => done(7) requires F ==K one()
  rule [eqnow]: eqnc(_) => done(0) [owise]
  // V5b: two literals of one value compared with `==K` inside a function.
  rule [eqkyes]: eqk(A, B) => 7 requires A ==K B
  rule [eqkno]: eqk(_, _) => 0 [owise]
  rule [lstart]: lstart(_) => done(eqk(1.0, 1.00))
  // Fold: kompile writes the binary64 sum of two literals as a literal.
  rule [fold]: fold(_) => fchk(0.1 +Float 0.2)
  rule [fpoint]: fchk(0.30000000000000004) => done(7)
  rule [fpointow]: fchk(_) => done(0) [owise]
endmodule
