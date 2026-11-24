// A simplification whose left side is #Floor of a function application.
module T363-SIMP-LHS-FLOOR-REJECTED
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(X) => X
  rule #Floor(f(X)) => #Top [simplification]
endmodule
