// A simplification carrying the owise attribute.
module T366-SIMP-OWISE-REJECTED
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(X) => X
  rule f(f(X)) => f(X) [simplification, owise]
endmodule
