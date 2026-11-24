// A simplification carrying the anywhere attribute.
module T367-SIMP-ANYWHERE-REJECTED
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(X) => X
  rule f(f(X)) => f(X) [simplification, anywhere]
endmodule
