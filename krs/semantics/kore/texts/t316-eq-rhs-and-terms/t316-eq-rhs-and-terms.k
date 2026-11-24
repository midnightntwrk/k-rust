// A function equation whose right side is the conjunction of two terms.
module T316-EQ-RHS-AND-TERMS
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)] | g(Int) [function, symbol(g)] | h(Int) [function, symbol(h)]
  rule f(X) => X
  rule g(X) => 0 -Int X
  rule h(X) => f(X) #And g(X)
endmodule
