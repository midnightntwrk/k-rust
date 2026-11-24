// Equations of functions declared total whose right side is a disjunction of alternatives that
// differ: h(X) => f(X) #Or g(X) with f(X) => X and g(X) => 0 -Int X, and k(_) => 1 #Or ... #Or 9.
module T350-EQ-RHS-OR-TOTAL
  imports INT
  syntax Int ::= f(Int) [function, total, symbol(f)] | g(Int) [function, total, symbol(g)] | h(Int) [function, total, symbol(h)]
  syntax Int ::= k(Int) [function, total, symbol(k)]
  rule f(X) => X
  rule g(X) => 0 -Int X
  rule h(X) => f(X) #Or g(X)
  rule k(_) => 1 #Or 2 #Or 3 #Or 4 #Or 5 #Or 6 #Or 7 #Or 8 #Or 9
endmodule
