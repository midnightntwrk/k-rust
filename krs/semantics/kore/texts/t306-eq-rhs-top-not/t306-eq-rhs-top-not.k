// A function equation whose right side is #Top (f), and one whose right side is #Not of a term (h),
// beside g(X) => X; none of the functions is declared total.
module T306-EQ-RHS-TOP-NOT
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)] | g(Int) [function, symbol(g)] | h(Int) [function, symbol(h)]
  rule f(X) => #Top
  rule g(X) => X
  rule h(X) => #Not(g(X))
endmodule
