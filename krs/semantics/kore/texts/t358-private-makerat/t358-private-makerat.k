// A module importing RAT whose rules name makeRat, which RAT, a [private] module, declares: at the
// right side of an equation of the text's own, and as the left side's symbol of an equation.
requires "rat.md"
module T358-PRIVATE-MAKERAT
  imports RAT
  imports INT
  syntax Rat ::= half(Int) [function, symbol(half)]
  rule half(I) => makeRat(I, 2)
  rule makeRat(I, J, D) => 0 requires D <Int 0
endmodule
