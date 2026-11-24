// Function equations whose right side is one term conjoined with a predicate that is not an
// equality of a Bool term with true: a definedness, and an equality of two Int terms.
module T317-EQ-RHS-TERM-AND-PRED
  imports INT
  syntax Int ::= g(Int) [function, symbol(g)] | h(Int) [function, symbol(h)] | k(Int) [function, symbol(k)]
  rule g(X) => 0 -Int X requires X <Int 5
  rule h(X) => X #And #Ceil(g(X))
  rule k(X) => X #And {g(X) #Equals 0}
endmodule
