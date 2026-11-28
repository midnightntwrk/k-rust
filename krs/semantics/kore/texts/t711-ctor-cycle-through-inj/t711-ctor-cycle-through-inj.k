// A sort A with the constructor productions z and c(B), and a sort B whose one production is the
// subsort production of A. This entry rules on whether an element e of A may be c(inj{A,B}(e)),
// so that the equation X = c(inj{A,B}(X)), a cycle through an injection at a free constructor, has
// a solution.
module T711-CTOR-CYCLE-THROUGH-INJ
  syntax A ::= "z" [symbol(z)] | c(B) [symbol(c)]
  syntax B ::= A
endmodule
