// Symbols that carry the attribute functional with no axiom of the text behind it (those of the K
// sequence), beside functions declared total, which have one; and sentences that disagree with each.
// A simplification needs a function or a connective at the top of its left side, so each
// disagreement with the K sequence is written through #Ceil or #Equals.
module T397-FUNCTIONAL-ATTRIBUTE-ALONE
  imports INT
  imports BOOL
  // A total function with no equation, and a partial one with no equation.
  syntax Int ::= arb() [function, total, symbol(arb)]
               | pf(Int) [function, symbol(pf)]
  // Sentences that disagree with the functionality of the K sequence: a sequence of one item that
  // has no value, and a sequence of one item that is two sequences.
  rule #Ceil(4 ~> .K) => #Bottom [simplification]
  rule {5 ~> .K #Equals (7 ~> .K) #Or (8 ~> .K)} => #Top [simplification]
endmodule
