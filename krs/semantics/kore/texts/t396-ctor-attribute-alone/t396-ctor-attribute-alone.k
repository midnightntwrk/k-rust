// Constructors that carry the attribute constructor with no axiom of the text behind it (those of
// the K sequence), beside constructors that have one (a, b, c, d) and an injection into T, which
// carries no constructor attribute; and sentences that disagree with each. A simplification needs
// a function or a connective at the top of its left side, so each disagreement is written as an
// equality that the simplification makes true.
module T396-CTOR-ATTRIBUTE-ALONE
  imports INT
  imports BOOL
  // Two user constructors of one sort, and Int a subsort of it.
  syntax T ::= Int | a(Int) [symbol(a)] | b(Int) [symbol(b)]
  // Two user constructors of another sort, and a sentence that equates two of their terms.
  syntax U ::= c(Int) [symbol(c)] | d(Int) [symbol(d)]
  rule {c(0) #Equals d(0)} => #Top [simplification]
  // Sentences that disagree with the constructors of K: a sequence of one item equal to the empty
  // sequence, and two sequences built from different items equal.
  rule {1 ~> .K #Equals .K} => #Top [simplification]
  rule {2 ~> .K #Equals 3 ~> .K} => #Top [simplification]
endmodule
