// t166-macro's text as a case: a production of each of macro, macro-rec, alias and alias-rec, each
// with its rule, and f whose rule uses all four; the program f(5) at the default configuration.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax Int ::= m1(Int) [macro, symbol(m1)]
               | m2(Int) [macro-rec, symbol(m2)]
               | a1(Int) [alias, symbol(a1)]
               | a2(Int) [alias-rec, symbol(a2)]
               | f(Int)  [function, symbol(f)]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  rule m1(X) => X +Int 1
  rule m2(X) => X +Int 2
  rule a1(X) => X +Int 3
  rule a2(X) => X +Int 4
  rule f(X) => m1(X) +Int m2(X) +Int a1(X) +Int a2(X)
endmodule
