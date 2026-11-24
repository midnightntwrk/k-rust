// Both productions in one module view: two token productions of one regular expression, at
// precedences 0 and 2, as in kk:t429-token-two-prec-int-syntax, where Int's comes from
// INT-SYNTAX. The upstream checks/invalidPrec.k declares only Foo, in a module that imports
// nothing (kk:t428-token-two-prec). Declared inline so this focused rule-grammar test has no
// prelude setup. Int's production, at the higher precedence, is tried first, so a digit string
// in a rule is an Int, and Foo's production yields no token.
module MAIN
  syntax Foo ::= r"[0-9]+" [token]
  syntax Int ::= r"[0-9]+" [prec(2), token]
  rule 12 => 13
endmodule
