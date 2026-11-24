// The simplification attribute on a rewrite rule over the k cell.
module T368-SIMP-ON-RULE-REJECTED
  syntax Exp ::= a(Exp) [symbol(a)] | "b" [symbol(b)]
  rule <k> a(X) => X ... </k> [simplification]
endmodule
