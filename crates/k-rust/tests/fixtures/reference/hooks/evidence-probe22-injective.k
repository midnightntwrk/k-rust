module EVIDENCE-PROBE22-SYNTAX
  syntax A ::= "a" [symbol(a)] | "b" [symbol(b)] | "c" [symbol(c)] | "ok" [symbol(ok)]
  syntax A ::= f(A) [symbol(f), function, injective
                    ]
  syntax A ::= g(A) [symbol(g)] | hold(A, A) [symbol(hold)]
endmodule

module EVIDENCE-PROBE22
  imports EVIDENCE-PROBE22-SYNTAX
  imports K-EQUAL
  configuration <k> $PGM:A </k>

  rule f(a) => a
  rule f(b) => a
  rule <k> g(Z) => ok </k> requires Z ==K f(b)
endmodule
