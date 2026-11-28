module EVIDENCE-OCCURS8-CASES-SYNTAX
  syntax T ::= "z" [symbol(z)] | s(T) [symbol(s)]
  syntax Pgm ::= check(T, T) [symbol(check)] | hold(T) [symbol(hold)] | "found" [symbol(found)]
endmodule

module EVIDENCE-OCCURS8-CASES
  imports EVIDENCE-OCCURS8-CASES-SYNTAX
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>

  rule <k> check(X, X) => found </k> [label(same)]
endmodule
