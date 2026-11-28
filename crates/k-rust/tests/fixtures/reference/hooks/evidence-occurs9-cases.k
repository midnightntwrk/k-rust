module EVIDENCE-OCCURS9-CASES-SYNTAX
  syntax U ::= T
  syntax T ::= "z" [symbol(z)] | s(U) [symbol(s)]
  syntax Pgm ::= check(T, T) [symbol(check)] | hold(T) [symbol(hold)] | "found" [symbol(found)]
endmodule

module EVIDENCE-OCCURS9-CASES
  imports EVIDENCE-OCCURS9-CASES-SYNTAX
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>

  rule <k> check(X, X) => found </k> [label(same)]
endmodule
