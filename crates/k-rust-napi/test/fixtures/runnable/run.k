module RUN-SYNTAX
  imports INT-SYNTAX
  imports ID-SYNTAX
  syntax Stmt ::= Id "=" Int ";" [symbol(assign)]
  syntax Pgm ::= Stmt | Stmt Pgm [symbol(seq)]
endmodule

module RUN
  imports RUN-SYNTAX
  imports INT
  configuration <T> <k> $PGM:Pgm </k> <count> 0 </count> </T>
  rule <k> S:Stmt P:Pgm => S ~> P ... </k>
endmodule
