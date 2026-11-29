module EVIDENCE-PROBE20-FILL-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= fill(Int, Int, Int)
endmodule

module EVIDENCE-PROBE20-FILL
  imports EVIDENCE-PROBE20-FILL-SYNTAX
  imports LIST
  configuration <k> $PGM:Pgm </k>
  rule <k> fill(I, N, V) => fillList(ListItem(1) ListItem(2), I, N, V) </k>
endmodule
