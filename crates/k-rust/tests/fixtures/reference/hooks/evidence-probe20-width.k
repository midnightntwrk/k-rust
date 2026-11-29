module EVIDENCE-PROBE20-WIDTH-SYNTAX
  syntax Pgm ::= "width"
endmodule

module EVIDENCE-PROBE20-WIDTH
  imports EVIDENCE-PROBE20-WIDTH-SYNTAX
  imports MINT
  syntax MInt{64}
  configuration <k> $PGM:Pgm </k>
  rule <k> width => bitwidthMInt(0p64) </k>
endmodule
