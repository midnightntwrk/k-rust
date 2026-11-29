module EVIDENCE-PROBE20-SIGNED255-SYNTAX
  syntax Pgm ::= "signed255"
endmodule

module EVIDENCE-PROBE20-SIGNED255
  imports EVIDENCE-PROBE20-SIGNED255-SYNTAX
  imports INT
  imports MINT
  syntax MInt{64}
  configuration <k> $PGM:Pgm </k>
  rule <k> signed255 => MInt2Signed(Int2MInt(255):MInt{64}) </k>
endmodule
