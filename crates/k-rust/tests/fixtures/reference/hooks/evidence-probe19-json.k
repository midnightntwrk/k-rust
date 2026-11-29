requires "json.md"

module EVIDENCE-PROBE19-JSON-SYNTAX
  imports JSON-SYNTAX
  syntax Pgm ::= encode(JSON)
endmodule

module EVIDENCE-PROBE19-JSON
  imports EVIDENCE-PROBE19-JSON-SYNTAX
  imports JSON
  configuration <k> $PGM:Pgm </k>
  rule <k> encode(J) => JSON2String(J) </k>
endmodule
