requires "evidence-bytes10-cases.string.k"

module BYTES10-CODEC-SYNTAX
  imports BYTES10-STRING-SYNTAX
  imports BYTES-SYNTAX
  syntax Pgm ::= dec(String, Bytes) | enc(String, String) | encChr(String, Int)
               | encAfterA(String, Int)
endmodule

module BYTES10-CODEC
  imports BYTES10-CODEC-SYNTAX
  imports BYTES10-OBSERVE
  imports BYTES
  configuration <k> $PGM:Pgm </k>
  rule <k> dec(E,B) => inspectString(decodeBytes(E,B)) </k>
  rule <k> enc(E,S) => encodeBytes(E,S) </k>
  rule <k> encChr(E,I) => encodeBytes(E,chrChar(I)) </k>
  rule <k> encAfterA(E,I) => encodeBytes(E,"A" +String chrChar(I)) </k>
endmodule
