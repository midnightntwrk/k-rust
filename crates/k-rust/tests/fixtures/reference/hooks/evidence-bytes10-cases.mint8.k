module BYTES10-MINT8-SYNTAX
  imports INT-SYNTAX
  imports BYTES-SYNTAX
  imports MINT-SYNTAX
  syntax MInt{8}
  syntax Bytes ::= "b200" [function]
  syntax Pgm ::= getM(Bytes, MInt{8}) | getI(Bytes, Int)
               | putM(Bytes, MInt{8}, MInt{8}) | putI(Bytes, Int, Int)
               | subM(Bytes, MInt{8}, MInt{8}) | subI(Bytes, Int, Int)
               | replM(Bytes, MInt{8}, Bytes) | replI(Bytes, Int, Bytes)
               | leftM(Bytes, MInt{8}, MInt{8}) | leftI(Bytes, Int, Int)
               | rightM(Bytes, MInt{8}, MInt{8}) | rightI(Bytes, Int, Int)
endmodule

module BYTES10-MINT8
  imports BYTES10-MINT8-SYNTAX
  imports BYTES
  configuration <k> $PGM:Pgm </k>
  rule b200 => Int2Bytes(200,0,BE)
  rule <k> getM(B,I) => B[I] </k>
  rule <k> getI(B,I) => B[I] </k>
  rule <k> putM(B,I,V) => B[I <- V] </k>
  rule <k> putI(B,I,V) => B[I <- V] </k>
  rule <k> subM(B,I,J) => substrBytes(B,I,J) </k>
  rule <k> subI(B,I,J) => substrBytes(B,I,J) </k>
  rule <k> replM(B,I,S) => replaceAtBytes(B,I,S) </k>
  rule <k> replI(B,I,S) => replaceAtBytes(B,I,S) </k>
  rule <k> leftM(B,N,V) => padLeftBytes(B,N,V) </k>
  rule <k> leftI(B,N,V) => padLeftBytes(B,N,V) </k>
  rule <k> rightM(B,N,V) => padRightBytes(B,N,V) </k>
  rule <k> rightI(B,N,V) => padRightBytes(B,N,V) </k>
endmodule
