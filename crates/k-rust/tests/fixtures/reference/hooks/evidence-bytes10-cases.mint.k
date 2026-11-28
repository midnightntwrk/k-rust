module BYTES10-MINT-SYNTAX
  imports INT-SYNTAX
  imports BYTES-SYNTAX
  imports MINT-SYNTAX
  syntax MInt{64}
  syntax Pgm ::= getM(Bytes, MInt{64}) | getI(Bytes, Int)
               | putM(Bytes, MInt{64}, MInt{64}) | putI(Bytes, Int, Int)
               | subM(Bytes, MInt{64}, MInt{64}) | subI(Bytes, Int, Int)
               | replM(Bytes, MInt{64}, Bytes) | replI(Bytes, Int, Bytes)
               | leftM(Bytes, MInt{64}, MInt{64}) | leftI(Bytes, Int, Int)
               | rightM(Bytes, MInt{64}, MInt{64}) | rightI(Bytes, Int, Int)
endmodule

module BYTES10-MINT
  imports BYTES10-MINT-SYNTAX
  imports BYTES
  configuration <k> $PGM:Pgm </k>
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
