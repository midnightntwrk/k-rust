module ENDIAN-SYNTAX
  syntax Pgm ::= "go"
endmodule

module ENDIAN
  imports ENDIAN-SYNTAX
  imports INT
  imports BYTES
  configuration <k> $PGM:Pgm </k>
  syntax Pgm ::= res(Int, Int, Int, Bytes)
  rule <k> go => res(Bytes2Int(Int2Bytes(2, 258, BE), LE, Unsigned),
                     Bytes2Int(Int2Bytes(2, -2, BE), LE, Signed),
                     Bytes2Int(Int2Bytes(2, -2, BE), BE, Unsigned),
                     Int2Bytes(2, 258, LE)) </k>
endmodule
