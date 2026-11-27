// An Endianness and a Signedness value that are no constructor of BYTES, and the three conversions
// between Int and Bytes applied at them.
module T494-BYTES-FOREIGN-ENUM-VALUE
  imports BYTES
  imports INT
  syntax Endianness ::= "ME" [symbol(middleEndianBytes)]
  syntax Signedness ::= "Biased" [symbol(biasedBytes)]
  syntax Int ::= b2iME() [function, symbol(b2iME)]
  syntax Bytes ::= i2bME() [function, symbol(i2bME)]
                 | i2bNoLenME() [function, symbol(i2bNoLenME)]
                 | i2bNoLenZeroME() [function, symbol(i2bNoLenZeroME)]
                 | i2bNoLenBiased() [function, symbol(i2bNoLenBiased)]
  rule b2iME() => Bytes2Int(b"ab", ME, Unsigned)
  rule i2bME() => Int2Bytes(2, 24930, ME)
  rule i2bNoLenME() => Int2Bytes(24930, ME, Unsigned)
  rule i2bNoLenZeroME() => Int2Bytes(0, ME, Biased)
  rule i2bNoLenBiased() => Int2Bytes(97, BE, Biased)
endmodule
