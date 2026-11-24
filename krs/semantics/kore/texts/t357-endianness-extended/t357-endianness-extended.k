// Constructors added to Endianness and Signedness, BYTES' sorts of byte order and signedness, and
// Bytes2Int applied at each.
module T357-ENDIANNESS-EXTENDED
  imports BYTES
  imports INT
  syntax Endianness ::= "ME" [symbol(middleEndianBytes)]
  syntax Signedness ::= "Biased" [symbol(biasedBytes)]
  syntax Int ::= atME() [function, symbol(atME)] | atBiased() [function, symbol(atBiased)]
  rule atME() => Bytes2Int(b"ab", ME, Unsigned)
  rule atBiased() => Bytes2Int(b"a", BE, Biased)
endmodule
