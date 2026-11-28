module LENGTHBYTES15-SYNTAX
  imports BYTES-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= measure(Bytes) | padded(Int)
endmodule

module LENGTHBYTES15-COMMON
  imports LENGTHBYTES15-SYNTAX
  imports BYTES
  imports MINT
  configuration <k> $PGM:Pgm </k>
  syntax KItem ::= readings(Int, Int)
  rule <k> padded(N) => measure(padRightBytes(b"", N, 0)) </k>
endmodule

// Select one main module per compilation so each width reaches code generation independently.
module LENGTHBYTES15-W64
  imports LENGTHBYTES15-COMMON
  syntax MInt{64}
  syntax KItem ::= observe64(MInt{64}) [function]
  rule <k> measure(B) => observe64(lengthBytes(B)) </k>
  rule observe64(X) => readings(MInt2Unsigned(X), MInt2Signed(X))
endmodule

module LENGTHBYTES15-W8
  imports LENGTHBYTES15-COMMON
  syntax MInt{8}
  syntax KItem ::= observe8(MInt{8}) [function]
  rule <k> measure(B) => observe8(lengthBytes(B)) </k>
  rule observe8(X) => readings(MInt2Unsigned(X), MInt2Signed(X))
endmodule

module LENGTHBYTES15-W16
  imports LENGTHBYTES15-COMMON
  syntax MInt{16}
  syntax KItem ::= observe16(MInt{16}) [function]
  rule <k> measure(B) => observe16(lengthBytes(B)) </k>
  rule observe16(X) => readings(MInt2Unsigned(X), MInt2Signed(X))
endmodule

module LENGTHBYTES15-W32
  imports LENGTHBYTES15-COMMON
  syntax MInt{32}
  syntax KItem ::= observe32(MInt{32}) [function]
  rule <k> measure(B) => observe32(lengthBytes(B)) </k>
  rule observe32(X) => readings(MInt2Unsigned(X), MInt2Signed(X))
endmodule

module LENGTHBYTES15-W256
  imports LENGTHBYTES15-COMMON
  syntax MInt{256}
  syntax KItem ::= observe256(MInt{256}) [function]
  rule <k> measure(B) => observe256(lengthBytes(B)) </k>
  rule observe256(X) => readings(MInt2Unsigned(X), MInt2Signed(X))
endmodule
