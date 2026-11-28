module EVIDENCE-MINT4-CASES-SYNTAX
  imports MINT-SYNTAX
  syntax MInt{8}
  syntax MInt{64}
  syntax Pgm ::= add8(MInt{8}, MInt{8}) | sub8(MInt{8}, MInt{8})
               | mul8(MInt{8}, MInt{8}) | neg8(MInt{8}) | shl8(MInt{8}, MInt{8})
               | add64(MInt{64}, MInt{64}) | sub64(MInt{64}, MInt{64})
               | shl64(MInt{64}, MInt{64}) | literalShift()
endmodule

module EVIDENCE-MINT4-CASES
  imports EVIDENCE-MINT4-CASES-SYNTAX
  imports MINT
  imports INT
  configuration <k> $PGM:Pgm </k>

  syntax KItem ::= observe8(MInt{8}) [function] | result8(MInt{8}, Int, Int)
                 | observe64(MInt{64}) [function] | result64(MInt{64}, Int, Int)
  rule observe8(X) => result8(X, MInt2Unsigned(X), MInt2Signed(X))
  rule observe64(X) => result64(X, MInt2Unsigned(X), MInt2Signed(X))

  rule <k> add8(X,Y) => observe8(X +MInt Y) </k>
  rule <k> sub8(X,Y) => observe8(X -MInt Y) </k>
  rule <k> mul8(X,Y) => observe8(X *MInt Y) </k>
  rule <k> neg8(X) => observe8(--MInt X) </k>
  rule <k> shl8(X,Y) => observe8(X <<MInt Y) </k>
  rule <k> add64(X,Y) => observe64(X +MInt Y) </k>
  rule <k> sub64(X,Y) => observe64(X -MInt Y) </k>
  rule <k> shl64(X,Y) => observe64(X <<MInt Y) </k>
  // Same shift as shl64(1p64,64p64), with both operands written in the rule.
  rule <k> literalShift() => observe64(1p64 <<MInt 64p64) </k>
endmodule
