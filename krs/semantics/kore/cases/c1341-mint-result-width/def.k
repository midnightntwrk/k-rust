// Three hooks whose MInt result's width only the sort context carries, at MInt{64}: Int2MInt
// (MINT.integer), lengthBytes at MInt (BYTES.lengthMInt) and size at MInt (LIST.sizeMInt).
module CASE-SYNTAX
  imports INT-SYNTAX
  imports MINT-SYNTAX
  syntax MInt{64}
  syntax S ::= "go" | c(MInt{64}, MInt{64}, MInt{64}, MInt{64}, MInt{64})
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports MINT
  imports BYTES
  imports LIST
  configuration <k> $PGM:S </k>
  rule <k> go => c(Int2MInt(5), Int2MInt(-1), Int2MInt(18446744073709551616),
                   lengthBytes(Int2Bytes(3, 6382179, BE)), size(ListItem(1) ListItem(2))) </k>
endmodule
