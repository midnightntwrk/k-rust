// e3-mint's declarations, and a rule whose right side applies the constructor a over MInt{8} to
// the literal 3p8: the literal is a constructor's argument, not a K item under inj.
module E5-MINT-LITERAL
  imports MINT
  imports INT
  syntax MInt{8}
  syntax Exp ::= a(MInt{8}) [symbol(a)] | b(Int) [symbol(b)]
  rule <k> b(1) => a(3p8) ... </k>
endmodule
