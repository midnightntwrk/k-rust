// t428's token production in a module that imports INT-SYNTAX, which brings Int's r"[0-9]+" [prefer, token, prec(2)].
module T429-TOKEN-TWO-PREC-INT-SYNTAX
  imports INT-SYNTAX
  syntax Foo ::= r"[0-9]+" [token]
endmodule
