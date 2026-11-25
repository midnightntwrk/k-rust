// A token production in a module that imports nothing (K's regression test checks/invalidPrec.k, module renamed).
module T428-TOKEN-TWO-PREC
  syntax Foo ::= r"[0-9]+" [token]
endmodule
