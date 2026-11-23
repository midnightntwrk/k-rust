module RR-A-CONFIG-VAR-LEAF
  imports INT
  syntax Mode ::= fast() [symbol(fast)] | slow() [symbol(slow)]
  syntax Exp ::= go() [symbol(go)]
  configuration <t> <k> $PGM:Exp </k> <mode> $MODE:Mode </mode> </t>
  rule <k> go() => .K </k> <mode> fast() </mode>
endmodule
