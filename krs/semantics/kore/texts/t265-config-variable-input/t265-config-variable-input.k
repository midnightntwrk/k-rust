// A configuration variable other than $PGM, beside $PGM.
module T265-CONFIG-VARIABLE-INPUT
  imports INT
  syntax Exp ::= go() [symbol(go)]
  syntax Mode ::= fast() [symbol(fast)] | slow() [symbol(slow)]
  configuration <k> $PGM:Exp </k> <mode> $MODE:Mode </mode>
  rule <k> go() => .K </k> <mode> fast() => slow() </mode>
endmodule
