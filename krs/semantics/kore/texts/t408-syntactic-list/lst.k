module LST
  imports INT
  syntax Is ::= List{Int, ","} [symbol(isCons), terminator-symbol(isNil)]
  syntax Ss ::= Is | s(Int) [symbol(s)]
endmodule
