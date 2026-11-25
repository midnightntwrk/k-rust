// A literal token production that writes its own prec(1), "abc", written in a rule, where #LowerId at prec(2) and KLabel's regex at prec(1) also match it at its whole length; the rule and Pgm observe how "abc" lexes.
module T435-LITERAL-RULE-VIEW
  syntax Kw ::= "abc" [token, prec(1)]
  syntax Pgm ::= kw(Kw)
  configuration <k> $PGM:Pgm </k>
  rule <k> kw(abc) => .K </k>
endmodule
