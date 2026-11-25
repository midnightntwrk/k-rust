// "abc" as the keyword of an ordinary production and as the literal of a token production at prec(1); the program sort Pgm observes how "abc" lexes.
module T431-LITERAL-KEYWORD-AND-TOKEN
  syntax Exp ::= "abc"
  syntax Foo ::= "abc" [token, prec(1)]
  syntax Pgm ::= exp(Exp) | foo(Foo)
  configuration <k> $PGM:Pgm </k>
endmodule
