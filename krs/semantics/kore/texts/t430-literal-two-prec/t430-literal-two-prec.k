// One literal, "abc", in two token productions at two precedences; the program sort Pgm observes which sort "abc" lexes as.
module T430-LITERAL-TWO-PREC
  syntax Foo ::= "abc" [token, prec(1)]
  syntax Bar ::= "abc" [token, prec(2)]
  syntax Pgm ::= foo(Foo) | bar(Bar)
  configuration <k> $PGM:Pgm </k>
endmodule
