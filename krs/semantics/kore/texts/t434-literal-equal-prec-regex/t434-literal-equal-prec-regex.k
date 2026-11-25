// A literal token production that writes its own prec(2), "abc", matched at its whole length by Name's regex at the same prec(2); Pgm observes how "abc" lexes.
module T434-LITERAL-EQUAL-PREC-REGEX
  syntax Name ::= r"[a-c]+" [token, prec(2)]
  syntax Kw ::= "abc" [token, prec(2)]
  syntax Pgm ::= kw(Kw) | name(Name)
  configuration <k> $PGM:Pgm </k>
endmodule
