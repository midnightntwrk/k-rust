// A literal token production that writes its own prec(1), "abc", matched at its whole length by Name's regex at prec(2); Pgm observes how "abc" lexes.
module T433-LITERAL-OWN-PREC-BEFORE-REGEX
  syntax Name ::= r"[a-c]+" [token, prec(2)]
  syntax Kw ::= "abc" [token, prec(1)]
  syntax Pgm ::= kw(Kw) | name(Name)
  configuration <k> $PGM:Pgm </k>
endmodule
