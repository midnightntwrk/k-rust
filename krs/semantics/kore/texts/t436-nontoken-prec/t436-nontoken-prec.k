// An ordinary (non-token) production that writes prec(-1), "ab" "!", beside Name's regex at prec(1), which matches the keyword "ab" at its whole length; Pgm observes how "ab" lexes.
module T436-NONTOKEN-PREC
  syntax Name ::= r"[ab]+" [token, prec(1)]
  syntax Bar ::= "ab" "!" [prec(-1)]
  syntax Pgm ::= key(Bar) | name(Name)
  configuration <k> $PGM:Pgm </k>
endmodule
