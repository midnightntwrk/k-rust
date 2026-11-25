// A keyword ("abc") and a literal token ("xyz"), neither writing a prec attribute, each matched at its whole length by Name's regex at prec(2); Pgm observes how each lexes.
module T432-LITERAL-BEFORE-REGEX
  syntax Name ::= r"[a-cx-z]+" [token, prec(2)]
  syntax Kw ::= "abc"
  syntax Lit ::= "xyz" [token]
  syntax Pgm ::= kw(Kw) | lit(Lit) | name(Name)
  configuration <k> $PGM:Pgm </k>
endmodule
