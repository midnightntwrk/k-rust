// A token sort of capitalized names at the default prec 0, Name ::= r"[A-Z][a-z]*" [token], in a module that imports nothing; no literal spells Abc. The program name(Abc) and the rule's name(Abc) observe how Abc lexes in the program parser and in the rule parser, where #UpperId's regex at prec(2) and #KVariable's at prec(1) also match it.
module T437-LEXEMES-IN-RULE-VIEW
  syntax Name ::= r"[A-Z][a-z]*" [token]
  syntax Pgm ::= name(Name)
  configuration <k> $PGM:Pgm </k>
  rule <k> name(Abc) => .K </k>
endmodule
