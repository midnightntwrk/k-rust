// A main syntax module that imports DOMAINS-SYNTAX, and through it ID-SYNTAX, whose Id declares no regex; Name ::= r"[a-z]+" [token, prec(1)] matches every lower-case name. id(abc) and name(abc) observe how abc lexes in the program parser: with ID-SYNTAX-PROGRAM-PARSING in view, #LowerId's regex at prec(2) is tried first and abc is an Id; without it, abc is a Name.
module T438-ID-SYNTAX-PROGRAM-VIEW-SYNTAX
  imports DOMAINS-SYNTAX
  syntax Name ::= r"[a-z]+" [token, prec(1)]
  syntax Pgm ::= id(Id) | name(Name)
endmodule

module T438-ID-SYNTAX-PROGRAM-VIEW
  imports T438-ID-SYNTAX-PROGRAM-VIEW-SYNTAX
  configuration <k> $PGM:Pgm </k>
endmodule
