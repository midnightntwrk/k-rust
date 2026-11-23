// A constructor of the text's own sort declared under the symbol name of INT's _+Int_, with no module of INT imported, matched in a rule's left side.
module CASE-SYNTAX
  syntax Num ::= "z" | Num "+Int" Num [symbol(_+Int_)]
  syntax S ::= go(Num) | ok(Num)
endmodule
module CASE
  imports CASE-SYNTAX
  configuration <k> $PGM:S </k>
  rule <k> go(X +Int z) => ok(X) </k>
  rule <k> go(z) => ok(z +Int z) </k>
endmodule
