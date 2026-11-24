// A macro declared under the symbol name of INT's _/Int_, with no module that declares INT's _/Int_
// imported: its rule expands each use during compilation, so ok(N /Int 0) is ok(N).
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= go(Int) | ok(Int)
  syntax Int ::= Int "/Int" Int [macro, symbol(_/Int_)]
endmodule
module CASE
  imports CASE-SYNTAX
  configuration <k> $PGM:S </k>
  rule I /Int _ => I
  rule <k> go(N) => ok(N /Int 0) </k>
endmodule
