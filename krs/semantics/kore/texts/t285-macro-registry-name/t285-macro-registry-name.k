// A macro declared under the symbol name of INT's _/Int_, with no module that declares INT's
// _/Int_ imported (INT-SYNTAX gives the sort Int and its literals only), used in a rule.
module T285-MACRO-REGISTRY-NAME-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= go(Int) [symbol(go)] | done(Int) [symbol(done)]
  syntax Int ::= Int "/Int" Int [macro, symbol(_/Int_)]
endmodule

module T285-MACRO-REGISTRY-NAME
  imports T285-MACRO-REGISTRY-NAME-SYNTAX
  configuration <k> $PGM:Cmd </k>
  rule I /Int _ => I
  rule [go]: <k> go(N) => done(N /Int 0) </k>
endmodule
