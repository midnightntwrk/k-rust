// An equation of priority 250 beside an [owise] equation: which of the two gives f(3).
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= go(Int) | out(Int)
  syntax Int ::= f(Int) [function]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:S </k>
  rule f(X) => X [priority(250)]
  rule f(_) => 0 [owise]
  rule <k> go(X) => out(f(X)) </k>
endmodule
