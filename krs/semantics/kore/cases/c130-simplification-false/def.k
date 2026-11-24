// A simplification with an ensures beside a function's one equation, of priority 40, at a point where the ensures is false.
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
  rule f(X) => X [priority(40)]
  rule f(f(X)) => f(X) ensures X >=Int 0 [simplification]
  rule <k> go(X) => out(f(f(X))) </k>
endmodule
