// An equation of priority(200) without owise, written before an equation of the default priority: it is tried only where the other has been shown not to apply.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= go(Int) | out(Int, Int)
  syntax Int ::= f(Int) [function]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:S </k>
  rule f(_) => 0 [priority(200)]
  rule f(X) => X requires X >Int 0
  rule <k> go(X) => out(f(X), f(0 -Int X)) </k>
endmodule
