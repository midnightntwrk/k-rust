// An equation with both owise and priority(200), written before an equation of the default priority: the two marks state one priority, 200.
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
  rule f(_) => 0 [owise, priority(200)]
  rule f(X) => X requires X >Int 0
  rule <k> go(X) => out(f(X), f(0 -Int X)) </k>
endmodule
