// An equation with both owise and priority(40), beside an equation of the default priority: which priority it has, and so what f(5) is.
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
  rule f(X) => X requires X >Int 0
  rule f(_) => 0 [owise, priority(40)]
  rule <k> go(X) => out(f(X), f(0 -Int X)) </k>
endmodule
