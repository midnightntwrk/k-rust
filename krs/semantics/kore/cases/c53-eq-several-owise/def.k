// Several [owise] equations of one function, of one priority and in no order among themselves, two of which apply at some arguments and agree there.
module CASE-SYNTAX
  imports INT-SYNTAX
  syntax S ::= go(Int) | out(Int, Int, Int, Int)
  syntax Int ::= f(Int) [function]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:S </k>
  rule f(0) => 0
  rule f(X) => 1 requires X >Int 0 [owise]
  rule f(X) => 1 requires X >Int 10 [owise]
  rule f(X) => 2 requires X <Int 0 [owise]
  rule <k> go(X) => out(f(0), f(5), f(X), f(0 -Int X)) </k>
endmodule
