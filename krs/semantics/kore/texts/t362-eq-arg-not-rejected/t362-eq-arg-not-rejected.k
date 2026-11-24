// #Not in a function equation's argument.
module T362-EQ-ARG-NOT-REJECTED
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(#Not(0)) => 1
  rule f(0) => 0
endmodule
