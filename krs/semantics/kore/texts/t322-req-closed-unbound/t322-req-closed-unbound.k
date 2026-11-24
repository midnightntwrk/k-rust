// A function equation whose requires holds an Int variable no argument binds, at which no integer
// makes the requires true.
module T322-REQ-CLOSED-UNBOUND
  imports INT
  syntax Int ::= f() [function, symbol(f)]
  rule f() => 0 requires 1 ==Int 2 *Int H [unboundVariables(H)]
endmodule
