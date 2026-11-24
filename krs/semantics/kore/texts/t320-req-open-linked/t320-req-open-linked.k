// A rewrite rule whose requires holds a variable no side binds (H), linked by the requires to a
// variable of the right side that the left side does not bind (X); both named in unboundVariables.
module T320-REQ-OPEN-LINKED
  imports INT
  syntax Exp ::= a() [symbol(a)] | b(Int) [symbol(b)]
  rule <k> a() => b(X) ... </k> requires X ==Int 2 *Int H [unboundVariables(X, H)]
endmodule
