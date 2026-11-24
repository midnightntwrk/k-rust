// The text of kk:t324-req-genless-rule without unboundVariables(X) on its first rule: X, a regular
// variable, occurs in the requires only.
module T323-REQ-UNBOUND-NOKEY
  imports BOOL
  syntax Empty
  syntax S ::= mk(Empty) [symbol(mk)] | k() [symbol(k)]
  syntax Exp ::= a() [symbol(a)] | b() [symbol(b)] | c() [symbol(c)]
  syntax Bool ::= isMk(S) [function, total, symbol(isMk)]
  rule isMk(mk(_)) => true
  rule isMk(k()) => false
  rule <k> a() => b() ... </k> requires isMk(X:S)
  rule <k> a() => c() ... </k> [owise]
endmodule
