// Function equations whose requires holds a variable no argument binds, of a sort whose only
// non-nullary constructor takes a sort with no constructor (Empty): f, whose requires no closed
// term satisfies, and fw, whose requires the constant d satisfies.
module T321-REQ-GENLESS
  imports INT
  imports BOOL
  syntax Empty
  syntax S ::= "a" [symbol(a)] | c(Empty) [symbol(c)]
  syntax T ::= "b" [symbol(b)] | e(Empty) [symbol(e)] | "d" [symbol(d)]
  syntax Bool ::= isC(S) [function, total, symbol(isC)] | isE(T) [function, total, symbol(isE)]
  rule isC(c(_)) => true
  rule isC(_) => false [owise]
  rule isE(e(_)) => true
  rule isE(d) => true
  rule isE(_) => false [owise]
  syntax Int ::= f(Int) [function, symbol(f)] | fw(Int) [function, symbol(fw)]
  rule f(_) => 1 requires isC(H:S) [unboundVariables(H)]
  rule f(_) => 0 [owise]
  rule fw(_) => 1 requires isE(H:T) [unboundVariables(H)]
  rule fw(_) => 0 [owise]
endmodule
