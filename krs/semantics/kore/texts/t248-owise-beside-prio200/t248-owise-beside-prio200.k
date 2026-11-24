// An [owise] equation beside an equation of priority 200, and an [owise] rewrite rule beside a
// rewrite rule of priority 200.
module T248-OWISE-BESIDE-PRIO200
  imports INT
  imports BOOL
  syntax Int ::= f(Int) [function, symbol(f)]
  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c(Int) [symbol(c)]
  configuration <k> $PGM:Cmd </k>
  rule f(_) => 0 [owise]
  rule f(X) => X [priority(200)]
  rule <k> a(X) => b(X) </k> [owise]
  rule <k> a(X) => c(X) </k> [priority(200)]
endmodule
