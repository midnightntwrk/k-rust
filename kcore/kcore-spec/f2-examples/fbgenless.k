// The 2d text of findings/work/creview-2026-11-23/n3-genless.md (ticket
// CORE2.fallback-genless-witness): clgenless.k with `f`'s `[owise]` clause removed (here `g`), and
// a consumer `h` that branches on `g(N) ==Int 1`. `isC` is false at every value of S (Empty has no
// value), so `g`'s only clause fails at every value of H; but every model of the text gives Empty
// an element y, where `isC(c(y))` is true, so the text makes `g(0)` 1 and `h(0)` 7.
module FBGENLESS
  imports INT
  imports BOOL
  syntax Empty
  syntax S ::= "a" [symbol(a)] | c(Empty) [symbol(c)]
  syntax Bool ::= isC(S) [function, total, symbol(isC)]
  rule isC(c(_)) => true
  rule isC(_) => false [owise]
  syntax Int ::= g(Int) [function, symbol(g)] | h(Int) [function, symbol(h)]
  rule g(_) => 1 requires isC(H:S) [unboundVariables(H)]
  rule h(N) => 7 requires g(N) ==Int 1
  rule h(_) => 8 [owise]
  syntax KItem ::= "go" [symbol(go)]
  rule <k> go => h(0) </k>
endmodule
