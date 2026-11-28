// Function equations whose argument pattern is K |-> V M: total sums the values, whichever entry
// each step takes; hasBig takes an entry whose value satisfies its requires, which is not the first
// entry of the map, and states true at every such entry, and its [owise] equation applies to no map
// that has such an entry.
module CASE-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  imports MAP
  syntax S ::= go(Map) | r(Int, Bool)
  syntax Int ::= total(Map) [function]
  syntax Bool ::= hasBig(Map) [function]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  imports MAP
  configuration <k> $PGM:S </k>
  rule total(.Map) => 0
  rule total(_:Int |-> V:Int M:Map) => V +Int total(M)
  rule hasBig(_:Int |-> V:Int _:Map) => true requires V >Int 15
  rule hasBig(_) => false [owise]
  rule <k> go(M) => r(total(M), hasBig(M)) </k>
endmodule
