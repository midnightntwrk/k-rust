module CANONICAL-SYNTAX
  imports INT-SYNTAX
endmodule

module CANONICAL
  imports CANONICAL-SYNTAX
  imports INT
  imports SET
  imports LIST
  imports MAP
  syntax Answer ::= done(Set)   [symbol(done)]
                  | trace(List) [symbol(trace)]
                  | store(Map)  [symbol(store)]
  configuration <k> $PGM:Int </k>
endmodule
