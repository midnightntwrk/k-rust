// Re-pin R0b (decision 1, findings D-10, E-10, E-11): a rule that lists a map's keys, an order
// domains.md does not fix and k-rust chooses.
// Since k-rust's collection-member-order (`58cf0652cf`) that order is the open point
// `collection-member-order`: an execution notes no `order` mark, and a strict run stopped before
// `start`'s step. Since k-rust T451RESID (`fcc789c0c0`) no evaluation answers the point: `start`
// steps to `keys(keys_list(...))` in both modes and ends there, an end that is no value (TV-01).
module IMPLCHOSEN-SYNTAX
  imports INT-SYNTAX
  imports LIST
  syntax Prog ::= start(Int) [symbol(start)]
                | keys(List) [symbol(keys)]
                | count(Int) [symbol(count)]
endmodule
module IMPLCHOSEN
  imports IMPLCHOSEN-SYNTAX
  imports INT
  imports MAP
  imports LIST
  configuration <k> $PGM:Prog </k>
  rule [start]: <k> start(I) => keys(keys_list((1 |-> I) (2 |-> I))) </k>
  rule [count]: <k> count(I) => keys(ListItem(I)) </k>
endmodule
