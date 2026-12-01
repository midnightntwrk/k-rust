// Re-pin R0b (decision 4, finding C-09): a well-sorted List whose role symbols carry no role
// hook. k-rust's loader allows it (R1-R4: a role's hook, if it has one, is its own), so it
// compiles. Since COLLROLE (kk:t794-collection-sort-keys) a symbol plays a collection role only by
// the role's hook, so none of these symbols plays a role or carries the collection's description:
// each is a plain function symbol, and kink's census, whose rule C flags only a symbol k-rust
// treats as a role, finds the definition natural. `playedconcat.k` keeps rule C exercised.
module HOOKLESSROLE-SYNTAX
  imports INT-SYNTAX
  syntax LI [hook(LIST.List)]
  syntax LI ::= LI LI [function, total, left, assoc, symbol(_LI_), element(LIItem), unit(.LI)]
  syntax LI ::= ".LI" [function, total, symbol(.LI)]
  syntax LI ::= LIItem(Int) [function, total, symbol(LIItem)]
  syntax Prog ::= start(Int) [symbol(start)]
                | done(LI) [symbol(done)]
endmodule
module HOOKLESSROLE
  imports HOOKLESSROLE-SYNTAX
  imports INT
  configuration <k> $PGM:Prog </k>
  rule [start]: <k> start(I) => done(LIItem(I)) </k>
endmodule
