// Re-pin R0b after COLLROLE (decision 4, finding C-09; kk:t794-collection-sort-keys): a List
// whose `concat` key names `_LI_`, which carries no hook. Since t794 a symbol plays a collection
// role only by the role's hook, so `_LI_` is a plain symbol, and the one symbol at LI hooked
// LIST.concat, `cc`, plays the concatenation and carries LI's collection description. k-rust
// checks the role signature of the symbols the keys name, not of the symbol that stands in for
// one: `cc` takes a List and an LI, which the LIST.concat hook signature admits (each operand is
// a list whose elements are LI's), so the definition compiles. Its signature is not the
// concatenation's, `LI LI -> LI`, so kink's census rule C refuses it.
module PLAYEDCONCAT-SYNTAX
  imports INT-SYNTAX
  imports LIST
  syntax LI [hook(LIST.List)]
  syntax LI ::= LI LI [function, total, left, assoc, symbol(_LI_), element(LIItem), unit(.LI)]
  syntax LI ::= ".LI" [function, total, hook(LIST.unit), symbol(.LI)]
  syntax LI ::= LIItem(KItem) [function, total, hook(LIST.element), symbol(LIItem)]
  syntax LI ::= cc(List, LI) [function, total, hook(LIST.concat), symbol(cc)]
  syntax Prog ::= start(Int) [symbol(start)]
                | done(LI) [symbol(done)]
endmodule
module PLAYEDCONCAT
  imports PLAYEDCONCAT-SYNTAX
  imports INT
  configuration <k> $PGM:Prog </k>
  rule [start]: <k> start(I) => done(LIItem(I)) </k>
endmodule
