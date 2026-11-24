// An existential variable held on a rewrite rule's right side only under a collection's symbols:
// a map update overwritten at the same key (gm), a range map element (gr), and a list item
// prepended to the list (gl), each in a cell of its own.
module T311-RHS-OPEN-UNDER-COLLECTION
  imports INT
  imports MAP
  imports LIST
  imports RANGEMAP
  syntax Exp ::= gm() [symbol(gm)] | gr() [symbol(gr)] | gl() [symbol(gl)]
  configuration <k> $PGM:Exp </k> <m> .Map </m> <r> .RangeMap </r> <l> .List </l>
  rule <k> gm() => .K ... </k> <m> M => M [ 0 <- ?V:Int ] [ 0 <- 1 ] </m>
  rule <k> gr() => .K ... </k> <r> _ => [0, 1) r|-> ?V:Int </r>
  rule <k> gl() => .K ... </k> <l> L => ListItem(?V:Int) L </l>
endmodule
