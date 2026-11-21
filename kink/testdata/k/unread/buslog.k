// A machine whose bus log only grows, for a return up to a cell no step reads (k-rust-backend
// `rewrite::unread_cells`; kink-campaign tests/unread_cells.rs). `step` moves `<pc>` up to 5 and
// appends each value it leaves to `<bus>`; at 3 `jump` goes on to 4 in its place, and at 5 `finish`
// ends the run. No rule reads `<bus>`: each appends to it or holds it as a frame. The mutation the
// test makes: jump's 4 becomes 1, so the mutant runs 1, 2, 3, 1, ... forever, its log growing by
// one item a step, and no state of its path recurs.
module BUSLOG-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= "run" [symbol(run)]
               | "done" [symbol(done)]
endmodule
module BUSLOG
  imports BUSLOG-SYNTAX
  imports INT
  imports BOOL
  imports LIST
  configuration <k> $PGM:Cmd </k> <pc> 0 </pc> <bus> .List </bus>
  rule [step]: <k> run </k> <pc> P => P +Int 1 </pc> <bus> L => L ListItem(P) </bus> requires P <Int 5
  rule [jump]: <k> run </k> <pc> 3 => 4 </pc> <bus> L => L ListItem(3) </bus> [priority(10)]
  rule [finish]: <k> run => done </k> <pc> 5 </pc>
endmodule
