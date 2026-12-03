// Flow fixture (whole-text report): a definition one of whose own sentences k-rust decides
// false of every model. `B orBool true = B` is an equation at the symbol hooked BOOL.or, and
// beside the prelude's `false orBool B => B` it states false = true at `false orBool true`
// (kk:t340-hook-eq-values), so the text has no model. The run itself is unaffected: k-rust's
// library execute does not apply that answer, and kink-flow only reports it.
module NOMODEL
  imports BOOL
  syntax Pgm ::= "go" | "done"
  configuration <k> $PGM:Pgm </k>
  rule B:Bool orBool true => B
  rule <k> go => done </k>
endmodule
