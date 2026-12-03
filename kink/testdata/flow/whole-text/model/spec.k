// Flow fixture (whole-text report): the contrast to `../nomodel`, a definition with no
// equation of its own at a hooked symbol, so no sentence k-rust decides false. The prelude's
// own ceil equation at MAP.concat is still found and not decided (hook-never-paired, a form
// measured, not refused), so the answer is an `undecided` list, not "none".
module MODEL
  syntax Pgm ::= "go" | "done"
  configuration <k> $PGM:Pgm </k>
  rule <k> go => done </k>
endmodule
