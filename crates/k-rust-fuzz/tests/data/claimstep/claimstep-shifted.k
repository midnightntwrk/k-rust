// Mutant of claimstep.k: `go(N)` first writes 1 to <out> (rule `mark`), and then rule `go`
// writes `10 /Int (N -Int N)` there, which has no value for any N. So on every input the step of
// `go` is undefined: the mutant ends, with no successor, at the configuration before that step,
// `<k> go(N) </k> <out> 1 </out>`, while the baseline ends with `10 /Int N` in <out> (N =/= 0) or
// stops at `<k> go(0) </k> <out> 0 </out>`. The ends differ on every input and hold only symbols
// both definitions declare: an added end (and, on all paths, a removed end), whose mutant side
// names the rule of its undefined step, and which shrinks to N = 0.

module CLAIMSTEP-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= go(Int)  [symbol(go)]
endmodule

module CLAIMSTEP
  imports CLAIMSTEP-SYNTAX
  imports INT
  imports BOOL

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [mark]: <k> go(_) ... </k> <out> 0 => 1 </out>
  rule [go]:   <k> go(N) => .K ... </k> <out> 1 => 10 /Int (N -Int N) </out>
endmodule
