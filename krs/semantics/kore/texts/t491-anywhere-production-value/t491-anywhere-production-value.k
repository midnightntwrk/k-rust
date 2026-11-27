// A production with no function attribute and an anywhere rule over it, in the shape of an
// indexing expression E [ Es ], and a run whose one step has on its right side an application of
// that production which no rule reduces.
module T491-ANYWHERE-PRODUCTION-VALUE
  imports INT
  syntax Exp ::= Int | a() [symbol(a)]
               | Exp "[" Exps "]" [symbol(idx)]
  syntax Exps ::= ".Exps" [symbol(nil)] | Exp "," Exps [symbol(cons)]
  // Indexing by no index is the expression itself, wherever it stands.
  rule E:Exp [ .Exps ] => E [anywhere]
  syntax Pgm ::= go() [symbol(go)] | done(Exp) [symbol(done)]
  configuration <k> $PGM:Pgm </k>
  // The run's one step: its right side holds a() [ 1 , .Exps ], which no rule reduces.
  rule <k> go() => done(a() [ 1 , .Exps ]) </k>
endmodule
