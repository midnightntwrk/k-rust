// The manual's anywhere example, Stmt ";" Stmt and its re-association rule, beside two other
// constructors of Stmt, skip() and brk(), and wrap(Stmt), whose anywhere rule equates wrap(skip())
// with skip(). The run asks, at terms no anywhere rule reduces, whether a rule whose left side is
// another production's term applies to them, and what ==K says of them.
module T816-ANYWHERE-PRODUCTION-APART
  imports BOOL
  imports K-EQUAL
  imports LIST
  syntax Stmt ::= skip() [symbol(skip)] | brk() [symbol(brk)]
                | wrap(Stmt) [symbol(wrap)]
                | Stmt ";" Stmt [symbol(seq)]
  rule (S1 ; S2) ; S3 => S1 ; (S2 ; S3) [anywhere]
  rule wrap(skip()) => skip() [anywhere]

  syntax Pgm ::= go() [symbol(go)]
  syntax Probe ::= probe(Stmt) [symbol(probe)]
                 | facts(Bool, Bool, Bool, Bool, Bool) [symbol(facts)]
  syntax Seen ::= sawSkip() [symbol(sawSkip)] | sawBrk() [symbol(sawBrk)]
                | sawSeq(Stmt, Stmt) [symbol(sawSeq)] | sawWrap(Stmt) [symbol(sawWrap)]
  configuration <k> $PGM:Pgm </k> <log> .List </log>

  // Four probes, then five comparisons. skip() ; brk() and wrap(brk()) are reduced by neither
  // anywhere rule; wrap(skip()) and (skip() ; brk()) ; skip() are.
  rule <k> go()
        => probe(skip() ; brk()) ~> probe(wrap(brk())) ~> probe(wrap(skip()))
        ~> probe((skip() ; brk()) ; skip())
        ~> facts((skip() ; brk()) ==K skip(),
                 wrap(brk()) ==K brk(),
                 (skip() ; brk()) ==K (brk() ; skip()),
                 wrap(skip()) ==K skip(),
                 ((skip() ; brk()) ; skip()) ==K (skip() ; (brk() ; skip())))
       </k>
  // Each probe is consumed by the rules whose left side matches the probed term.
  rule <k> probe(skip()) => .K ... </k> <log> ... .List => ListItem(sawSkip()) </log>
  rule <k> probe(brk()) => .K ... </k> <log> ... .List => ListItem(sawBrk()) </log>
  rule <k> probe(S1 ; S2) => .K ... </k> <log> ... .List => ListItem(sawSeq(S1, S2)) </log>
  rule <k> probe(wrap(S)) => .K ... </k> <log> ... .List => ListItem(sawWrap(S)) </log>
endmodule
