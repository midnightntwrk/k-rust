// flow.k: the declared ends of kore.k, for the kink flow (FLOW.toml) alone.
//
// kore.k is the text of the KORE-in-K row, and this file leaves it as it is: it imports kore.k's
// main module and adds only the functions FLOW.toml's `[[end]]` names, which no rule of kore.k
// applies.
//
// A run of kore.k ends where no rule applies. Every rule of the search leads from pgm(D, T) to
// done(Fs): init gives start(D, eval(D, T)), init-bot and init-ok take every start, run-done and
// run-next every run, visit-final and visit-step every visit whose step is stuck or next(_) (the
// only values of Step), push-done, push-new and push-seen every push. So an end of a run is
// done(Fs), and the run has finished: Fs is its answer, the final configurations of the object
// definition. A path on which some function has no value takes an undefined step and has no end.
// kore.k refuses no program, so no end is declared refused: an end other than done(_) holds no
// declared end, which kink reports as a gap (`undeclared-end`), a fault of kore.k.

requires "kore.k"

module KORE-FLOW
  imports KORE

  syntax Bool ::= finished(KCell) [function, total, symbol(finished)]
  rule [finished-done]: finished(<k> done(_) </k>) => true
  rule [finished-not]: finished(_) => false [owise]
endmodule
