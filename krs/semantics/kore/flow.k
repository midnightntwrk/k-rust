// flow.k: the declared ends of kore.k, for the kink flow (FLOW.toml) alone.
//
// kore.k is the text of the KORE-in-K row, and this file leaves it as it is: it imports kore.k's
// main module and adds only the functions FLOW.toml's `[[end]]` names, which no rule of kore.k
// applies.
//
// A run of kore.k ends where no rule applies. Every rule of the search leads from pgm(D, T) to
// done(Fs) or to refused(W): init takes every pgm(D, T) whose fault(D, T) is fine and refuse every
// other, so every pgm whose fault has a value; init-bot and init-ok take every start, run-done and
// run-next every run, visit-final and visit-step every visit whose step is stuck or next(_) (the
// only values of Step), push-done, push-new and push-seen every push; no rule applies to done(Fs)
// or to refused(W). So an end of a run is done(Fs), which has finished: Fs is its answer, the final
// configurations of the object definition; or refused(W), which is refused, W kore.k's reason (its
// "well-formedness" section), one declared end below for each reason. A path on which some function
// has no value takes an undefined step and has no end. An end of another form holds no declared end,
// which kink reports as a gap (`undeclared-end`), a fault of kore.k.

requires "kore.k"

module KORE-FLOW
  imports KORE

  syntax Bool ::= finished(KCell) [function, total, symbol(finished)]
  rule [finished-done]: finished(<k> done(_) </k>) => true
  rule [finished-not]: finished(_) => false [owise]

  // the definition gives an [owise] axiom no single priority: the text leaves the order open
  syntax Bool ::= refusedOwisePriority(KCell) [function, total, symbol(refusedOwisePriority)]
  rule [refused-owise-priority]: refusedOwisePriority(<k> refused(owisePriority) </k>) => true
  rule [refused-owise-priority-not]: refusedOwisePriority(_) => false [owise]

  // a Map or Set pattern that is not element patterns and at most one frame: no encoding of a text
  syntax Bool ::= refusedColFrames(KCell) [function, total, symbol(refusedColFrames)]
  rule [refused-col-frames]: refusedColFrames(<k> refused(colFrames) </k>) => true
  rule [refused-col-frames-not]: refusedColFrames(_) => false [owise]

  // an operation code of no hook: no encoding of a text
  syntax Bool ::= refusedHookCode(KCell) [function, total, symbol(refusedHookCode)]
  rule [refused-hook-code]: refusedHookCode(<k> refused(hookCode) </k>) => true
  rule [refused-hook-code-not]: refusedHookCode(_) => false [owise]

  // an injection along no stated subsort: no encoding of a text
  syntax Bool ::= refusedInjSubsort(KCell) [function, total, symbol(refusedInjSubsort)]
  rule [refused-inj-subsort]: refusedInjSubsort(<k> refused(injSubsort) </k>) => true
  rule [refused-inj-subsort-not]: refusedInjSubsort(_) => false [owise]
endmodule
