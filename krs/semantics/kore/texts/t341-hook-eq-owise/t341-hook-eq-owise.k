// A function of the text hooked to INT.add, with two equations of its own: plus(X, 0) => X, and an
// [owise] equation beside it.
module T341-HOOK-EQ-OWISE
  imports INT
  imports BOOL
  syntax Int ::= plus(Int, Int) [function, total, hook(INT.add), symbol(plus)]
  rule plus(X, 0) => X
  rule plus(X, Y) => X +Int Y [owise]
endmodule
