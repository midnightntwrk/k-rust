// KDEFRUN: a guard that depends on the open point `bytes-negative-start`
// (`kk:t447-replaceat-memset-negative-start`). `replaceAtBytes(b"abc", I -Int 7, b"xy")` at
// `I = 5` is a nonempty replacement at the negative index -2 whose end, 0, is below the length 3,
// so what it denotes is open, and so is any guard over it: a strict run stops there, and a
// default-mode run, since k-rust's DECIDE4, reads the decided default `no-value` and records it. `eq(I)` steps to `val(f(I))`, where
// `f`'s equation `f-open` is guarded by the open application beside the `owise` equation
// `f-owise`; `rl(I)` steps by the rule `rl`, guarded by the open application, and has no other
// rule. Each guard holds at `I = 7` (index 0, end 2 within the length 3: `b"xyc"`), the
// fixture's control.
module OPENGUARD-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= eq(Int) [symbol(eq)]
                | rl(Int) [symbol(rl)]
                | val(Int) [symbol(val)]
  syntax Int ::= f(Int) [function, symbol(f)]
endmodule
module OPENGUARD
  imports OPENGUARD-SYNTAX
  imports INT
  imports BOOL
  imports BYTES
  configuration <k> $PGM:Prog </k>
  rule [f-open]: f(I) => 1 requires lengthBytes(replaceAtBytes(b"abc", I -Int 7, b"xy")) >Int 0
  rule [f-owise]: f(_) => 2 [owise]
  rule [eq]: <k> eq(I) => val(f(I)) </k>
  rule [rl]: <k> rl(I) => val(1) </k>
    requires lengthBytes(replaceAtBytes(b"abc", I -Int 7, b"xy")) >Int 0
endmodule
