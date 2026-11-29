// State matches and committed transitions (docs/compatibility.md, "State matches", "Committed
// transitions"): programs whose paths meet, so that a `state-set` run absorbs an arrival.
//
// - `go(N)`: `ab` then `bd`, or `ac` then `cd`; both reach `<k> .K </k> <out> N </out>` at depth
//   2, where the `cd` arrival is merged into the `bd` one.
// - `mark(N)`: the same diamond, where the branch met first (`me`, `ed`) reads an
//   implementation-chosen value (`minInt(Float2Int(2.5), 2)`: the tie `Float2Int(2.5)` is 2 or
//   3, class float-rounding, and the minimum is 2 in either case) and the other (`mf`, `fd`)
//   reads nothing; both reach `<out> N </out>` at depth 2. (Moved: `ed` read
//   `size(keys_list(...))` of a two-key map, whose order is now the open point
//   collection-member-order, which marks nothing; then `lengthString(Base2String(255, 16))`,
//   whose letter case is now the decided reading base2string-letter-case, recorded and no mark.)
// - `pick(N)`: `bad` divides 10 by N and `good` writes 0; on `pick(0)` `bad`'s successor is
//   undefined beside `good`'s and is rolled back.
// - `undef(N)`: one step whose only rule divides 10 by N: an undefined step on `undef(0)`.
// - `loop(N)`: counts N down to 0, one state per value.
// - `lettered()`: 1 where the tie `Float2Int(2.5)` is 2, as k-rust rounds it (to even), and 5
//   where it is 3: a value that rests on the tie rule, which the definition leaves open. (The
//   name is from when it read `Base2String(10, 16)`, whose letter case is now the decided
//   reading base2string-letter-case.)

module MATCH-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= go(Int)    [symbol(go)]
               | mark(Int)  [symbol(mark)]
               | pick(Int)  [symbol(pick)]
               | undef(Int) [symbol(undef)]
               | loop(Int)  [symbol(loop)]
endmodule

module MATCH
  imports MATCH-SYNTAX
  imports INT
  imports STRING
  imports FLOAT
  imports BOOL
  imports K-EQUAL

  syntax KItem ::= b(Int) [symbol(b)] | c(Int) [symbol(c)]
                 | e(Int) [symbol(e)] | f(Int) [symbol(f)]
  syntax Int ::= lettered() [function, symbol(lettered)]

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [ab]: <k> go(N) => b(N) ... </k>
  rule [ac]: <k> go(N) => c(N) ... </k>
  rule [bd]: <k> b(N) => .K ... </k> <out> _ => N </out>
  rule [cd]: <k> c(N) => .K ... </k> <out> _ => N </out>

  rule [me]: <k> mark(N) => e(N) ... </k>
  rule [mf]: <k> mark(N) => f(N) ... </k>
  rule [ed]: <k> e(N) => .K ... </k>
             <out> _ => N +Int minInt(Float2Int(2.5), 2) -Int 2 </out>
  rule [fd]: <k> f(N) => .K ... </k> <out> _ => N </out>

  rule [bad]:  <k> pick(N) => .K ... </k> <out> _ => 10 /Int N </out>
  rule [good]: <k> pick(_) => .K ... </k> <out> _ => 0 </out>

  rule [undef]: <k> undef(N) => .K ... </k> <out> _ => 10 /Int N </out>

  rule [down]: <k> loop(N) => loop(N -Int 1) ... </k> requires N >Int 0
  rule [stop]: <k> loop(0) => .K ... </k>

  rule [lettered]: lettered() => #if Float2Int(2.5) ==Int 2 #then 1 #else 5 #fi
endmodule
