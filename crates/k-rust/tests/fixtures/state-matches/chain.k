// Chains of patterns (docs/compatibility.md, "Chains"): programs whose paths branch and meet.
//
// - `go(N)`: `gb` to `b(N)` or `gc` to `c(N)`; each sets `<out>` to N and goes on to `t(2)`, which
//   counts down to `t(0)` and ends. The `c` branch, met second, reaches `t(2)` at depth 2 equal
//   to the `b` branch's state there, so a run without a chain merges it.
// - `mark(N)`: `me` to `e(N)` or `mf` to `f(N)`, both then ending with `<out> N </out>` at depth
//   2; the step from `e(N)`, met first, reads an implementation-chosen value
//   (`minInt(Float2Int(2.5), 2)`: the tie `Float2Int(2.5)` is 2 or 3, class float-rounding,
//   and the minimum is 2 in either case), the step from `f(N)` reads nothing. (Moved: it read
//   `size(keys_list(...))` of a two-key map, whose order is now the open point
//   collection-member-order, which marks nothing; then `lengthString(Base2String(255, 16))`,
//   whose letter case is now the decided reading base2string-letter-case, recorded and no mark.)
// - `loop(N)`: counts N down to 0, one state per value, then ends.

module CHAIN-SYNTAX
  imports INT-SYNTAX

  syntax Pgm ::= go(Int)   [symbol(go)]
               | mark(Int) [symbol(mark)]
               | loop(Int) [symbol(loop)]
endmodule

module CHAIN
  imports CHAIN-SYNTAX
  imports INT
  imports FLOAT
  imports BOOL

  syntax KItem ::= b(Int) [symbol(b)] | c(Int) [symbol(c)] | t(Int) [symbol(t)]
                 | e(Int) [symbol(e)] | f(Int) [symbol(f)]

  configuration <k> $PGM:Pgm </k>
                <out> 0 </out>

  rule [gb]: <k> go(N) => b(N) ... </k>
  rule [gc]: <k> go(N) => c(N) ... </k>
  rule [bt]: <k> b(N) => t(2) ... </k> <out> _ => N </out>
  rule [ct]: <k> c(N) => t(2) ... </k> <out> _ => N </out>
  rule [tick]: <k> t(K) => t(K -Int 1) ... </k> requires K >Int 0
  rule [tend]: <k> t(0) => .K ... </k>

  rule [me]: <k> mark(N) => e(N) ... </k>
  rule [mf]: <k> mark(N) => f(N) ... </k>
  rule [ed]: <k> e(N) => .K ... </k>
             <out> _ => N +Int minInt(Float2Int(2.5), 2) -Int 2 </out>
  rule [fd]: <k> f(N) => .K ... </k> <out> _ => N </out>

  rule [down]: <k> loop(N) => loop(N -Int 1) ... </k> requires N >Int 0
  rule [stop]: <k> loop(0) => .K ... </k>
endmodule
