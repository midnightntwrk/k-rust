// Re-pin adoption A-1 (ADOPTION.md section 2.1): values the definition leaves open that show on
// k-rust's run-level `implementationChosenValues` list. Every rule here reads
// `Float2Int(Int2Float(I, 53, 11) /Float 10.0)`, a tie at I = 255 (25.5, between 25 and 26; class
// `float-rounding`, a mark wherever an execution takes a value of a tie; k-rust rounds to the even
// 26) and determined at I = 9 (0.9, no tie); since kink27 R3-CENSUS-RUNLEVEL decision 1's census
// does not read k-rust's classes, so the list alone excludes the runs that read an open value.
// Moved for k-rust's collection-member-order (`58cf0652cf`): every rule here listed a map's two
// keys, class `order`, which an execution no longer marks (a strict run stopped at the open point
// `collection-member-order` instead; since k-rust T451RESID every run leaves such a listing
// unevaluated); the shapes are the same, at 255 where they listed two
// keys and at 9 where they listed one.
// Moved for k-rust's base2string-letter-case: the rules read `Base2String(I, 16)` (class
// `letter-case`), whose letter case is now that decided open point, a recorded reading and no
// mark; the shapes are the same, a tie where they read a letter digit.
// - a(I): the diamond a -> b -> d, a -> c -> d (k-rust docs/compatibility.md, "Marks in
//   executions"): only `cd` reads the tie, and a state set absorbs one arrival at d.
// - v(I): `vk` reads the tie and at 255 its result is undefined under k-rust's 26
//   (`10 /Int 0`); `vok` covers every instance, so the candidate vanishes and its mark is on the
//   list only.
// - e(hl(255)) and e(hl(9)): an initial state that applies a function whose equation reads a
//   tie, or a determined rounding (no mark).
module MARKS-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= a(Int) [symbol(a)]
                | b(Int) [symbol(b)]
                | c(Int) [symbol(c)]
                | v(Int) [symbol(v)]
                | e(Int) [symbol(e)]
                | val(Int) [symbol(val)]
                | "d" [symbol(d)]
                | "done" [symbol(done)]
  syntax Int ::= hl(Int) [function, symbol(hl)]
endmodule
module MARKS
  imports MARKS-SYNTAX
  imports INT
  imports FLOAT
  configuration <k> $PGM:Prog </k>
  rule [ab]: <k> a(I) => b(I) </k>
  rule [ac]: <k> a(I) => c(I) </k>
  rule [bd]: <k> b(_) => d </k>
  rule [cd]: <k> c(I) => d </k> requires Float2Int(Int2Float(I, 53, 11) /Float 10.0) >=Int 0
  rule [vk]: <k> v(I) => val(10 /Int (Float2Int(Int2Float(I, 53, 11) /Float 10.0) -Int 26)) </k>
  rule [vok]: <k> v(_) => done </k>
  rule [hl]: hl(I) => Float2Int(Int2Float(I, 53, 11) /Float 10.0)
  rule [e]: <k> e(I) => val(I) </k>
endmodule
