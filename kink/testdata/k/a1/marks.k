// Re-pin adoption A-1 (ADOPTION.md section 2.1): values the definition leaves open that show on
// k-rust's run-level `implementationChosenValues` list. Every rule here reads `Base2String(I, 16)`,
// whose letter case domains.md leaves to the backend (class `letter-case`, a mark wherever an
// execution takes a value with a letter digit); since kink27 R3-CENSUS-RUNLEVEL decision 1's census
// does not read k-rust's classes, so the list alone excludes the runs that read an open value.
// Moved for k-rust's collection-member-order (`58cf0652cf`): every rule here listed a map's two
// keys, class `order`, which an execution no longer marks (a strict run stops at the open point
// `collection-member-order` instead); the shapes are the same, at 255 ("ff") where they listed two
// keys and at 9 ("9", no letter digit) where they listed one.
// - a(I): the diamond a -> b -> d, a -> c -> d (k-rust docs/compatibility.md, "Marks in
//   executions"): only `cd` reads the letter case, and a state set absorbs one arrival at d.
// - v(I): `vk` reads the letter case and at 255 its result is undefined (`10 /Int 0`); `vok`
//   covers every instance, so the candidate vanishes and its mark is on the list only.
// - e(hl(255)) and e(hl(9)): an initial state that applies a function whose equation reads a
//   letter digit's case, or a digit's only (determined: no mark).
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
  imports STRING
  configuration <k> $PGM:Prog </k>
  rule [ab]: <k> a(I) => b(I) </k>
  rule [ac]: <k> a(I) => c(I) </k>
  rule [bd]: <k> b(_) => d </k>
  rule [cd]: <k> c(I) => d </k> requires lengthString(Base2String(I, 16)) >=Int 0
  rule [vk]: <k> v(I) => val(10 /Int (lengthString(Base2String(I, 16)) -Int 2)) </k>
  rule [vok]: <k> v(_) => done </k>
  rule [hl]: hl(I) => lengthString(Base2String(I, 16))
  rule [e]: <k> e(I) => val(I) </k>
endmodule
