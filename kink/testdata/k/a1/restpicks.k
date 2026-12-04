// krust's own picks at registry rows decided rest (k-rust c440d33d52). A default-mode run takes
// krust's pick there and records it by name; the row's choice does not admit a pick, so kink reads
// such a run as resting on an undecided reading.
// - pick(I): choice([0, 2) r|-> I), a RangeMap binding the two keys 0 and 1. Which key is the
//   row rangemap-choice-which-key (kk:t716), decided rest. Moved (k-rust T716REST, d1aba887bb):
//   krust's pick least-first gave the least key, 0; a default-mode run now takes the decided rest,
//   holds the choice unevaluated and records rest beside choice-key (kk:t469), a decided end: a
//   control too.
// - f2i(I): Float2Int of Infinity (I = 0), else of the finite Int2Float(I, 53, 11). Float2Int is
//   total, and the integer of a non-finite float is the row float-to-int-non-finite, decided
//   rest, where krust picks `unspecified`: the case the test exists for. f2i(3) is its control.
// - find(I): findString("abc", "c", I). From find(-1) the start is negative. That was the row
//   find-negative-index, decided rest, with krust's pick from-start; KCore's rel51 dropped the
//   row and kk:t184's text settles from-start, so the run gives 2 and records nothing: a settled
//   control beside pick(0).
// - chr(I): two rules compete. [chr] ends in lengthString(chrChar(I)); [zero] ends in done(0).
//   From chr(55296) the number is a surrogate's (kk:t712, the same case as kk:t802): under the
//   row string-surrogate-code-points' decided default scalar-values-only no character has that
//   number, so chrChar(55296) has no value and [chr] has no successor; a default-mode run records
//   that decided reading, so [zero]'s leaf, the one that stays, is a decided end, no pick: the
//   control beside pick(0). Moved: it was the row chrchar-surrogate-number (kk:t712), first
//   decided rest with krust's pick no-value, then decided no-value (KCore's rel51), and CHRROWS
//   drops the row.
module RESTPICKS-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= find(Int) [symbol(find)]
                | chr(Int) [symbol(chr)]
                | pick(Int) [symbol(pick)]
                | done(Int) [symbol(done)]
                | f2i(Int) [symbol(f2i)]
endmodule
module RESTPICKS
  imports RESTPICKS-SYNTAX
  imports INT
  imports FLOAT
  imports STRING
  imports RANGEMAP
  syntax Prog ::= got(KItem) [symbol(got)]
  configuration <k> $PGM:Prog </k>
  rule [find]: <k> find(I) => done(findString("abc", "c", I)) </k>
  rule [chr]: <k> chr(I) => done(lengthString(chrChar(I))) </k>
  rule [zero]: <k> chr(_) => done(0) </k>
  rule [pick]: <k> pick(I) => got(choice([0, 2) r|-> I)) </k>
  rule [inf]: <k> f2i(0) => done(Float2Int(Infinity)) </k>
  rule [fin]: <k> f2i(I) => done(Float2Int(Int2Float(I, 53, 11))) </k> requires I =/=Int 0
endmodule
