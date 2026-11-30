// krust's own picks at registry rows decided rest (k-rust c440d33d52). A default-mode run takes
// krust's pick there and records it by name; the row's choice does not admit a pick, so kink reads
// such a run as resting on an undecided reading.
// - find(I): findString("abc", "c", I). From find(-1) the start is negative: the row
//   find-negative-index, decided rest, where krust's pick from-start gives 2.
// - chr(I): two rules compete. [chr] ends in lengthString(chrChar(I)); [zero] ends in done(0).
//   From chr(55296) the number is a surrogate's (kk:t712, the same case as kk:t802): under the
//   row string-surrogate-code-points' default scalar-values-only no character has that number,
//   so chrChar(55296) has no value and [chr] has no successor. A default-mode run records that
//   decided reading, so [zero]'s leaf, the one that stays, is a decided end, no pick: the control
//   beside find(-1).
module RESTPICKS-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= find(Int) [symbol(find)]
                | chr(Int) [symbol(chr)]
                | done(Int) [symbol(done)]
endmodule
module RESTPICKS
  imports RESTPICKS-SYNTAX
  imports INT
  imports STRING
  configuration <k> $PGM:Prog </k>
  rule [find]: <k> find(I) => done(findString("abc", "c", I)) </k>
  rule [chr]: <k> chr(I) => done(lengthString(chrChar(I))) </k>
  rule [zero]: <k> chr(_) => done(0) </k>
endmodule
