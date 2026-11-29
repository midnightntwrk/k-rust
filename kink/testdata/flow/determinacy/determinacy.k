// Flow fixture ([run] determinacy, kink trust.md "What a determinacy kill trusts"): a program
// shows an integer in decimal, which reads no value the definition leaves open. `Float2Int`'s
// value at a tie is one: "rounds to the nearest integer" names two integers at a half and no tie
// rule, which k-rust notes on a run that takes it (class `float-rounding`). `FLOAT` is imported
// for the mutant `tie`, which adds `Float2Int(I / 510)` to the integer: 255 / 510 is exactly
// 0.5, a tie, and 9 / 510 rounds to 0 with no tie.
module DETERMINACY-SYNTAX
  imports INT-SYNTAX
  imports STRING-SYNTAX
  syntax Prog ::= start(Int) [symbol(start)]
                | str(String) [symbol(str)]
endmodule

module DETERMINACY
  imports DETERMINACY-SYNTAX
  imports INT
  imports FLOAT
  imports STRING
  configuration <k> $PGM:Prog </k>
  rule [show]: <k> start(I) => str(Base2String(I, 10)) </k>
endmodule
