// The behaviour the Float admission rests on in k-rust's constant folding (docs/compatibility.md
// "Constant folding", the `FLOAT` fold paragraph), probed through kink's own run path by
// kink-native `a_fold_writes_only_values_a_run_computes_unmarked`.
// - `spell()` applies `Float2String` to a ground literal: its string is k-rust's class
//   `float-spelling`, so the fold must leave it as written and the run mark it.
// - `read()` and `wide()` are ground applications the fold may write (`String2Float` of a string
//   of Float's syntax, `roundFloat` into a format other than binary32 and binary64); `readv(S)`
//   and `widev(F)` are the same applications the run evaluates. Each pair must end alike, unmarked.
// Kept out of the top-level fixtures, which the heavy catalogue sweep enumerates.
module FLOATFOLD-SYNTAX
  imports BASIC-K
  imports FLOAT-SYNTAX
  imports STRING-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= spell() [symbol(spell)]
                | read() [symbol(read)] | readv(String) [symbol(readv)]
                | wide() [symbol(wide)] | widev(Float) [symbol(widev)]
                | done(KItem) [symbol(done)]
endmodule
module FLOATFOLD
  imports FLOATFOLD-SYNTAX
  imports FLOAT
  imports STRING
  imports INT
  configuration <k> $PGM:Prog </k>
  rule spell() => done(Float2String(1.0))
  rule read() => done(String2Float("1.5"))
  rule readv(S) => done(String2Float(S))
  rule wide() => done(roundFloat(1.0, 113, 15))
  rule widev(F) => done(roundFloat(F, 113, 15))
endmodule
