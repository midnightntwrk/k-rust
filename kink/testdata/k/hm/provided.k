// hook-modules HM-41b: hooks a hook module serves (kink-native `exclusion::provided_hook`). The
// tests compile this definition admitting the namespace `TOY` and load it twice: with k-rust's
// default hook table, and with that table and a toy provider serving `TOY.twice` (the value
// 2 * N, determined), `TOY.pick` (its argument, an outcome of class `outside-domain`, which an
// execution marks) and `KREFLECTION.getenv` (the string "toy", determined), a name k-rust's
// builtin files leave to the environment and kink's open lists hold.
// - `twice(N)` and `pick(N)` apply the two `TOY` hooks; `env(S)` applies `KREFLECTION.getenv`.
module PROVIDED-SYNTAX
  imports BASIC-K
  imports INT-SYNTAX
  imports STRING-SYNTAX
  syntax Prog ::= twice(Int) [symbol(twice)] | pick(Int) [symbol(pick)] | env(String) [symbol(env)]
                | done(KItem) [symbol(done)]
endmodule
module PROVIDED
  imports PROVIDED-SYNTAX
  imports INT
  imports STRING
  configuration <k> $PGM:Prog </k>
  syntax Int ::= toyTwice(Int) [function, hook(TOY.twice), symbol(toyTwice)]
               | toyPick(Int) [function, hook(TOY.pick), symbol(toyPick)]
  syntax String ::= toyEnv(String) [function, hook(KREFLECTION.getenv), symbol(toyEnv)]
  rule twice(N) => done(toyTwice(N))
  rule pick(N) => done(toyPick(N))
  rule env(S) => done(toyEnv(S))
endmodule
