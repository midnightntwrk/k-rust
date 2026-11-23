// A definition whose functions are computed by a project hook module: the namespace TOY, served by
// User/toy_module.wasm (the `toy_module` example of crates/k-rust-hooks-guest, built and stripped by
// that crate's tests/module/check.sh; identity sha256 c6b55475260b7590d6463bab810d7d74797de1380868fafea1ade14015397412).
// Its manifest declares TOY.add and TOY.mul defined on every argument and TOY.div partial.
//
// - add is declared total, so KCore's statements are about the interpretations that give it a value
//   at every pair of Ints (ParamsTotal), and twice, a [total] function through it, is total under
//   them; add is declared assoc, a law KCore reads as owed at values (FnLaws).
// - mul is not declared total, though its entry is defined on every argument: k-rust's proofs read
//   that declaration (definedness by entry), KCore's statements do not.
// - div is partial in both.
//
// KORE (the KORE names the namespace, never the module: KCore refuses an unknown symbol attribute):
//   krust kcompile User/proj-hook.k --main-module PROJ-HOOK --hook-module User/toy_module.wasm -o OUT
//   cp OUT/definition.kore ProjHook/definition.kore
module PROJ-HOOK-SYNTAX
  imports INT-SYNTAX
  syntax KItem ::= go(Int) [symbol(go)]
endmodule

module PROJ-HOOK
  imports PROJ-HOOK-SYNTAX
  imports INT
  imports BOOL
  syntax Int ::= add(Int, Int) [function, total, assoc, hook(TOY.add), symbol(add)]
  syntax Int ::= mul(Int, Int) [function, hook(TOY.mul), symbol(mul)]
  syntax Int ::= div(Int, Int) [function, hook(TOY.div), symbol(div)]
  syntax Int ::= twice(Int) [function, total, symbol(twice)]
  rule twice(X) => add(X, X)
  rule <k> go(I) => div(mul(twice(I), I), I) ... </k>
  configuration <k> $PGM:KItem </k>
endmodule
