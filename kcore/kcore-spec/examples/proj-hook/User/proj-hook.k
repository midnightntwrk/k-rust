// A definition whose functions are computed by a project hook module: the namespace TOY, served by
// User/toy_module.wasm (the `toy_module` example of crates/k-rust-hooks-guest, built and stripped by
// that crate's tests/module/check.sh at this tree, sha256 1cf868b423ce57d4b0227d8cf578ddcb470128f41cac83ac19c1ec8f100bc32e;
// a change to the guest crate, the ABI or their locked dependencies moves it; this header keeps its line
// count, since the KORE records source lines). Its manifest declares every entry Partial (Entry::new's default).
//
// - add is declared total, so KCore's statements are about the interpretations that give it a value
//   at every pair of Ints (ParamsTotal), and twice, a [total] function through it, is total under
//   them; the module's entry TOY.add is Partial, so ParamsTotal at add is owed by the module beyond
//   what it declares. add is declared assoc, a law KCore reads as owed at values (FnLaws).
// - mul and div are not declared total, and their entries are Partial: nothing is owed of them.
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
