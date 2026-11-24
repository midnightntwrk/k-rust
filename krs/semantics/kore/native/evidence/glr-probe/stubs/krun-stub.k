// The krun probe's stub: WAVE0-PLAN section 1.3's three input variables over KORE-NATIVE-SYNTAX,
// with no rules, so a run's final configuration is its initial one.
requires "kore-syntax.k"
module KORE-NATIVE-KRUN-STUB
  imports KORE-NATIVE-SYNTAX
  syntax KItem ::= start(KoreDefinition, KorePattern, KoreId) [symbol(start)]
  configuration <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>
endmodule
