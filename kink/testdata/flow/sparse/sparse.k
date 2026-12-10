// Flow fixture (AGREEPRUNE2): sparse coverage. A program applies one operation to one number,
// and each operation is its own rule, so a mutation of one operation's rule is reached by that
// operation's programs alone: agreement pruning proves every other program agrees with no run.
// `bump` is a total function, so an edit of its equation withdraws `total` and the mutant prunes
// nothing; `halve` is a function with no claim, so an edit of its equation withdraws none.
module SPARSE-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | inc(Int)
               | dec(Int)
               | dbl(Int)
               | half(Int)
               | neg(Int)
               | sq(Int)
               | clamp(Int)
               | sign(Int)
endmodule

module SPARSE
  imports SPARSE-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k>

  syntax KResult ::= Int

  syntax Int ::= bump(Int) [function, total]
  rule [bump]: bump(I:Int) => I +Int 1

  syntax Int ::= halve(Int) [function]
  rule [halve]: halve(I:Int) => I /Int 2 requires I >=Int 0
  rule [halve-neg]: halve(I:Int) => 0 -Int ((0 -Int I) /Int 2) requires I <Int 0

  rule [inc]: inc(I:Int) => bump(I)
  rule [dec]: dec(I:Int) => I -Int 1
  rule [dbl]: dbl(I:Int) => I *Int 2
  rule [half]: half(I:Int) => halve(I)
  rule [neg]: neg(I:Int) => 0 -Int I
  rule [sq]: sq(I:Int) => I *Int I
  rule [clamp]: clamp(I:Int) => 0 requires I <Int 0
  rule [clamp-keep]: clamp(I:Int) => I requires I >=Int 0
  rule [sign-pos]: sign(I:Int) => 1 requires I >Int 0
  rule [sign-zero]: sign(I:Int) => 0 requires I ==Int 0
  rule [sign-neg]: sign(I:Int) => -1 requires I <Int 0
endmodule
