// kk:t764-array-sort's pair as a case: makeArray(2, 0) and makeArray(2, 0) [ 0 <- 0 ], two arrays
// of one length and one value at every index whose lists differ, compared by ==K in the one
// equation of the function test, at the program test() with no rewrite rule. ARRAY's own sentences
// are kompile's: makeArray's and update's equations and the constructor arr of ARRAY-IN-K
// (domains.md:156-177), whose syntax no program may use, so the pair stands in test's equation.
module CASE-SYNTAX
  imports BOOL-SYNTAX
  syntax Bool ::= test() [function]
endmodule
module CASE
  imports CASE-SYNTAX
  imports INT
  imports BOOL
  imports K-EQUAL
  imports ARRAY
  configuration <k> $PGM:Bool </k>
  rule test() => makeArray(2, 0) ==K (makeArray(2, 0) [ 0 <- 0 ])
endmodule
