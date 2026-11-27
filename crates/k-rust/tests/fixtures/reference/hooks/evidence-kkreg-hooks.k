requires "json.md"

module EVIDENCE-KKREG-HOOKS-SYNTAX
  imports INT-SYNTAX
  imports FLOAT-SYNTAX
  syntax Pgm ::= sample(Int) | literal(Float) [symbol(literal)]
endmodule

module EVIDENCE-KKREG-HOOKS
  imports EVIDENCE-KKREG-HOOKS-SYNTAX
  imports INT
  imports STRING
  imports FLOAT
  imports RANGEMAP
  imports JSON
  configuration <k> $PGM:Pgm </k>

  // Keep ground hook inputs out of the frontend's constant folding.
  syntax String ::= s(String) [function, total]
  syntax Int ::= i(Int) [function, total]
  syntax Float ::= f(Float) [function, total]
  rule s(X) => X
  rule i(X) => X
  rule f(X) => X

  // t90. Cases 13–16 pass the same four spellings directly as Float domain
  // values in the KORE program Lblliteral{}(\dv{SortFloat{}}("...")).
  rule <k> sample(9)  => String2Float(s("+.5")) </k>
  rule <k> sample(10) => String2Float(s("-.5")) </k>
  rule <k> sample(11) => String2Float(s("1e3")) </k>
  rule <k> sample(12) => String2Float(s("1.0p0x0")) </k>
  rule <k> literal(F) => F </k>

  // t142. At precision 3, 20 and 24 bracket 22 (tie) and 21 (non-tie).
  rule <k> sample(17) => Int2Float(i(5), 2, 3) </k>
  rule <k> sample(18) => Int2Float(i(22), 3, 5) </k>
  rule <k> sample(19) => Int2Float(i(21), 3, 5) </k>
  rule <k> sample(20) => roundFloat(f(18.0), 3, 5) </k>

  // t470. Case 22 includes the NUL and all three following bytes.
  rule <k> sample(21) => String2Float(s("1.0p24")) </k>
  rule <k> sample(22) => String2Float(s("1.0\x00abc")) </k>
  rule <k> sample(23) => String2Float(s("abc")) </k>
  rule <k> sample(24) => String2Float(s("")) </k>
  rule <k> sample(25) => String2Float(s(" 1.0")) </k>
  rule <k> sample(26) => String2Float(s("1,5")) </k>
  rule <k> sample(27) => String2Float(s("+NaN")) </k>
  rule <k> sample(28) => String2Float(s("inf")) </k>
  rule <k> sample(29) => String2Float(s("nan")) </k>

  // t475
  rule <k> sample(30) => String2JSON(s("null\x00x")) </k>
  rule <k> sample(31) => String2JSON(s("")) </k>
  rule <k> sample(32) => String2JSON(s("NaN")) </k>

  // t469 and t359
  rule <k> sample(33) => ([3, i(3)) r|-> 1) </k>
  rule <k> sample(34) => choice([0, i(2)) r|-> 1) </k>
  rule <k> sample(35) => choice(.RangeMap) </k>
  rule <k> sample(36) => size(([0, i(1)) r|-> 1) ([1, i(2)) r|-> 1)) </k>
  rule <k> sample(37) => ([0, i(2)) r|-> 1) [ [5, i(7)) <- undef ] </k>

  // t468. Each program starts a fresh interpreter.
  rule <k> sample(38) => newUUID </k>
  rule <k> sample(39) => srandInt(i(1)) </k>
  rule <k> sample(40) => randInt(i(5)) ==Int randInt(i(5)) </k>
endmodule
