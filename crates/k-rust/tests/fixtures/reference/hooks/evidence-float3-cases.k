module EVIDENCE-FLOAT3-CASES-SYNTAX
  imports INT-SYNTAX
  imports STRING-SYNTAX
  syntax Pgm ::= sample(Int, Int) | spell(Int, Int) | fmt(Int, Int, String) | readBack(Int, Int)
endmodule

module EVIDENCE-FLOAT3-CASES
  imports EVIDENCE-FLOAT3-CASES-SYNTAX
  imports FLOAT
  imports STRING
  imports INT
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>

  // The second input P is 24 or 53. Keep the measured hooks at runtime.
  syntax Int ::= eb(Int) [function] | topInt(Int) [function]
  rule eb(24) => 8
  rule eb(53) => 11
  rule topInt(P) => ((2 ^Int P) -Int 1) <<Int ((2 ^Int (eb(P) -Int 1)) -Int P)
  syntax String ::= suffix(Int) [function]
  rule suffix(24) => "p24x8"
  rule suffix(53) => "p53x11"
  syntax Float ::= num(Int, Int) [function] | wide(Int, Int) [function]
  rule num(N,P) => Int2Float(N,P,eb(P))
  // Exact source literals. Binary64 needs a wider source for these ties.
  rule wide(104,24) => 16777217.0
  rule wide(105,24) => -16777217.0
  rule wide(106,24) => 33554433.0
  rule wide(104,53) => 9007199254740993.0p113x15
  rule wide(105,53) => -9007199254740993.0p113x15
  rule wide(106,53) => 18014398509481985.0p113x15

  // 1. Target spacing is 2 at 2^P and 4 at 2^(P+1).
  rule <k> sample(101,P) => num((2 ^Int P) +Int 1,P) </k>
  rule <k> sample(102,P) => num(0 -Int ((2 ^Int P) +Int 1),P) </k>
  rule <k> sample(103,P) => num((2 ^Int (P +Int 1)) +Int 1,P) </k>
  rule <k> sample(104,P) => roundFloat(wide(104,P),P,eb(P)) </k>
  rule <k> sample(105,P) => roundFloat(wide(105,P),P,eb(P)) </k>
  rule <k> sample(106,P) => roundFloat(wide(106,P),P,eb(P)) </k>
  rule <k> sample(107,P) => num(2 ^Int P,P) +Float num(1,P) </k>
  // (2^(P-1)+1)*3 is odd at spacing 2. The upper neighbour is even.
  rule <k> sample(108,P) => num((2 ^Int (P -Int 1)) +Int 1,P) *Float num(3,P) </k>

  // 2. Decimal literals closest to subnormal codes 1 and 2^(P-1)-1.
  syntax Float ::= tiny(Int) [function] | lastSub(Int) [function]
                 | normalMin(Int) [function]
  rule tiny(24) => 1.40129846e-45f
  rule tiny(53) => 4.9406564584124654e-324
  rule lastSub(24) => 1.17549421e-38f
  rule lastSub(53) => 2.2250738585072009e-308
  rule normalMin(24) => 1.17549435e-38f
  rule normalMin(53) => 2.2250738585072014e-308
  rule <k> sample(201,P) => tiny(P) </k>
  rule <k> sample(202,P) => lastSub(P) </k>
  rule <k> sample(203,P) => normalMin(P) /Float num(2 ^Int (P -Int 1),P) </k>
  rule <k> sample(204,P) => normalMin(P) -Float tiny(P) </k>
  rule <k> sample(205,P) => tiny(P) +Float tiny(P) </k>
  rule <k> sample(206,P) => (tiny(P) *Float num(3,P)) /Float num(2,P) </k>
  rule <k> sample(207,P) => minValueFloat(P,eb(P)) </k>

  // 3. Print the sign bit as an independent observation of the same result.
  syntax KItem ::= signedResult(Float, Bool) | observe(Float) [function]
  rule observe(F) => signedResult(F,signFloat(F))
  rule <k> sample(301,P) => observe(maxValueFloat(P,eb(P)) *Float num(2,P)) </k>
  rule <k> sample(302,P) => observe((--Float maxValueFloat(P,eb(P))) *Float num(2,P)) </k>
  rule <k> sample(303,P) => observe(tiny(P) /Float num(2,P)) </k>
  rule <k> sample(304,P) => observe((--Float tiny(P)) /Float num(2,P)) </k>
  rule <k> sample(305,P) => observe(tiny(P) /Float num(3,P)) </k>
  rule <k> sample(306,P) => observe((--Float tiny(P)) /Float num(3,P)) </k>

  // 4. Each operand has separate unary and formatted observations. 85 and
  // 95 tie at one decimal significant digit, 1.25 at one decimal place.
  syntax Float ::= operand(Int,Int) [function]
  rule operand(401,P) => num(1,P)
  rule operand(402,P) => num(100,P)
  rule operand(403,24) => 1.0e22f
  rule operand(403,53) => 1.0e22
  rule operand(404,P) => num(85,P)
  rule operand(405,P) => num(95,P)
  rule operand(406,24) => 1.25f
  rule operand(406,53) => 1.25
  rule operand(407,P) => tiny(P)
  rule operand(408,P) => maxValueFloat(P,eb(P))
  rule operand(409,24) => NaNf
  rule operand(409,53) => NaN
  rule operand(410,24) => Infinityf
  rule operand(410,53) => Infinity
  rule operand(411,24) => -Infinityf
  rule operand(411,53) => -Infinity
  rule operand(412,24) => -0.0f
  rule operand(412,53) => -0.0
  rule <k> spell(N,P) => Float2String(operand(N,P)) </k>
  rule <k> fmt(N,P,S) => Float2String(operand(N,P),S) </k>
  rule <k> readBack(N,P) => String2Float(Float2String(operand(N,P))) ==K operand(N,P) </k>

  // 5. M+1 is still nearer M. 2^(emax+1) lies past the overflow midpoint.
  syntax String ::= decimalInt(Int,Int) [function] | smallText(Int) [function]
                  | belowText(Int) [function]
  rule decimalInt(N,P) => Int2String(N) +String ".0" +String suffix(P)
  rule smallText(24) => "1.40129846e-45p24x8"
  rule smallText(53) => "4.9406564584124654e-324p53x11"
  rule belowText(24) => "1.0e-46p24x8"
  rule belowText(53) => "1.0e-325p53x11"
  rule <k> sample(501,P) => String2Float(decimalInt(topInt(P),P)) </k>
  rule <k> sample(502,P) => String2Float(decimalInt(topInt(P) +Int 1,P)) </k>
  rule <k> sample(503,P) => String2Float(decimalInt(2 ^Int (2 ^Int (eb(P) -Int 1)),P)) </k>
  rule <k> sample(504,P) => String2Float(smallText(P)) </k>
  rule <k> sample(505,P) => String2Float(belowText(P)) </k>
  rule <k> sample(506,P) => num(topInt(P),P) </k>
  rule <k> sample(507,P) => num(topInt(P) +Int 1,P) </k>
  rule <k> sample(508,P) => num(2 ^Int (2 ^Int (eb(P) -Int 1)),P) </k>
  rule <k> sample(509,P) => Float2Int(maxValueFloat(P,eb(P))) </k>
  rule <k> sample(510,P) => Float2Int(tiny(P)) </k>
  rule <k> sample(511,P) => Float2Int(operand(410,P)) </k>
  rule <k> sample(512,P) => Float2Int(operand(411,P)) </k>
  rule <k> sample(513,P) => Float2Int(operand(409,P)) </k>
  rule <k> sample(514,P) => Float2Int(num(2 ^Int 63,P)) </k>
  rule <k> sample(515,P) => Float2Int(num(2 ^Int 64,P)) </k>
  rule <k> sample(516,P) => num(2 ^Int 63,P) </k>
  rule <k> sample(517,P) => num(2 ^Int 64,P) </k>
  rule <k> sample(518,P) => String2Float(decimalInt(2 ^Int 63,P)) </k>
  rule <k> sample(519,P) => String2Float(decimalInt(2 ^Int 64,P)) </k>
  rule <k> sample(520,P) => num(0,P) </k>
  // Distinguish out-of-format results of String2Float from printer differences.
  syntax KItem ::= bounds(Bool,Bool)
  syntax Float ::= parsedLarge(Int) [function] | parsedSmall(Int) [function]
  rule parsedLarge(P) => String2Float(decimalInt(2 ^Int (2 ^Int (eb(P) -Int 1)),P))
  rule parsedSmall(P) => String2Float(belowText(P))
  rule <k> sample(521,P) => bounds(parsedLarge(P) >Float maxValueFloat(P,eb(P)),
                                   parsedLarge(P) ==Float operand(410,P)) </k>
  rule <k> sample(522,P) => Float2Int(parsedLarge(P)) </k>
  rule <k> sample(523,P) => bounds(num(0,P) <Float parsedSmall(P),parsedSmall(P) <Float tiny(P)) </k>
  // Same input text as 503 and 505, now through the frontend's Float literal reader.
  rule <k> sample(524,24) => 340282366920938463463374607431768211456.0p24x8 </k>
  rule <k> sample(524,53) => 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216.0p53x11 </k>
  syntax Float ::= belowLiteral(Int) [function]
  rule belowLiteral(24) => 1.0e-46p24x8
  rule belowLiteral(53) => 1.0e-325p53x11
  rule <k> sample(525,P) => belowLiteral(P) </k>
  // Float2Int after narrowing just above M and below the smallest subnormal.
  rule <k> sample(526,P) => Float2Int(num(topInt(P) +Int 1,P)) </k>
  rule <k> sample(527,P) => Float2Int(belowLiteral(P)) </k>
endmodule
