// Evidence only: the K LLVM backend's FLOAT.rat2float at the t537 points and a8's four cases.
// r(Label, Value, Value ==Float Expected, signFloat(Value)).
// The hook is applied through c's variables so kompile's constant folder (which has no
// FLOAT.rat2float) does not meet a ground application.
module R2F
  imports INT
  imports FLOAT
  imports STRING
  imports BOOL

  syntax Float ::= r2f(Int, Int, Int, Int) [function, hook(FLOAT.rat2float)]
  syntax KItem ::= r(String, Float, Bool, Bool)
  syntax KItem ::= "go"
  syntax KItem ::= c(String, Int, Int, Int, Int, Float) [function]
  rule c(L, N, D, P, E, X) => r(L, r2f(N, D, P, E), r2f(N, D, P, E) ==Float X, signFloat(r2f(N, D, P, E)))

  configuration <k> go </k>

  rule <k> go =>
    // t537
    c("t537 1/2 b64", 1, 2, 53, 11, 0.5)
 ~> c("t537 3 b32", 3, 1, 24, 8, 3.0f)
 ~> c("t537 7/4 b32", 7, 4, 24, 8, 1.75f)
 ~> c("t537 1/3 b32", 1, 3, 24, 8, 0.33333334f)
    // (1) ties to even
 ~> c("tie down b32 (2^24+1)/2^24", 2 ^Int 24 +Int 1, 2 ^Int 24, 24, 8, 1.0f)
 ~> c("tie up b32 (2^24+3)/2^24", 2 ^Int 24 +Int 3, 2 ^Int 24, 24, 8, 1.0000002384185791015625f)
 ~> c("tie down b64 (2^53+1)/2^53", 2 ^Int 53 +Int 1, 2 ^Int 53, 53, 11, 1.0)
 ~> c("tie up b64 (2^53+3)/2^53", 2 ^Int 53 +Int 3, 2 ^Int 53, 53, 11, 1.000000000000000444089209850062616169452667236328125)
    // (2) overflow
 ~> c("max+half-ulp b32", (2 ^Int 25 -Int 1) *Int 2 ^Int 103, 1, 24, 8, Infinityf)
 ~> c("max+half-ulp-1 b32", (2 ^Int 25 -Int 1) *Int 2 ^Int 103 -Int 1, 1, 24, 8, maxValueFloat(24, 8))
 ~> c("-(max+half-ulp) b32", 0 -Int (2 ^Int 25 -Int 1) *Int 2 ^Int 103, 1, 24, 8, -Infinityf)
 ~> c("max+half-ulp b64", (2 ^Int 54 -Int 1) *Int 2 ^Int 970, 1, 53, 11, Infinity)
 ~> c("max+half-ulp-1 b64", (2 ^Int 54 -Int 1) *Int 2 ^Int 970 -Int 1, 1, 53, 11, maxValueFloat(53, 11))
    // (3) underflow
 ~> c("half least subnormal b32", 1, 2 ^Int 150, 24, 8, 0.0f)
 ~> c("3/2 least subnormal b32", 3, 2 ^Int 150, 24, 8, minValueFloat(24, 8) *Float 2.0f)
 ~> c("half least subnormal b64", 1, 2 ^Int 1075, 53, 11, 0.0)
 ~> c("3/2 least subnormal b64", 3, 2 ^Int 1075, 53, 11, minValueFloat(53, 11) *Float 2.0)
    // (4) sign of zero
 ~> c("tiny negative b32", -1, 2 ^Int 150, 24, 8, -0.0f)
 ~> c("tiny negative b64", -1, 2 ^Int 1075, 53, 11, -0.0)
 ~> c("zero b32", 0, 1, 24, 8, 0.0f)
 ~> c("zero b64", 0, 1, 53, 11, 0.0)
  </k>
endmodule
