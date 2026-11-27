module EVIDENCE-PROBES-SYNTAX
  imports DOMAINS-SYNTAX
  syntax Pgm ::= "pc"
endmodule

module EVIDENCE-PROBES-CASES
  imports EVIDENCE-PROBES-SYNTAX
  imports DOMAINS
  imports BYTES
  imports FLOAT
  configuration <k> $PGM:Pgm </k>

  syntax Int ::= i(Int) [function, total]
  syntax String ::= s(String) [function, total]
  syntax Bytes ::= by(Bytes) [function, total]
  syntax Float ::= f(Float) [function, total]
  rule i(X) => X
  rule s(X) => X
  rule by(X) => X
  rule f(X) => X

  syntax KItem ::= zeroResult(Float, Bool)
                 | observeZero(Float) [function, total]
  rule observeZero(X) => zeroResult(X, signFloat(X))

  syntax List ::= "commonCases" [function, total]
                | "reverseCases" [function, total]
                | "floatCases"  [function, total]
  rule commonCases =>
       ListItem(findString(s("abc"), s("c"), i(5))) // 01 past end
       ListItem(findString(s("abc"), s(""), i(3)))  // 02 empty needle at end
       ListItem(findString(s(""), s(""), i(0)))     // 03 both empty
       ListItem(Base2String(i(-5), i(2)))           // 04 negative binary
       ListItem(Base2String(i(255), i(16)))         // 05 hex letter case
       ListItem(String2Base(s("-10"), i(2)))        // 06 signed input
  rule reverseCases =>
       ListItem(rfindString(s("abab"), s("ab"), i(3))) // 07 direction
       ListItem(rfindString(s("abc"), s("b"), i(3)))   // 08 at end
       ListItem(rfindString(s("abc"), s(""), i(3)))    // 09 empty at end
       ListItem(rfindString(s("abc"), s("b"), i(5)))   // 10 past end
  rule floatCases =>
       ListItem(absFloat(f(Infinity)))                 // 11 abs(+inf)
       ListItem(absFloat(f(-Infinity)))                // 12 abs(-inf literal)
       ListItem(absFloat(--Float f(Infinity)))         // 13 exact t143 composition
       ListItem(absFloat(f(NaN)))                      // 14 abs(NaN)
       ListItem(isNaN(absFloat(f(NaN))))               // 15 t143 NaN predicate
       ListItem(--Float f(Infinity))                   // 16 neg(+inf)
       ListItem(--Float f(-Infinity))                  // 17 neg(-inf)
       ListItem(--Float f(NaN))                        // 18 neg(NaN)
       ListItem(isNaN(--Float f(NaN)))                 // 19 t143 NaN predicate
       ListItem(observeZero(f(1.0) -Float f(1.0)))     // 20 value and sign bit
       ListItem(observeZero(f(0.0) -Float f(0.0)))     // 21 +0 minus +0
       ListItem(observeZero(f(-0.0) -Float f(-0.0)))   // 22 -0 minus -0
       ListItem(f(1.0) /Float f(0.0))                  // 23  1 / +0
       ListItem(f(-1.0) /Float f(0.0))                 // 24 -1 / +0
       ListItem(f(0.0) /Float f(0.0))                  // 25 +0 / +0
       ListItem(f(NaN) /Float f(0.0))                  // 26 NaN / +0
       ListItem(f(1.0) /Float f(-0.0))                 // 27  1 / -0
       ListItem(f(-1.0) /Float f(-0.0))                // 28 -1 / -0
       ListItem(f(0.0) /Float f(-0.0))                 // 29 +0 / -0
       ListItem(f(NaN) /Float f(-0.0))                 // 30 NaN / -0
       ListItem(floorFloat(f(Infinity)))               // 31 floor(+inf)
       ListItem(floorFloat(f(-Infinity)))              // 32 floor(-inf)

  // These are partial on at least one backend. Keep each separately addressable.
  syntax List ::= sample(Int) [function]
  rule sample(33) => ListItem(findString(s("abc"), s("c"), i(-1)))
  rule sample(34) => ListItem(rfindString(s("abc"), s("b"), i(-1)))
  rule sample(35) => ListItem(replaceAtBytes(by(b"abcde"), i(-1), b"XY"))
  rule sample(36) => ListItem(memsetBytes(by(b"abcde"), i(-1), i(2), i(0)))
  rule sample(37) => ListItem(String2Base(s(""), i(10)))
endmodule

module EVIDENCE-PROBES-LLVM [concrete]
  imports EVIDENCE-PROBES-CASES
  syntax KItem ::= "partialCases"
  // Emit 01–32 before an exception in 33–37 can discard the final configuration.
  rule <k> pc => #trace(commonCases reverseCases floatCases) ~> partialCases ... </k>
  rule <k> partialCases => sample(33) sample(34) sample(35) sample(36) sample(37) ... </k>
endmodule

module EVIDENCE-PROBES-HASKELL [symbolic]
  imports EVIDENCE-PROBES-CASES
  syntax KItem ::= "checkRemaining" | noValue(Int)
  // If a partial term denotes bottom, its ListItem has no inhabitants.
  // The disjoint alternative records that observation and keeps the batch alive.
  syntax List ::= valueOrBottom(Int) [function]
  rule valueOrBottom(N) => sample(N) #Or (ListItem(noValue(N)) #And #Not(#Ceil(sample(N))))
  rule <k> pc => (commonCases sample(33) valueOrBottom(35) valueOrBottom(37)) ~> checkRemaining ... </k>
  // The execution log retains the first nine observations if a missing hook stops kore-exec.
  rule [remaining-cases]: <k> L:List ~> checkRemaining => L reverseCases floatCases sample(34) sample(36) ... </k>
endmodule

module EVIDENCE-PROBES
  imports EVIDENCE-PROBES-LLVM
  imports EVIDENCE-PROBES-HASKELL
endmodule
