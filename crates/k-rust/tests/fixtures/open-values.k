requires "substitution.md"

// Rules whose results read values the definition leaves open (minFloat of the two zeros,
// substOne's names under a binder, a Float2Int tie, an inexact Int2Float or root, a floor
// rounding to a zero, the ECDSA failure value) beside rules that read determined values (a hex
// digest among them, AM-2, and String2Bytes, which the settled kk:t461-bytes-string-char-map
// states) and a rule that reads a decided open point (Base2String's letter case,
// base2string-letter-case).
// `kprove_proves_no_claim_that_depends_on_an_open_value` in cli.rs.
module OPEN
  imports DOMAINS
  imports BYTES
  imports FLOAT
  imports SUBSTITUTION
  syntax Exp ::= KVar | lam(KVar, Exp) [binder] | app(Exp, Exp)
  syntax Bytes ::= EcdsaRecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover)]
                 | Keccak256raw(Bytes) [function, hook(KRYPTO.keccak256raw)]
  syntax String ::= Keccak256(Bytes) [function, hook(KRYPTO.keccak256)]
  syntax Pgm ::= b2s(Int, Int) | s2b(String) | sub(Exp, Exp, KVar) | r(KItem) | tcmp(Float)
               | mn(Float, Float) | bnd(Float) | f2i(Float) | rec(Bytes, Int, Bytes, Bytes)
               | mx(Float, Float) | g(Float) | eqk(Float) | i2f(Int) | rtf(Float, Int) | fl(Float)
               | kec(Bytes) | kraw(Bytes)
  configuration <k> $PGM:Pgm </k>
  rule b2s(I, B) => r(Base2String(I, B))
  rule s2b(S) => r(String2Bytes(S))
  rule sub(T, V, X) => r(T[V / X])
  rule tcmp(F) => r(Float2Int(F) ==Int 2)
  rule mn(X:Float, Y:Float) => r(minFloat(X, Y))
  // At a tie between 2 and 3, true whichever way it rounds.
  rule bnd(F) => r(Float2Int(F) >=Int 2)
  rule f2i(F) => r(Float2Int(F))
  rule rec(H, V, R, S) => r(EcdsaRecover(H, V, R, S))
  rule mx(X:Float, Y:Float) => r(maxFloat(X, Y))
  rule i2f(I) => r(Int2Float(I, 24, 8))
  rule rtf(F, N) => r(rootFloat(F, N))
  rule fl(F) => r(floorFloat(F))
  rule kec(B) => r(Keccak256(B))
  rule kraw(B) => r(Keccak256raw(B))
  // Decided through a rule condition, and through apartness of `==K` against the other case.
  rule g(F) => r(1) requires Float2Int(F) ==Int 2
  rule g(F) => r(2) requires Float2Int(F) =/=Int 2
  rule eqk(F) => r(Float2Int(F) ==K 3)
endmodule
