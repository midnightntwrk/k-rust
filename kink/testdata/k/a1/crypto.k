// rtb2 RTB2-1: one rule per crypto hook k-rust evaluates; the census reads none of them
// (kink-native `exclusion::K_RUST_CRYPTO_CONTRACT_HOOKS`). Each rule's argument selects a value
// k-rust's crypto contract determines or one it leaves open (class `outside-domain`), which the
// run lists on `implementationChosenValues`:
// - the digests (`sha`, `shaHex`, `hashSha`, `kec`, `kecRaw`, `sha3`, `hashSha3`, `sha512`,
//   `rip`, `ripRaw`, `hashKec`, `hashRip`) of the byte N, determined for every N;
// - `pub`: the public key of a secret of N bytes ending in 1, determined for N = 32 and outside
//   the documented inputs for N = 1;
// - `rec` and `srec` (`KRYPTO.ecdsaRecover`, `SECP256K1.ecdsaRecover`): the signer of a fixed
//   signature by the secret key 1 of the prehash 00 01 .. 1f (nonce 2), recovered with `v` = N:
//   determined for N = 27, outside the documented inputs for N = 29;
// - `add`, `mul` and `ate`: the BN128 sum, product and pairing with the G1 term `g1(1, N)`, a
//   point for N = 2 (the generator) and none for N = 3; `ateLen`: two empty pairing lists for
//   N = 0 (determined) and lists of lengths 0 and 1 otherwise (open); `addTotal`: `add` through a
//   symbol declared `total`, where the sum of a non-point has a value no text gives, so it is
//   left unevaluated with no pick taken and no mark;
// - `valid` and `valid2`: `isValidPoint` of G1 and G2, determined for every argument.
module CRYPTO-SYNTAX
  imports BASIC-K
  imports INT-SYNTAX
  syntax Prog ::= sha(Int) [symbol(sha)] | shaHex(Int) [symbol(shaHex)] | hashSha(Int) [symbol(hashSha)]
                | kec(Int) [symbol(kec)] | kecRaw(Int) [symbol(kecRaw)] | hashKec(Int) [symbol(hashKec)]
                | sha3(Int) [symbol(sha3)] | hashSha3(Int) [symbol(hashSha3)] | sha512(Int) [symbol(sha512)]
                | rip(Int) [symbol(rip)] | ripRaw(Int) [symbol(ripRaw)] | hashRip(Int) [symbol(hashRip)]
                | pub(Int) [symbol(pub)] | rec(Int) [symbol(rec)] | srec(Int) [symbol(srec)]
                | add(Int) [symbol(add)] | mul(Int) [symbol(mul)] | ate(Int) [symbol(ate)]
                | ateLen(Int) [symbol(ateLen)] | valid(Int) [symbol(valid)] | valid2(Int) [symbol(valid2)]
                | addTotal(Int) [symbol(addTotal)]
                | done(KItem) [symbol(done)]
endmodule
module CRYPTO
  imports CRYPTO-SYNTAX
  imports INT
  imports BOOL
  imports STRING
  imports BYTES
  imports LIST
  configuration <k> $PGM:Prog </k>
  syntax G1Point ::= g1(Int, Int) [symbol(g1)]
  syntax G2Point ::= g2(Int, Int, Int, Int) [symbol(g2)]
  syntax Bytes ::= Sha256raw(Bytes) [function, hook(KRYPTO.sha256raw), symbol(Sha256raw)]
                 | Keccak256raw(Bytes) [function, hook(KRYPTO.keccak256raw), symbol(Keccak256raw)]
                 | Sha512x256raw(Bytes) [function, hook(KRYPTO.sha512_256raw), symbol(Sha512x256raw)]
                 | RipEmd160raw(Bytes) [function, hook(KRYPTO.ripemd160raw), symbol(RipEmd160raw)]
                 | ECDSARecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover), symbol(ECDSARecover)]
                 | Secp256k1Recover(Bytes, Int, Bytes, Bytes) [function, hook(SECP256K1.ecdsaRecover), symbol(Secp256k1Recover)]
  syntax String ::= Sha256(Bytes) [function, hook(KRYPTO.sha256), symbol(Sha256)]
                  | HashSha256(Bytes) [function, hook(HASH.sha256), symbol(HashSha256)]
                  | Keccak256(Bytes) [function, hook(KRYPTO.keccak256), symbol(Keccak256)]
                  | HashKeccak256(Bytes) [function, hook(HASH.keccak256), symbol(HashKeccak256)]
                  | Sha3x256(Bytes) [function, hook(KRYPTO.sha3256), symbol(Sha3x256)]
                  | HashSha3x256(Bytes) [function, hook(HASH.sha3_256), symbol(HashSha3x256)]
                  | RipEmd160(Bytes) [function, hook(KRYPTO.ripemd160), symbol(RipEmd160)]
                  | HashRipEmd160(Bytes) [function, hook(HASH.ripemd160), symbol(HashRipEmd160)]
                  | ECDSAPubKey(Bytes) [function, hook(KRYPTO.ecdsaPubKey), symbol(ECDSAPubKey)]
  syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add), symbol(BN128Add)]
                   | BN128Mul(G1Point, Int) [function, hook(KRYPTO.bn128mul), symbol(BN128Mul)]
                   | BN128AddTotal(G1Point, G1Point) [function, total, hook(KRYPTO.bn128add), symbol(BN128AddTotal)]
  syntax Bool ::= BN128AtePairing(List, List) [function, hook(KRYPTO.bn128ate), symbol(BN128AtePairing)]
                | isValidG1(G1Point) [function, hook(KRYPTO.bn128valid), symbol(isValidG1)]
                | isValidG2(G2Point) [function, hook(KRYPTO.bn128g2valid), symbol(isValidG2)]
  syntax Bytes ::= byte(Int) [function, total, symbol(byte)]
  rule byte(N) => Int2Bytes(1, N, BE)
  rule sha(N) => done(Sha256raw(byte(N)))
  rule shaHex(N) => done(Sha256(byte(N)))
  rule hashSha(N) => done(HashSha256(byte(N)))
  rule kec(N) => done(Keccak256(byte(N)))
  rule kecRaw(N) => done(Keccak256raw(byte(N)))
  rule hashKec(N) => done(HashKeccak256(byte(N)))
  rule sha3(N) => done(Sha3x256(byte(N)))
  rule hashSha3(N) => done(HashSha3x256(byte(N)))
  rule sha512(N) => done(Sha512x256raw(byte(N)))
  rule rip(N) => done(RipEmd160(byte(N)))
  rule ripRaw(N) => done(RipEmd160raw(byte(N)))
  rule hashRip(N) => done(HashRipEmd160(byte(N)))
  rule pub(N) => done(ECDSAPubKey(Int2Bytes(N, 1, BE)))
  rule rec(V) => done(ECDSARecover(Int2Bytes(32, 1780731860627700044960722568376592200742329637303199754547598369979440671, BE), V, Int2Bytes(32, 89565891926547004231252920425935692360644145829622209833684329913297188986597, BE), Int2Bytes(32, 44783836329203815965648940574252034476422444079629756516719438755833584213634, BE)))
  rule srec(V) => done(Secp256k1Recover(Int2Bytes(32, 1780731860627700044960722568376592200742329637303199754547598369979440671, BE), V, Int2Bytes(32, 89565891926547004231252920425935692360644145829622209833684329913297188986597, BE), Int2Bytes(32, 44783836329203815965648940574252034476422444079629756516719438755833584213634, BE)))
  rule add(N) => done(BN128Add(g1(0, 0), g1(1, N)))
  rule addTotal(N) => done(BN128AddTotal(g1(0, 0), g1(1, N)))
  rule mul(N) => done(BN128Mul(g1(1, N), 2))
  rule ate(N) => done(BN128AtePairing(ListItem(g1(1, N)), ListItem(g2(0, 0, 0, 0))))
  rule ateLen(0) => done(BN128AtePairing(.List, .List))
  rule ateLen(N) => done(BN128AtePairing(.List, ListItem(g2(0, 0, 0, 0)))) requires N =/=Int 0
  rule valid(N) => done(isValidG1(g1(1, N)))
  rule valid2(N) => done(isValidG2(g2(0, 0, 0, N)))
endmodule
