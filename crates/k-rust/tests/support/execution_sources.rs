//! Definitions whose runs are checked both through `krust krun` (`cli.rs`: printed KORE, exit
//! status, diagnostics) and in-process (`execution_semantics.rs`: the backend's result on the
//! KORE krust compiles from them).
//!
//! Test binaries include this file with
//! `#[path = "support/execution_sources.rs"] mod execution_sources;`.

/// The BN128 section of `plugin/krypto.md` at blockchain-k-plugin `651a2db5`, the plugin the pinned
/// KEVM uses, verbatim in a module of the same name: its point productions carry no `symbol`
/// attribute, so their Kore labels are generated from the production.
pub const PINNED_PLUGIN_BN128: &str = r#"
module KRYPTO
    imports BOOL-SYNTAX
    imports INT-SYNTAX
    imports LIST

    syntax G1Point ::= "(" Int "," Int ")" [prefer]
    syntax G2Point ::= "(" Int "x" Int "," Int "x" Int ")"
    syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add)]
                     | BN128Mul(G1Point, Int)     [function, hook(KRYPTO.bn128mul)]

    syntax Bool ::= BN128AtePairing(List, List) [function, hook(KRYPTO.bn128ate)]

    syntax Bool ::= isValidPoint(G1Point) [function, hook(KRYPTO.bn128valid)]
                  | isValidPoint(G2Point) [function, symbol(isValidG2Point), hook(KRYPTO.bn128g2valid)]
endmodule

module MAIN
  imports INT
  imports BOOL
  imports LIST
  imports KRYPTO

  syntax G1Point ::= alt(Int, Int, Int)
  syntax Check ::= "valid" | "off-curve" | "other-constructor" | "g2-valid" | "add" | "mul"
                 | "pairing"
  syntax KItem ::= result(K)

  rule <k> valid => result(isValidPoint((1, 2))) </k>
  rule <k> off-curve => result(isValidPoint((1, 3))) </k>
  rule <k> other-constructor => result(isValidPoint(alt(1, 2, 0))) </k>
  rule <k> g2-valid => result(isValidPoint((
      10857046999023057135944570762232829481370756359578518086990519993285655852781
        x 11559732032986387107991004021392285783925812861821192530917403151452391805634,
      8495653923123431417604973247489272438418190587263600148770280649306958101930
        x 4082367875863433681332203403145435568316851327593401208105741076214120093531)))
  </k>
  rule <k> add => result(BN128Add((1, 2), (1, 2))) </k>
  rule <k> mul => result(BN128Mul((1, 2), 2)) </k>
  rule <k> pairing => result(BN128AtePairing(
    ListItem((1, 2))
      ListItem((1, 21888242871839275222246405745257275088696311157297823662689037894645226208581)),
    ListItem((
      10857046999023057135944570762232829481370756359578518086990519993285655852781
        x 11559732032986387107991004021392285783925812861821192530917403151452391805634,
      8495653923123431417604973247489272438418190587263600148770280649306958101930
        x 4082367875863433681332203403145435568316851327593401208105741076214120093531))
      ListItem((
        10857046999023057135944570762232829481370756359578518086990519993285655852781
          x 11559732032986387107991004021392285783925812861821192530917403151452391805634,
        8495653923123431417604973247489272438418190587263600148770280649306958101930
          x 4082367875863433681332203403145435568316851327593401208105741076214120093531))))
  </k>

  configuration <k> $PGM:Check </k>
endmodule
"#;

/// Applications of `total` hooks this backend has no evaluator for (`exponentFloat`,
/// `FLOAT.exponent`, which takes no step) and of a partial one (`logFloat`), discarded (`unused`,
/// `branch`, `partial`), decided over (`decide`) or kept in the final configuration (`used`). `i`
/// and `fl` hide the constants from the constant folder. Moved: the total one was `expFloat`,
/// which now gives the correctly rounded datum (a8's ruling 2026-12-02 on
/// float-exp-sin-cos-atan-rounding's `nearest-even`).
/// The partial application is at binary32, `logFloat(2.0f)`, which no entry rules
/// (kk:t824-float-log-tan-asin-acos-operands (9)), so its definedness stays unknown: at binary64
/// `logFloat(2.0)` has a value by row float-transcendental-rounding (moved, cause lane
/// FLOAT-STATED).
pub const NO_EVALUATOR: &str = r#"
module NOEVAL
  imports INT
  imports BOOL
  imports FLOAT
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>
  syntax Pgm ::= "unused" | "branch" | "used" | "decide" | "partial"
  syntax KItem ::= r(K) | f(Int) | "pos" | "nonpos"
  syntax Int ::= i(Int) [function, total]
  rule i(X) => X
  syntax Float ::= fl(Float) [function, total]
  rule fl(X) => X
  rule <k> unused => r(false andBool (exponentFloat(fl(1.0)) ==Int 2)) </k>
  rule <k> branch => r(#if i(1) ==Int i(1) #then 7 #else exponentFloat(fl(1.0)) #fi) </k>
  rule <k> used => r(exponentFloat(fl(1.0))) </k>
  rule <k> decide => f(exponentFloat(fl(1.0))) </k>
  rule <k> partial => r(false andBool (Float2Int(logFloat(fl(2.0f))) ==Int 0)) </k>
  rule <k> f(X) => r(pos) </k> requires X >Int 0
  rule <k> f(X) => r(nonpos) </k> requires X <=Int 0
endmodule
"#;

/// `<<Int` (no interpreted solver encoding) and `^Int` (an interpreted one) results above the
/// backend's result size bound, from `go` and `power`; `i` hides the shift amount and the exponent
/// from the constant folder.
pub const SEARCH_BOUND: &str = r#"
module SEARCH-BOUND
  imports INT
  imports BOOL
  configuration <k> $PGM:Pgm </k>
  syntax Pgm ::= "go" | "power"
  syntax KItem ::= f(Int) | "done"
  syntax Int ::= i(Int) [function, total]
  rule i(X) => X
  rule <k> go => f(1 <<Int i(16777217)) </k>
  rule <k> power => f(2 ^Int i(16777217)) </k>
  rule <k> f(_) => done </k>
endmodule
"#;

/// `^Int` and `<<Int` results above the backend's result size bound, discarded (`unused`,
/// `unusedshl`, `branch`), under a condition another conjunct (`guard`) or the solver (`decided`)
/// decides, carried through a step and dropped (`dropped`), kept (`used`) or branched on (`shl`),
/// and one within the bound (`computed`). `i` hides the constants from the constant folder.
pub const SIZE_BOUND: &str = r#"
module BOUND
  imports INT
  imports BOOL
  imports K-EQUAL
  configuration <k> $PGM:Pgm </k>
  syntax Pgm ::= "unused" | "unusedshl" | "branch" | "guard" | "decided" | "dropped" | "used" | "shl"
               | "computed"
  syntax KItem ::= r(K) | f(Int) | g(Int) | "pos" | "nonpos"
  syntax Int ::= i(Int) [function, total]
  rule i(X) => X
  rule <k> unused => r(false andBool (2 ^Int i(16777216) >Int i(0))) </k>
  rule <k> unusedshl => r(false andBool (1 <<Int i(16777216) >Int i(0))) </k>
  rule <k> branch => r(#if i(1) ==Int i(1) #then 7 #else 2 ^Int i(16777216) #fi) </k>
  rule <k> guard => r(1) </k> requires i(0) >Int i(1) andBool (1 <<Int i(16777216)) >Int i(0)
  rule <k> guard => r(4) </k> [owise]
  rule <k> decided => r(1) </k> requires 2 ^Int i(16777217) >Int i(0)
  rule <k> decided => r(4) </k> [owise]
  rule <k> dropped => g(1 <<Int i(16777217)) </k>
  rule <k> g(_) => r(9) </k>
  rule <k> used => r(2 ^Int 16777216) </k>
  rule <k> shl => f(1 <<Int i(16777217)) </k>
  rule <k> computed => r(2 ^Int i(1048576) >Int 0) </k>
  rule <k> f(X) => r(pos) </k> requires X >Int 0
  rule <k> f(X) => r(nonpos) </k> requires X <=Int 0
endmodule
"#;

/// A reached state holding a partial application no equation decides (`p(3)`: `g(f(3))`), one
/// the definition decides (`p(0)`), a total application (`t`), and maps whose keys k-rust shows
/// apart (`m`) or does not (`n(X, Y)`).
pub const SEARCH_EXISTS: &str = r#"
module EXISTS-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= p(Int) [symbol(p)] | t(Int) [symbol(t)] | m(Int) [symbol(m)] | n(Int, Int) [symbol(n)]
endmodule

module EXISTS
  imports EXISTS-SYNTAX
  imports INT
  imports STRING
  imports MAP
  configuration <k> $PGM:Pgm </k> <m> .Map </m>
  syntax KItem ::= g(Int) [symbol(g)] | "stored" [symbol(stored)]
  syntax Int ::= f(Int) [function, symbol(f)]
               | h(Int) [function, total, symbol(h)]
  rule f(0) => 7
  rule h(0) => 7
  rule <k> p(I) => g(f(I)) ... </k>
  rule <k> t(I) => g(h(I)) ... </k>
  rule <k> m(I) => stored ... </k> <m> _ => (I |-> 1 "a" |-> 2) </m>
  rule <k> n(I, J) => stored ... </k> <m> _ => (I |-> 1 J |-> 2) </m>
endmodule
"#;
