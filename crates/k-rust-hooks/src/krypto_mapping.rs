//! How the interface expresses k-rust's KRYPTO evaluator at `fa837730b`, exactly.
//!
//! This module holds no code. It maps each of the 20 hook names k-rust's crypto contract covers
//! (kink-native's `K_RUST_CRYPTO_CONTRACT_HOOKS`) to an [`Entry`](crate::Entry), and each path of
//! `crates/k-rust-backend/src/builtin/krypto.rs` (cited `krypto.rs:N`) and of the backend code
//! that classifies its outcomes (`builtin.rs:N`) to a reading, an outcome and a host step of
//! the protocol in the crate docs. It is the evidence that moving KRYPTO onto the hook table
//! (`k-rust-hooks-krypto`, ticket HM-10) can preserve behaviour on every route; a row that the
//! provider or the host implements otherwise is a defect of the move.
//!
//! # Entries
//!
//! Fifteen entries serve the twenty names. In the requirement column, `G1` is
//! `ConstructorRequirement::new("G1Point", [Int, Int])` and `G2` is
//! `ConstructorRequirement::new("G2Point", [Int, Int, Int, Int])`, the declared notations
//! `G1Point ::= "(" Int "," Int ")"` and `G2Point ::= "(" Int "x" Int "," Int "x" Int ")"`
//! (`krypto.rs:78-95`); `C0`, `C1` are `Kind::Constructor(RequirementIndex(0 | 1))` of the
//! entry's own list. `undescribed(a)` is `Outcome::Undefined(Undefinedness::Undescribed {
//! alternatives: vec![a] })`; `OD` is `ChosenClass::OutsideDomain`.
//!
//! | name | aliases | requirements | parameters | result | definedness | mismatch | classes |
//! |---|---|---|---|---|---|---|---|
//! | `KRYPTO.keccak256` | `HASH.keccak256` | | `Bytes` | `String` | `OnEveryArgument` | | |
//! | `KRYPTO.sha256` | `HASH.sha256` | | `Bytes` | `String` | `OnEveryArgument` | | |
//! | `KRYPTO.sha3256` | `HASH.sha3_256` | | `Bytes` | `String` | `OnEveryArgument` | | |
//! | `KRYPTO.ripemd160` | `HASH.ripemd160` | | `Bytes` | `String` | `OnEveryArgument` | | |
//! | `KRYPTO.keccak256raw` | | | `Bytes` | `Bytes` | `OnEveryArgument` | | |
//! | `KRYPTO.sha256raw` | | | `Bytes` | `Bytes` | `OnEveryArgument` | | |
//! | `KRYPTO.sha512_256raw` | | | `Bytes` | `Bytes` | `OnEveryArgument` | | |
//! | `KRYPTO.ripemd160raw` | | | `Bytes` | `Bytes` | `OnEveryArgument` | | |
//! | `KRYPTO.ecdsaPubKey` | | | `Bytes` | `String` | `Partial` | | `OD` |
//! | `KRYPTO.ecdsaRecover` | `SECP256K1.ecdsaRecover` | | `Bytes, Int, Bytes, Bytes` | `Bytes` | `Partial` | | `OD` |
//! | `KRYPTO.bn128valid` | | `G1` | `C0` | `Bool` | `OnEveryArgument` | `Value(Bool(false))` | |
//! | `KRYPTO.bn128g2valid` | | `G2` | `C0` | `Bool` | `OnEveryArgument` | `Value(Bool(false))` | |
//! | `KRYPTO.bn128add` | | `G1` | `C0, C0` | `C0` | `Partial` | `undescribed(Argument(0))` | `OD` |
//! | `KRYPTO.bn128mul` | | `G1` | `C0, Int` | `C0` | `Partial` | `undescribed(Argument(0))` | `OD` |
//! | `KRYPTO.bn128ate` | | `G1, G2` | `List(C0), List(C1)` | `Bool` | `Partial` | | `OD` |
//!
//! The provider serves the namespaces `KRYPTO`, `HASH` and `SECP256K1`.
//!
//! - The names and aliases are the dispatch's arms (`krypto.rs:57-71`): an alias is the same
//!   function as its `KRYPTO` spelling there.
//! - Definedness is `defined_on_every_argument` (`builtin.rs:925-950`). It lists the hex
//!   digests at a `[Bytes]` argument and a `String` result and the raw digests at `[Bytes]` and
//!   `Bytes`: the host's check of `Sort` parameters and the result. It lists the two validity
//!   hooks at one argument of any sort and a `Bool` result: the host does not check a
//!   `Constructor` parameter. Every other name is absent there, hence `Partial`.
//! - `bn128ate` declares no mismatch outcome: a list parameter reads `Opaque`, never
//!   `Mismatch`, at the top level (`read_list`, `krypto.rs:426-440`), so the host could never
//!   apply one. A non-point element is the provider's: `undescribed(Value(Bool(false)))`.
//! - The undescribed alternatives are `undescribed_value`'s arms (`builtin.rs:1294-1295`):
//!   the first argument as written for a sum or a product (`Argument(0)`, which may be a term
//!   the provider never saw: a non-point), `false` for a pairing.
//!
//! # Paths
//!
//! Host rows are HM-10a2's (the backend's host side); provider rows are the provider's
//! (`k-rust-hooks-krypto`: HM-10b1 for the digests and ECDSA, HM-10c1 for BN128).
//!
//! ## Dispatch and arguments (host)
//!
//! | krypto.rs | today | interface |
//! |---|---|---|
//! | `:72-74`, a `KRYPTO`, `HASH` or `SECP256K1` name not among the 20 (`KRYPTO.sha3`) | `Unsupported(NotImplemented)` | protocol step 1: no entry, namespace served, the host's unimplemented hook (until HM-16) |
//! | `expect_arity` at `:312, :321, :330, :357, :447, :528, :541, :577` | `Err(WrongArity { hook, .. })`, `hook` as called (`ecdsaPubKey` has no alias, so its literal is the called name) | step 2, from the entry's arity, before any reading |
//! | `:44-47`, no definition (`evaluate_hook`) | `PointConstructors::UNIDENTIFIED` | every requirement unidentified, so every constructor application with the requirement's shape reads `Opaque` |
//! | `PointConstructors::of`, `:136-149` | `Identified`, `Undeclared`, `Unidentified` by signature | requirement resolution ([`ConstructorRequirement`](crate::ConstructorRequirement)) |
//! | `point_coordinates`, `:184-239` | `Opaque` (variable, `\and`, non-constructor head, non-literal coordinate, unidentified constructor of the shape); `NotAPoint` (domain value, collection, another constructor, any constructor when undeclared) | [`Reading`](crate::Reading)'s rules, `Opaque` and `Mismatch` respectively |
//! | `read_int`, `bytes::read_bytes` | a domain value of the sort as written, else `None` | `Sort` parameters: `Value` or `Opaque`; a `String` literal at a digest is `Opaque`, so `NotApplicable` (test `a_hash_hook_on_a_string_argument_is_not_evaluated`) |
//! | `without_injections`, `:174-179`, on a point and on a list | injections looked through | the host looks through them at `Constructor` and `List` parameters and at list elements, not at `Sort` parameters (`read_int` does not) |
//! | `g1_term`, `:393-417` | the result point built with the argument's head and sort arguments | `Value::Constructed { requirement: 0, .. }` built with the identified constructor: a `Value` reading exists only at an identified requirement, whose constructor has no sort parameters, so the head is the same symbol with no sort arguments |
//!
//! ## Digests (provider, `digest`)
//!
//! | krypto.rs | today | interface |
//! |---|---|---|
//! | `hash_hex`, `:492-500`; `hex_output`, `:504-512` | `Value(String)`, two lowercase hex digits per byte | `Outcome::Value(Value::String(..))` |
//! | `hash_raw`, `:514-522` | `Value(Bytes)` | `Outcome::Value(Value::Bytes(..))` |
//! | `:496-498`, `:518-520` (via `digest`, `:529-531`) | the argument is not a `Bytes` literal: `NotApplicable` | reading `Opaque`: `Outcome::NotApplicable` |
//! | `digest`, `:533-536` | a stop poll before each 64 KiB chunk, none for an empty input | [`StopPoll::check`](crate::StopPoll::check) at the same points; `Err(Stopped)` |
//!
//! ## ECDSA (provider, `ecdsa`; host sampling)
//!
//! | krypto.rs | today | interface |
//! |---|---|---|
//! | `ecdsa_public_key`, `:542-544` | the secret is not a `Bytes` literal: `NotApplicable` | `Opaque`: `NotApplicable` |
//! | `:545-552`, a secret not of 32 bytes or not a scalar in `[1, n)` (and the unreachable encoding failure) | `Value("")`, or `"00"` under a seed (`failure_value`) | `Chosen { value: String(""), class: OutsideDomain, alternatives: [Value(String("00"))] }` |
//! | `:553-555`, a valid secret | `Value` of the 128-digit hex key | `Outcome::Value(Value::String(..))` |
//! | `ecdsa_recover`, `:578-589` | any of the four arguments not a literal of its sort: `NotApplicable` (no poll, so the order is unobservable) | any reading `Opaque`: `NotApplicable` |
//! | `failed_recovery` at `:591` (`v` not 27 or 28), `:594-599` (recovery id), `:600` (hash not 32 bytes), `:603` (`r`), `:606` (`s`), `:612` (signature), `:615` (no key recovered), `:619` (encoding) | `Value(b"")`, or `[0]` under a seed | `Chosen { value: Bytes([]), class: OutsideDomain, alternatives: [Value(Bytes([0]))] }` |
//! | `:618-622`, a recovered key | `Value` of the 64 key bytes | `Outcome::Value(Value::Bytes(..))` |
//! | `failure_value`, `:562-575` | under a seed: `taken(OutsideDomain)`, then `bit(seed)` picks `other`; on every route (no mode, proof, execution), inside the evaluator | host, step 6, `Chosen`: at the point the evaluator returns, on every route, the seed's first bit picks the one alternative |
//! | `is_failure_value`, `:644-651`, read by `chosen_value` (`builtin.rs:698-701`) | the class decided from the value's length (both picks have a length no key has) | the `Chosen` outcome's `class` (HM-10d); until then the shim reads the value and agrees on every value the provider gives |
//!
//! ## BN128 (provider, `bn128`; host mismatch)
//!
//! A `Value` reading at `G1` or `G2` holds literal coordinates; the provider decides whether
//! they are a point (`g1_value`, `g2_value`, `:273-295`: a negative coordinate, one of more than
//! 32 bytes, one not below the field modulus, a pair off the curve, a G2 point outside the
//! subgroup is not a point, and `(0, 0)` or four zeros is the point at infinity). Such a value
//! is `NotAPoint` today (`read_g1`, `read_g2`, `:241-261`), exactly as a `Mismatch` reading is,
//! so the provider gives for it, itself, the outcome a mismatch gives (the declared one for
//! validity, sum and product; `undescribed(Value(Bool(false)))` for a pairing's element).
//!
//! | krypto.rs | today | interface |
//! |---|---|---|
//! | `validity`, `:299-305`, a point | `true` | provider: `Value(Bool(true))` |
//! | `validity`, a `NotAPoint` from the host's side (another constructor, a domain value, ...) | `false` | host: `Mismatch`, the declared `Value(Bool(false))` |
//! | `validity`, a `NotAPoint` from literal coordinates (off the curve, out of the field, outside G2's subgroup) | `false` | provider: `Value(Bool(false))` |
//! | `validity`, `Opaque` | `NotApplicable` | provider: `NotApplicable` |
//! | `bn128_add`, `:341-343`, either argument `NotAPoint` from the host's side, the other anything | `Bottom(Undescribed)` | host: `Mismatch`, the declared `undescribed(Argument(0))`, before an `Opaque` argument is looked at |
//! | `bn128_add`, `:341-343`, either argument `NotAPoint` from its coordinates, the other `Opaque` or anything | `Bottom(Undescribed)` | provider: `undescribed(Argument(0))` on `[Value, Opaque]` too (the host never short-circuits on `Opaque`) |
//! | `bn128_add`, `:344`, an `Opaque` argument and no non-point | `NotApplicable` | provider: `NotApplicable` |
//! | `bn128_add`, `:345-347`, two points | the sum, written with the point constructor | provider: `Value(Constructed { requirement: 0, fields: [Int(x), Int(y)] })` |
//! | `bn128_mul`, `:361`, the point argument `NotAPoint` (either side), the scalar anything | `Bottom(Undescribed)` | host `Mismatch` or provider, as for the sum, `undescribed(Argument(0))` |
//! | `bn128_mul`, `:362`, the point `Opaque`, or the scalar not an `Int` literal | `NotApplicable` | the scalar reads `Opaque` (a `Sort(Int)` parameter); provider: `NotApplicable` |
//! | `bn128_mul`, `:363-365` | `(n mod r)·P` | provider: `Value(Constructed { .. })` |
//! | `bn128_ate`, `:426-440`, an argument that is not a `List` node | opaque | host: `Opaque` (never `Mismatch`) |
//! | `bn128_ate`, `:451-457`, two complete lists of different lengths | `Bottom(Undescribed)`, before any poll | provider: `undescribed(Value(Bool(false)))`, before its first poll |
//! | `bn128_ate`, `:461`, `:465-481` | one poll, then for each known G1 element and then each known G2 element a poll and a reading; the first `NotAPoint` (either side) is `Bottom(Undescribed)` at once; an `Opaque` element is remembered | provider: the same polls in the same order over the [`ListReading`](crate::ListReading) elements; a `Mismatch` element or a non-point `Value` gives `undescribed(Value(Bool(false)))` |
//! | `bn128_ate`, `:462-463`, `:482-484`, an incomplete list, a non-list argument or an `Opaque` element | `NotApplicable` | provider: `NotApplicable` |
//! | `bn128_ate`, `:486-489` | `true` exactly when the pairing product is one | provider: `Value(Bool(..))` |
//!
//! The five `BuiltinResult::Bottom(` sites of `krypto.rs` (`:342`, `:361`, `:456`, `:469`,
//! `:478`) are thus all `Undefinedness::Undescribed`, of class `outside-domain` by
//! [`Outcome::chosen_class`](crate::Outcome::chosen_class), as `chosen_value`'s arms for the
//! three names say (`builtin.rs:667-671`).
//!
//! ## Undescribed `\bottom` in the composition (host)
//!
//! | builtin.rs | today | interface |
//! |---|---|---|
//! | `:1193-1203`, a symbol declared `total` | `Bottom(Undescribed)` becomes `Unspecified { defined: true }` | unchanged: the host maps `Undescribed` to its `Bottom(Undescribed)` first |
//! | `:1239-1246`, proof route | withheld, `Unspecified` with `chosen_detail` | unchanged |
//! | `:1260-1275` with `undescribed_value`, `:1287-1297` | under a seed, where the outcome is taken: `taken(OutsideDomain)`, then if `defines(seed)` the value (kept only if of the sort's kind and a member of the result sort, `member_of_result`) replaces `\bottom` | the outcome's `alternatives` in place of `undescribed_value`'s KRYPTO arms (HM-10d); `Argument(0)` is `arguments.first()` as written; an empty list counts nothing |
//!
//! ## Other readers of the names (host)
//!
//! - `evaluated.rs:96-101` reads every plugin-namespace name as evaluated: the table's served
//!   namespaces ([`HookTable::serves_namespace_of`](crate::HookTable::serves_namespace_of)).
//! - `evaluate_composed`'s check of misread token arguments (`builtin.rs:1137-1143`) runs before
//!   dispatch, as today.
//!
//! # Not expressed as data
//!
//! - Poll counts are behaviour (a run's poll bound counts them), and they are the provider's
//!   code, not its entries. A wasm module cannot poll; its fuel is its stop, so a module's stops
//!   fall at other points than the native provider's.
//! - The two sampling mechanisms are told apart by the outcome's variant, not by a field:
//!   `Chosen` is sampled where the evaluator returns, on every route, by the seed's first bit;
//!   `Undescribed` is sampled in the composition, only where the outcome is taken, by its
//!   second bit.
//! - The exemption of `Constructor` parameters from the host's definedness check is a rule of
//!   the protocol ([`Definedness::OnEveryArgument`](crate::Definedness::OnEveryArgument)), backed
//!   by registration's check that such an entry's mismatch outcome is a value.
