//! Pinned declaration-census rows and reference-prelude audits.

#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "../../../testdata/k/passage.rs"]
mod passage;

use std::{collections::BTreeSet, path::PathBuf};

use k_rust::{
    builtin,
    kompile::{CompilationBackend, CompileOptions},
    outer::{ResolvedSource, SyntaxBody},
};
use k_rust_backend::{
    builtin::{BuiltinError, BuiltinResult, UnsupportedHookReason, evaluate_hook},
    definition::BackendDefinition,
};
use kink_native::census::{
    CensusClass, CensusVerdict, DeclarationCensus, EXCLUDED_REFERENCE_MODULES,
    KRYPTO_REFERENCE_FILE, KRYPTO_REFERENCE_SHA256, KRYPTO_REFERENCE_TEXT, REFERENCE_FILES,
    declaration_census, internalize, reference_prelude,
};
use kink_native::exclusion::K_RUST_CRYPTO_CONTRACT_HOOKS;
use kink_native::{NativeValidator, ValidatedDefinition};
use kink_patch::Baseline;
use serde_json::json;

fn compile(name: &str) -> ValidatedDefinition {
    NativeValidator::bind(support::load(name), CompileOptions::default())
        .compile_baseline()
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn reference_backend() -> BackendDefinition {
    let side = reference_prelude().unwrap();
    internalize(side).unwrap()
}

/// The reference prelude's own census is Natural (every declaration equals itself), with the
/// pinned counts of hooked symbols and hooks; and every former fold hook
/// ([`FORMER_FOLDED_HOOKS`]) has a reference declaration. One test, so that the reference
/// prelude is compiled once.
#[test]
fn census_reference_prelude_is_natural_and_declares_the_former_fold_hooks() {
    let side = reference_prelude().unwrap();
    let census = declaration_census(side).unwrap();
    assert_eq!(
        census.verdict(),
        CensusVerdict::Natural,
        "{}",
        census.text()
    );
    assert!(census.findings().is_empty());
    let backend = reference_backend();
    let hooked = backend
        .symbols()
        .values()
        .filter(|s| s.attributes.hook.is_some())
        .count();
    let hooks: BTreeSet<_> = backend
        .symbols()
        .values()
        .filter_map(|s| s.attributes.hook.clone())
        .collect();
    // kink27 GK-3: 287 and 285 plus the 22 hooked productions of the pinned `krypto.md`'s `k`
    // fences, 22 distinct hook names none of which a builtin file declares
    // (`census_unknown_hook_probes` checks that for `KRYPTO.keccak256`).
    assert_eq!(hooked, 309);
    assert_eq!(hooks.len(), 307);
    eprintln!(
        "CENSUS_REFERENCE {}",
        json!({
            "files": REFERENCE_FILES,
            "krypto": KRYPTO_REFERENCE_FILE,
            "hooked_symbols": hooked,
            "hooks": hooks.len()
        })
    );
    for hook in FORMER_FOLDED_HOOKS {
        assert!(
            backend
                .symbols()
                .values()
                .any(|s| s.attributes.hook.as_deref() == Some(hook)),
            "former fold hook {hook} has no reference declaration"
        );
    }
    assert_eq!(FORMER_FOLDED_HOOKS.len(), 62);
}

/// The hook-name arms of k-rust 927b9ce6's constant folding (kompile/passes/constant_folding.rs
/// :286-395), which kink-native's census kept out of `inert_hook` until re-pin L2-1 (finding C-07).
/// That exclusion was dead: a hook with a reference declaration goes to rule H before `inert_hook`
/// is asked. It stays dead only while every one of these hooks has a reference declaration, which
/// this list guards; rule H itself is unchanged.
#[rustfmt::skip]
const FORMER_FOLDED_HOOKS: &[&str] = &[
    "BOOL.not",
    "BOOL.and",
    "BOOL.andThen",
    "BOOL.xor",
    "BOOL.or",
    "BOOL.orElse",
    "BOOL.implies",
    "BOOL.eq",
    "BOOL.ne",
    "INT.not",
    "INT.pow",
    "INT.powmod",
    "INT.mul",
    "INT.tdiv",
    "INT.tmod",
    "INT.ediv",
    "INT.emod",
    "INT.add",
    "INT.sub",
    "INT.shr",
    "INT.shl",
    "INT.and",
    "INT.xor",
    "INT.or",
    "INT.min",
    "INT.max",
    "INT.abs",
    "INT.log2",
    "INT.bitRange",
    "INT.signExtendBitRange",
    "INT.lt",
    "INT.gt",
    "INT.le",
    "INT.ge",
    "INT.eq",
    "INT.ne",
    "STRING.concat",
    "STRING.length",
    "STRING.chr",
    "STRING.ord",
    "STRING.substr",
    "STRING.find",
    "STRING.rfind",
    "STRING.findChar",
    "STRING.rfindChar",
    "STRING.string2int",
    "STRING.int2string",
    "STRING.string2base",
    "STRING.base2string",
    "STRING.replaceAll",
    "STRING.replace",
    "STRING.replaceFirst",
    "STRING.countAllOccurrences",
    "STRING.eq",
    "STRING.ne",
    "STRING.lt",
    "STRING.gt",
    "STRING.le",
    "STRING.ge",
    "STRING.token2string",
    "STRING.string2token",
    "STRING.string2float",
];

#[test]
fn census_excluded_modules_fail_and_declare_no_hooked_symbol() {
    let mut found = BTreeSet::new();
    for file in REFERENCE_FILES {
        let source = builtin::embedded(file).unwrap();
        let code = if file.ends_with(".md") {
            k_rust::outer::extract_fenced_k_code(&source.text, "k").unwrap()
        } else {
            source.text.clone()
        };
        let parsed = k_rust::outer::parse(source.source, &code).unwrap();
        for module in parsed.modules {
            if !EXCLUDED_REFERENCE_MODULES.contains(&module.name.as_str()) {
                continue;
            }
            found.insert(module.name.clone());
            assert!(
                !module
                    .attributes
                    .iter()
                    .any(|a| a.key == CompilationBackend::Rust.excluded_module_attribute())
            );
            for sentence in &module.sentences {
                if let k_rust::outer::Sentence::Syntax(syntax) = sentence
                    && let SyntaxBody::Productions(blocks) = &syntax.body
                {
                    assert!(
                        blocks
                            .iter()
                            .flat_map(|b| &b.productions)
                            .all(|p| p.attributes.iter().all(|a| a.key != "hook")),
                        "{} declares a hooked symbol",
                        module.name
                    );
                }
            }
            let mut resolver = |_: &str, required: &str| {
                builtin::embedded(required).ok_or_else(|| format!("{required} is not embedded"))
            };
            let text = format!(
                "requires \"{file}\"\nmodule CENSUS-REFERENCE\n imports {}\nendmodule\n",
                module.name
            );
            let result = Baseline::load(
                ResolvedSource::new("census-reference.k", text),
                "CENSUS-REFERENCE",
                None,
                &mut resolver,
                &support::options(),
            )
            .map_err(|e| e.to_string())
            .and_then(|b| {
                NativeValidator::bind(b, CompileOptions::default())
                    .compile_baseline()
                    .map_err(|e| e.to_string())
            })
            .and_then(|side| internalize(&side).map_err(|e| e.to_string()));
            let error = result.expect_err("excluded module must fail alone");
            eprintln!(
                "CENSUS_EXCLUDED {}",
                json!({"file":file,"module":module.name,"error":error})
            );
        }
    }
    assert_eq!(
        found,
        EXCLUDED_REFERENCE_MODULES
            .iter()
            .map(|s| (*s).to_owned())
            .collect()
    );
}

#[test]
fn census_unknown_hook_probes() {
    let inert = evaluate_hook("INT.kinktestUnimplemented", &[]);
    assert_eq!(
        inert,
        Ok(Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented
        )))
    );
    let implemented = evaluate_hook("KRYPTO.keccak256", &[]);
    assert_eq!(
        implemented,
        Ok(Err(BuiltinError::WrongArity {
            hook: "KRYPTO.keccak256".to_owned(),
            expected: 1,
            actual: 0
        }))
    );
    for file in REFERENCE_FILES {
        assert!(
            !builtin::embedded(file)
                .unwrap()
                .text
                .contains("KRYPTO.keccak256")
        );
    }
    eprintln!("CENSUS_HOOK_PROBES inert={inert:?} implemented={implemented:?}");
    assert!(support::dir().join("t13implemented.k").exists());
}

/// Review 1 of CS-01 (VI-T13 class V6): a LIST/MAP/SET unit, element or concat hook over a
/// non-standard collection sort C. Only C's own metadata symbol is canonicalized into a C
/// collection by the backend; any other symbol carrying the hook is evaluated by the builtin,
/// which builds K's standard SortList/SortMap/SortSet value at declared sort C.
fn typed_collection_fixture(module: &str, collection: &str, extra: &str, start: &str) -> String {
    format!(
        "module {module}-SYNTAX\n  imports INT-SYNTAX\n  imports BASIC-K\n  \
         syntax Prog ::= start(Int) [symbol(start)] | chk(KItem) [symbol(chk)] | done(Int) [symbol(done)]\n\
         endmodule\nmodule {module}\n  imports {module}-SYNTAX\n  imports BASIC-K\n  imports INT\n  \
         imports BOOL\n  imports K-EQUAL\n  configuration <k> .K </k>\n{collection}{extra}  \
         rule [start]: start(I) => chk({start})\n  rule [hit]: chk(_:Coll) => done(1)\n  \
         rule [range]: chk(X:KItem) => done(7) requires X ==K X [priority(60)]\n  \
         rule [rangeow]: chk(_) => done(0) [owise]\nendmodule\n"
    )
}

const TYPED_LIST: &str = "  syntax Coll [hook(LIST.List)]\n  \
    syntax Coll ::= Coll Coll [function, total, left, assoc, hook(LIST.concat), symbol(_Coll_), element(CollItem), unit(.Coll)]\n  \
    syntax Coll ::= \".Coll\" [function, total, hook(LIST.unit), symbol(.Coll)]\n  \
    syntax Coll ::= CollItem(Int) [function, total, hook(LIST.element), symbol(CollItem)]\n";
const TYPED_MAP: &str = "  syntax Coll [hook(MAP.Map)]\n  \
    syntax Coll ::= Coll Coll [function, total, left, assoc, comm, hook(MAP.concat), symbol(_Coll_), element(CollItem), unit(.Coll)]\n  \
    syntax Coll ::= \".Coll\" [function, total, hook(MAP.unit), symbol(.Coll)]\n  \
    syntax Coll ::= CollItem(Int, Int) [function, total, hook(MAP.element), symbol(CollItem)]\n";
const TYPED_SET: &str = "  syntax Coll [hook(SET.Set)]\n  \
    syntax Coll ::= Coll Coll [function, total, left, assoc, comm, idem, hook(SET.concat), symbol(_Coll_), element(CollItem), unit(.Coll)]\n  \
    syntax Coll ::= \".Coll\" [function, total, hook(SET.unit), symbol(.Coll)]\n  \
    syntax Coll ::= CollItem(Int) [function, total, hook(SET.element), symbol(CollItem)]\n";

fn compile_text(name: &str, module: &str, text: String) -> ValidatedDefinition {
    let mut resolver = |_: &str, required: &str| {
        kink_native::census::reference_source(required)
            .ok_or_else(|| format!("{required} is not a reference text"))
    };
    let loaded = Baseline::load(
        ResolvedSource::new(name, text),
        module,
        None,
        &mut resolver,
        &support::options(),
    )
    .unwrap_or_else(|e| panic!("{name}: {e}"));
    NativeValidator::bind(loaded, CompileOptions::default())
        .compile_baseline()
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The hooks of the `k` fences of the pinned `krypto.md`, in text order (kink27 GK-3): the 14
/// k-rust evaluates and `sha512`, `sha512_256`, `sha3`, `blake2compress`, `sha512raw`, `sha3raw`,
/// `ecdsaSign`, `verifyKZGProof`, which it does not. The `libcrypto-extra` fence is not `k`.
const KRYPTO_HOOKS: [&str; 22] = [
    "KRYPTO.keccak256",
    "KRYPTO.sha256",
    "KRYPTO.sha512",
    "KRYPTO.sha512_256",
    "KRYPTO.sha3",
    "KRYPTO.ripemd160",
    "KRYPTO.blake2compress",
    "KRYPTO.keccak256raw",
    "KRYPTO.sha256raw",
    "KRYPTO.sha512raw",
    "KRYPTO.sha512_256raw",
    "KRYPTO.sha3raw",
    "KRYPTO.ripemd160raw",
    "KRYPTO.ecdsaRecover",
    "KRYPTO.ecdsaSign",
    "KRYPTO.ecdsaPubKey",
    "KRYPTO.bn128add",
    "KRYPTO.bn128mul",
    "KRYPTO.bn128ate",
    "KRYPTO.bn128valid",
    "KRYPTO.bn128g2valid",
    "KRYPTO.verifyKZGProof",
];

/// The evaluated hooks no reference text documents: they stay rule U.
const UNDOCUMENTED_BY_ANY_REFERENCE: [&str; 6] = [
    "HASH.keccak256",
    "HASH.ripemd160",
    "HASH.sha256",
    "HASH.sha3_256",
    "KRYPTO.sha3256",
    "SECP256K1.ecdsaRecover",
];

/// kink27 GK-3: the census's `KRYPTO` reference is the plugin text at its pin, and it documents
/// 14 of the evaluated hooks k-rust has no builtin-file reference for, and none of the other six.
#[test]
fn the_krypto_reference_is_the_plugin_text_at_its_pin() {
    assert_eq!(
        kink_patch::sha256(KRYPTO_REFERENCE_TEXT.as_bytes()).to_string(),
        KRYPTO_REFERENCE_SHA256
    );
    let code = k_rust::outer::extract_fenced_k_code(KRYPTO_REFERENCE_TEXT, "k").unwrap();
    let hooks: Vec<&str> = code
        .split("hook(")
        .skip(1)
        .map(|rest| rest.split(')').next().unwrap())
        .collect();
    assert_eq!(hooks, KRYPTO_HOOKS);
    let (documented, undocumented): (Vec<&str>, Vec<&str>) = K_RUST_CRYPTO_CONTRACT_HOOKS
        .iter()
        .partition(|hook| KRYPTO_HOOKS.contains(hook));
    assert_eq!(documented.len(), 14, "{documented:?}");
    assert_eq!(undocumented, UNDOCUMENTED_BY_ANY_REFERENCE);
}

/// The k-rust tree the workspace builds against: the root of k-rust-backend's path dependency in
/// k-rust's root manifest, as `tests/exclusion.rs` reads it (kink is a part of k-rust's workspace).
fn k_rust_tree() -> PathBuf {
    let kink = kink_patch::repo::kink_root();
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(kink.join("../Cargo.toml")).unwrap()).unwrap();
    kink.join("..")
        .join(
            manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
                .as_str()
                .expect("k-rust-backend is a path dependency"),
        )
        .join("../..")
}

/// kink27 GK-3 fix round 1 (review SF2): the census's `KRYPTO` reference is the text k-rust's
/// crypto contract is stated against, so a `hit` through one of its hooks rests on k-rust
/// evaluating the operation the census admitted.
/// - `docs/compatibility.md` "Cryptographic hooks": its Sources paragraph names `651a2db5`, this
///   copy's revision, beside `207ae512`, the inventory's, and states that the two give the same
///   contract for every hook k-rust evaluates; its point-constructor sentence is the reading a
///   BN128 hook's value rests on where rule H matches `G1Point`/`G2Point` by name. Both are
///   located by anchor and opening and pinned by digest (`testdata/k/passage.rs`).
/// - k-rust's hook capability inventory (`crates/k-rust/tests/fixtures/hook-capabilities.toml`)
///   records `207ae512`'s `krypto.md` as its `[crypto]` source; its `implemented` list is exactly
///   `K_RUST_CRYPTO_CONTRACT_HOOKS` (`UNDOCUMENTED_EVALUATED_HOOKS` until rtb2 RTB2-1).
/// - Every hooked production of the copy's `k` fences has the arity `[crypto.arities]` gives its
///   hook, and its hook is `implemented` when k-rust evaluates it, else in a `[crypto.unsupported]`
///   group.
///
/// The inventory records no sorts; that the sorts agree is the Sources paragraph's statement. A
/// k-rust re-pin that moves its crypto contract to another plugin revision, or changes one of
/// these hooks, fails here, and the copy is read again against it.
#[test]
fn the_krypto_reference_is_k_rusts_crypto_contract() {
    let k_rust = k_rust_tree();
    passage::assert_pinned(
        &k_rust,
        &[
            passage::Passage {
                file: "docs/compatibility.md",
                anchor: "## Cryptographic hooks",
                opening: "The `KRYPTO` hooks are declared in blockchain-k-plugin `plugin/krypto.md`, \
                          at `207ae512`",
                lines: 2,
                digest: "314cfec92e86cfe837d3c19ef588e69204912a43198df4c9637ef54283e38799",
            },
            passage::Passage {
                file: "docs/compatibility.md",
                anchor: "## Cryptographic hooks",
                opening: "The Kore name of a point constructor is a property of the compiled \
                          definition",
                lines: 1,
                digest: "4c848787c4b3457aad657587c628855ffb405e70b4bc29e4fcd6e01a51fbf84d",
            },
        ],
    );

    let inventory: toml::Value = toml::from_str(
        &std::fs::read_to_string(
            k_rust.join("crates/k-rust/tests/fixtures/hook-capabilities.toml"),
        )
        .unwrap(),
    )
    .unwrap();
    let crypto = &inventory["crypto"];
    let strings = |value: &toml::Value| {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item.as_str().unwrap().to_owned())
            .collect::<BTreeSet<_>>()
    };
    assert!(
        strings(&crypto["sources"])
            .contains("runtimeverification/blockchain-k-plugin@207ae512:plugin/krypto.md"),
        "{:?}",
        crypto["sources"]
    );
    let implemented = strings(&crypto["implemented"]);
    assert_eq!(
        implemented,
        K_RUST_CRYPTO_CONTRACT_HOOKS
            .iter()
            .map(|hook| (*hook).to_owned())
            .collect::<BTreeSet<_>>()
    );
    let unsupported = crypto["unsupported"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|group| strings(&group["hooks"]))
        .collect::<BTreeSet<_>>();

    let code = k_rust::outer::extract_fenced_k_code(KRYPTO_REFERENCE_TEXT, "k").unwrap();
    let parsed = k_rust::outer::parse("kink-reference://krypto.md", &code).unwrap();
    let mut declared = Vec::new();
    for module in &parsed.modules {
        for sentence in &module.sentences {
            if let k_rust::outer::Sentence::Syntax(syntax) = sentence
                && let SyntaxBody::Productions(blocks) = &syntax.body
            {
                for production in blocks.iter().flat_map(|b| &b.productions) {
                    let Some(hook) = production
                        .attributes
                        .iter()
                        .find(|a| a.key == "hook")
                        .and_then(|a| a.value.clone())
                    else {
                        continue;
                    };
                    let arity = production
                        .items
                        .iter()
                        .filter(|item| {
                            matches!(
                                item,
                                k_rust::outer::ProductionItem::NonTerminal { .. }
                                    | k_rust::outer::ProductionItem::UserList { .. }
                            )
                        })
                        .count();
                    declared.push((hook, arity));
                }
            }
        }
    }
    assert_eq!(
        declared
            .iter()
            .map(|(hook, _)| hook.as_str())
            .collect::<Vec<_>>(),
        KRYPTO_HOOKS
    );
    for (hook, arity) in &declared {
        assert_eq!(
            crypto["arities"][hook.as_str()].as_integer(),
            Some(i64::try_from(*arity).unwrap()),
            "{hook}: the pinned krypto.md declares arity {arity}"
        );
        assert!(
            implemented.contains(hook) != unsupported.contains(hook),
            "{hook}: implemented {}, unsupported {}",
            implemented.contains(hook),
            unsupported.contains(hook)
        );
    }
}

/// kink27 GK-3: a declaration of a `krypto.md` hook with its documented sorts passes rule H,
/// whether it imports the plugin's `KRYPTO` module or declares its own symbols (as KRS-emitted
/// KEVM does); one with other sorts is rule H's finding, and a hook no reference text documents
/// stays rule U.
#[test]
fn plugin_hooks_are_admitted_by_name_and_signature() {
    use CensusClass::{H, U};
    let kryptouse = declaration_census(&compile_text(
        "kryptouse.k",
        "KRYPTOUSE",
        "requires \"krypto.md\"\n\
         module KRYPTOUSE\n  imports KRYPTO\n  imports BASIC-K\n  imports BYTES\n  imports STRING\n  \
         syntax Prog ::= go(Bytes) [symbol(go)] | done(String) [symbol(done)]\n  \
         configuration <k> .K </k>\n  \
         rule [go]: go(B) => done(Keccak256(B))\nendmodule\n"
            .to_owned(),
    ))
    .unwrap();
    let krskrypto = declaration_census(&compile_text(
        "krskrypto.k",
        "KRSKRYPTO",
        "module KRSKRYPTO\n  imports BASIC-K\n  imports INT\n  imports BOOL\n  imports BYTES\n  imports LIST\n  \
         syntax G1Point ::= \"(\" Int \",\" Int \")\" [symbol(kevmG1Point)]\n  \
         syntax Bytes ::= \"#kevmKeccakRaw\" \"(\" Bytes \")\" [function, total, hook(KRYPTO.keccak256raw), symbol(kevmKeccakRaw)]\n  \
         syntax Bytes ::= \"#kevmEcdsaRecover\" \"(\" Bytes \",\" Int \",\" Bytes \",\" Bytes \")\" [function, total, hook(KRYPTO.ecdsaRecover), symbol(kevmEcdsaRecover)]\n  \
         syntax G1Point ::= \"#kevmBn128Add\" \"(\" G1Point \",\" G1Point \")\" [function, total, hook(KRYPTO.bn128add), symbol(kevmBn128Add)]\n  \
         syntax Bool ::= \"#kevmBn128Ate\" \"(\" List \",\" List \")\" [function, total, hook(KRYPTO.bn128ate), symbol(kevmBn128Ate)]\n  \
         syntax Prog ::= go(Bytes) [symbol(go)] | done(Bytes) [symbol(done)]\n  \
         configuration <k> .K </k>\n  \
         rule [go]: go(B) => done(#kevmKeccakRaw(B))\nendmodule\n"
            .to_owned(),
    ))
    .unwrap();
    let kryptomisfit = declaration_census(&compile_text(
        "kryptomisfit.k",
        "KRYPTOMISFIT",
        "module KRYPTOMISFIT\n  imports BASIC-K\n  imports INT\n  imports BYTES\n  imports STRING\n  \
         syntax Int ::= keccakInt(Bytes) [function, hook(KRYPTO.keccak256raw), symbol(keccakInt)]\n  \
         syntax String ::= hashKeccak(Bytes) [function, hook(HASH.keccak256), symbol(hashKeccak)]\n  \
         syntax String ::= sha3Hex(Bytes) [function, hook(KRYPTO.sha3256), symbol(sha3Hex)]\n  \
         syntax Int ::= sha512Int(Bytes) [function, hook(KRYPTO.sha512), symbol(sha512Int)]\n  \
         syntax Prog ::= go(Bytes) [symbol(go)] | done(Int) [symbol(done)]\n  \
         configuration <k> .K </k>\n  \
         rule [go]: go(B) => done(keccakInt(B))\nendmodule\n"
            .to_owned(),
    ))
    .unwrap();
    for (name, census) in [
        ("KRYPTOUSE", &kryptouse),
        ("KRSKRYPTO", &krskrypto),
        ("KRYPTOMISFIT", &kryptomisfit),
    ] {
        eprintln!("GK3_CENSUS {name} {}", census.text());
    }
    assert_eq!(
        kryptouse.verdict(),
        CensusVerdict::Natural,
        "{}",
        kryptouse.text()
    );
    assert!(
        kryptouse
            .inert()
            .iter()
            .all(|inert| !inert.hook.starts_with("KRYPTO.")),
        "{:?}",
        kryptouse.inert()
    );
    assert_eq!(
        krskrypto.verdict(),
        CensusVerdict::Natural,
        "{}",
        krskrypto.text()
    );
    let rows: Vec<_> = kryptomisfit
        .findings()
        .iter()
        .map(|finding| (finding.class, finding.symbol.as_str()))
        .collect();
    assert_eq!(
        rows,
        [
            (U, "LblhashKeccak"),
            (H, "LblkeccakInt"),
            (U, "Lblsha3Hex"),
            (H, "Lblsha512Int")
        ]
    );
    assert_eq!(
        kryptomisfit.findings()[1].expected.as_deref(),
        Some("(SortBytes) -> SortBytes")
    );
    // Fix round 1 (review SF3): `KRYPTO.sha512`, which k-rust does not evaluate, declared with
    // another result sort than `krypto.md`'s does not bind the documented operation, so it is
    // rule H's finding; before GK-3 (no reference declared it) it was listed inert.
    assert_eq!(
        kryptomisfit.findings()[3].expected.as_deref(),
        Some("(SortBytes) -> SortString")
    );
}

/// A definition `module` (in `name`) whose main module imports STRING, INT and ID beside BASIC-K,
/// declares the token sort `KoreString` (`[token]`, no sort hook) and the constructor sort
/// `Plain`, and adds `declarations`.
fn token_hook_definition(name: &str, module: &str, declarations: &str) -> ValidatedDefinition {
    compile_text(
        name,
        module,
        format!(
            "module {module}\n  imports BASIC-K\n  imports INT\n  imports STRING\n  imports ID\n  \
             syntax KoreString [token]\n  syntax Plain ::= plain() [symbol(plain)]\n{declarations}  \
             syntax Prog ::= go(KoreString) [symbol(go)] | done(String) [symbol(done)]\n  \
             configuration <k> .K </k>\nendmodule\n"
        ),
    )
}

/// KN-1: K's text states `STRING.token2string` and `STRING.string2token` at any token sort
/// (kk:t405-hook-attribute, statement (A) and reason (1); `user_manual.md:620-631`, "allows
/// conversion of any token to a string", `FooToString(Foo)`, and its inverse), so rule H admits
/// `(T) -> String` and `(String) -> T` at a `[token]` sort `T` with no sort hook, besides the
/// reference's signatures (`Id`, and `KVar` for `string2token`). At a hooked sort (`Int`), at a
/// constructor sort (`Plain`, no `[token]`) and with another result sort the hooks stay rule H's
/// finding, whose expectation names what is admitted. Neither hook is one the exclusion census
/// reads: K's text determines the value, the token's text as a String.
#[test]
fn token_conversions_are_admitted_at_an_unhooked_token_sort() {
    use CensusClass::H;
    let admitted = declaration_census(&token_hook_definition(
        "kn1token.k",
        "KN1TOKEN",
        "  syntax String ::= kstring(KoreString) [function, total, hook(STRING.token2string), symbol(kstring)]\n  \
         syntax KoreString ::= kstr(String) [function, total, hook(STRING.string2token), symbol(kstr)]\n  \
         syntax String ::= idName(Id) [function, total, hook(STRING.token2string), symbol(idName)]\n",
    ))
    .unwrap();
    assert_eq!(
        admitted.verdict(),
        CensusVerdict::Natural,
        "{}",
        admitted.text()
    );
    let misfit = declaration_census(&token_hook_definition(
        "kn1misfit.k",
        "KN1MISFIT",
        "  syntax String ::= int2s(Int) [function, total, hook(STRING.token2string), symbol(int2s)]\n  \
         syntax Int ::= tok2i(KoreString) [function, total, hook(STRING.token2string), symbol(tok2i)]\n  \
         syntax String ::= plain2s(Plain) [function, total, hook(STRING.token2string), symbol(plain2s)]\n  \
         syntax Int ::= s2int(String) [function, total, hook(STRING.string2token), symbol(s2int)]\n",
    ))
    .unwrap();
    let rows: Vec<_> = misfit
        .findings()
        .iter()
        .map(|finding| (finding.class, finding.symbol.as_str()))
        .collect();
    assert_eq!(
        rows,
        [
            (H, "Lblint2s"),
            (H, "Lblplain2s"),
            (H, "Lbls2int"),
            (H, "Lbltok2i")
        ],
        "{}",
        misfit.text()
    );
    let expected = |symbol: &str| {
        misfit
            .findings()
            .iter()
            .find(|finding| finding.symbol == symbol)
            .and_then(|finding| finding.expected.as_deref())
            .unwrap()
            .to_owned()
    };
    assert_eq!(
        expected("Lblint2s"),
        "(SortId) -> SortString, or (T) -> SortString at a [token] sort T of the definition \
         with no sort hook"
    );
    assert_eq!(expected("Lbltok2i"), expected("Lblint2s"));
    assert_eq!(
        expected("Lbls2int"),
        "(SortString) -> SortId or (SortString) -> SortKVar, or (SortString) -> T at a [token] \
         sort T of the definition with no sort hook"
    );
    for hook in ["STRING.token2string", "STRING.string2token"] {
        assert!(!kink_native::exclusion::census_hook(hook), "{hook}");
    }
}

mod kink_tier {
    use super::*;

    /// Re-pin R0a (finding E-06): the flagged fixture is t13tok.k, since t13role.k no longer
    /// compiles at 501f18b9. It had two H findings; since KN-1 rule H admits `tok2s`
    /// (`STRING.token2string` at the unhooked token sort `Tok`), so its one finding is `b2t`
    /// (`KEQUAL.ite` at `Tok`).
    #[test]
    #[ignore = "kink"]
    fn census_is_deterministic() {
        for name in ["counter.k", "t13tok.k"] {
            let first = declaration_census(&compile(name)).unwrap();
            let second = declaration_census(&compile(name)).unwrap();
            assert_eq!(first.text(), second.text());
            assert_eq!(first.digest(), second.digest());
            assert!(
                !first.text().contains(
                    kink_patch::repo::kink_crate("kink-native")
                        .to_str()
                        .unwrap()
                )
            );
            assert!(!first.text().contains("/home"));
            if name == "t13tok.k" {
                assert_eq!(first.findings().len(), 1);
            }
            for finding in first.findings() {
                assert_eq!(finding.source.as_deref(), Some("Source(t13tok.k)"));
                assert!(finding.location.is_some());
            }
        }
    }

    /// Re-pin L1-4: a census read back from its value ([`DeclarationCensus::from_value`], kink-flow's
    /// census memo) is the census, for a natural, a flagged (findings with hooks, sources and
    /// locations) and an inert-hook fixture; any value it would not write is refused.
    #[test]
    #[ignore = "kink"]
    fn a_census_reads_back_from_its_value_and_nothing_else_does() {
        for name in ["counter.k", "t13tok.k", "t13inert.k", "t13implemented.k"] {
            let census = declaration_census(&compile(name)).unwrap();
            let value = census.value();
            assert_eq!(
                DeclarationCensus::from_value(&value).as_ref(),
                Some(&census),
                "{name}"
            );
            let mut other = Vec::new();
            for (key, changed) in [
                ("census", json!("kink/declaration-census/v0")),
                ("k_rust", json!("0000000")),
                (
                    "verdict",
                    json!(if census.findings().is_empty() {
                        "flagged"
                    } else {
                        "natural"
                    }),
                ),
                ("findings", json!(null)),
                ("extra", json!(1)),
            ] {
                let mut forged = value.clone();
                forged[key] = changed;
                other.push(forged);
            }
            if let Some(first) = census.findings().first() {
                assert!(first.location.is_some());
                let mut forged = value.clone();
                forged["findings"][0]["class"] = json!("X");
                other.push(forged);
                let mut forged = value.clone();
                forged["findings"][0]["location"] = json!([1, 2, 3]);
                other.push(forged);
            }
            for forged in other {
                assert_eq!(
                    DeclarationCensus::from_value(&forged),
                    None,
                    "{name}: {forged}"
                );
            }
        }
    }

    #[test]
    #[ignore = "kink"]
    fn census_role_hook_only_on_the_metadata_symbol() {
        use CensusClass::H;
        let rows = [
            // Review 1 reproducers: Killed on an equivalent mutant while census-natural.
            (
                "RVLISTELEM",
                TYPED_LIST,
                "  syntax Coll ::= mk2(Int) [function, total, hook(LIST.element), symbol(mk2)]\n",
                "mk2(I)",
                vec![(H, "Lblmk2")],
            ),
            (
                "RVLISTUNIT",
                TYPED_LIST,
                "  syntax Coll ::= mt() [function, total, hook(LIST.unit), symbol(mt)]\n",
                "mt()",
                vec![(H, "Lblmt")],
            ),
            (
                "RVMAPELEM",
                TYPED_MAP,
                "  syntax Coll ::= mk2(Int, Int) [function, total, hook(MAP.element), symbol(mk2)]\n",
                "mk2(I, I)",
                vec![(H, "Lblmk2")],
            ),
            (
                "RVSETELEM",
                TYPED_SET,
                "  syntax Coll ::= mk2(Int) [function, total, hook(SET.element), symbol(mk2)]\n",
                "mk2(I)",
                vec![(H, "Lblmk2")],
            ),
            // Fail closed beyond the reproducers: a second unit over a typed map or set, and a
            // concat that is not C's metadata concat, are findings too.
            (
                "RVMAPUNIT",
                TYPED_MAP,
                "  syntax Coll ::= mt() [function, total, hook(MAP.unit), symbol(mt)]\n",
                "mt()",
                vec![(H, "Lblmt")],
            ),
            (
                "RVLISTCAT",
                TYPED_LIST,
                "  syntax Coll ::= cat(Coll, Coll) [function, total, hook(LIST.concat), symbol(cat)]\n",
                "cat(CollItem(I), .Coll)",
                vec![(H, "Lblcat")],
            ),
            // Controls: the metadata element itself, and MAP.in_keys (result Bool) over a typed map.
            ("RVLISTCTL", TYPED_LIST, "", "CollItem(I)", vec![]),
            (
                "RVMAPINKEYS",
                TYPED_MAP,
                "  syntax Bool ::= Int \"inK\" Coll [function, total, hook(MAP.in_keys), symbol(inK)]\n",
                "CollItem(I, I)",
                vec![],
            ),
        ];
        for (module, collection, extra, start, expected) in rows {
            let name = format!("{}.k", module.to_ascii_lowercase());
            let side = compile_text(
                &name,
                module,
                typed_collection_fixture(module, collection, extra, start),
            );
            let census = declaration_census(&side).unwrap();
            let actual: Vec<_> = census
                .findings()
                .iter()
                .map(|f| (f.class, f.symbol.as_str()))
                .collect();
            assert_eq!(actual, expected, "{name}: {}", census.text());
            assert_eq!(
                census.verdict(),
                if expected.is_empty() {
                    CensusVerdict::Natural
                } else {
                    CensusVerdict::Flagged
                },
                "{name}: {}",
                census.text()
            );
            assert!(census.inert().is_empty(), "{name}: {}", census.text());
            eprintln!(
                "CENSUS_ROLE_HOOK {}",
                json!({"file": name, "census": census.value()})
            );
        }
    }
}
