//! The row set krust shares with KCore: every row of KCore's registry (`kcore/open-points.toml`,
//! mirrored by [`crate::open_point::PARAMETERS`]) and every row of the READROWS set that has not
//! landed there yet ([`PENDING_ROWS`]); the row each reading krust records names
//! ([`chosen_row`]); and the rows a refusal names ([`refusal_rows`]).
//!
//! A reading krust records is a parameter reading (`open_point::ParameterReading`, which names
//! its parameter, a registry row) or an implementation-chosen value (`builtin::ChosenValue`,
//! its hook and class): [`chosen_row`] names the row of each of the latter. A pending row has no
//! entry and no readings yet: it is no [`open_point::Parameter`], no step reads it as one, and a
//! run's parameter readings never name it ([`readings_tsv_problems`]).

use crate::builtin::{ChosenClass, UnsupportedHookReason};
use crate::open_point::Parameter;

/// A row of the READROWS set that KCore's registry does not carry yet: it lands there with
/// KCore's batch, with its entry (KRS's) and its default. Its name is provisional until then;
/// this table is the one place krust spells it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PendingRow {
    /// The row's name, in the registry's form (no `kk:`, no `t<digits>` id).
    pub name: &'static str,
    /// The point the row is about, in one line.
    pub point: &'static str,
}

/// `STRING.string2int` of a text off `INT`'s syntax.
pub const STRING_TO_INT_OFF_SYNTAX: &str = "string-to-int-off-syntax";
/// `STRING.string2base` and `STRING.base2string` at a radix outside 2..36, or of a text off the
/// radix's digit syntax.
pub const RADIX_CONVERSION_OFF_DOMAIN: &str = "radix-conversion-off-domain";
/// `STRING.string2token` of a text that names no element of the sort.
pub const STRING_TO_TOKEN_NO_ELEMENT: &str = "string-to-token-no-element";
/// `BYTES.decodeBytes` of a byte sequence its encoding does not decode.
pub const DECODE_BYTES_UNDECODABLE: &str = "decode-bytes-undecodable";
/// `BYTES.string2bytes` of a string holding a code point above 255.
pub const STRING_TO_BYTES_WIDE_CHAR: &str = "string-to-bytes-wide-char";
/// `BYTES.int2bytes` at a negative length.
pub const INT_TO_BYTES_NEGATIVE_LENGTH: &str = "int-to-bytes-negative-length";
/// `FLOAT.root` at a degree of 0 or below, or an even degree of a negative value or `-0.0`.
pub const FLOAT_ROOT_OFF_DOMAIN: &str = "float-root-off-domain";
/// `FLOAT.float2int` of a NaN or an infinity.
pub const FLOAT_TO_INT_NON_FINITE: &str = "float-to-int-non-finite";
/// `FLOAT.abs` of `0.0` or `-0.0` (kk:t143-float-special-operands, point abs-zero).
pub const FLOAT_ABS_ZERO: &str = "float-abs-zero";
/// `FLOAT.abs` of an infinity (kk:t143-float-special-operands, point abs-infinity).
pub const FLOAT_ABS_INFINITY: &str = "float-abs-infinity";
/// `FLOAT.abs` of a NaN (kk:t143-float-special-operands, point abs-nan).
pub const FLOAT_ABS_NAN: &str = "float-abs-nan";
/// `FLOAT.neg` of a zero but binary64's `0.0` (kk:t143-float-special-operands, point neg-zero).
pub const FLOAT_NEG_ZERO: &str = "float-neg-zero";
/// `FLOAT.neg` of an infinity (kk:t143-float-special-operands, point neg-infinity).
pub const FLOAT_NEG_INFINITY: &str = "float-neg-infinity";
/// `FLOAT.neg` of a NaN (kk:t143-float-special-operands, point neg-nan).
pub const FLOAT_NEG_NAN: &str = "float-neg-nan";
/// The sign of a zero result of `FLOAT.add` and `FLOAT.sub` over finite operands
/// (kk:t143-float-special-operands, point zero-result-sign).
pub const FLOAT_ZERO_RESULT_SIGN: &str = "float-zero-result-sign";
/// `FLOAT.div` at a zero divisor (kk:t143-float-special-operands, point zero-divisor).
pub const FLOAT_ZERO_DIVISOR: &str = "float-zero-divisor";
/// `FLOAT.floor` of an infinity (kk:t143-float-special-operands, point floor-infinity).
pub const FLOAT_FLOOR_INFINITY: &str = "float-floor-infinity";
/// `FLOAT.rem` where the text gives no value.
pub const FLOAT_REM_OFF_DOMAIN: &str = "float-rem-off-domain";
/// `LIST.fill` at a negative length alone.
pub const LIST_FILL_NEGATIVE_LENGTH: &str = "list-fill-negative-length";
/// `RANGEMAP.elementRng`, `updateRng`, `removeRng` and `removeAll` at an improper range.
pub const RANGEMAP_IMPROPER_RANGE: &str = "rangemap-improper-range";
/// `KRYPTO.ecdsaPubKey` and `KRYPTO.ecdsaRecover` outside their documented inputs.
pub const ECDSA_OFF_DOMAIN: &str = "ecdsa-off-domain";
/// `KRYPTO.bn128add`, `bn128mul` and `bn128ate` at an argument that is no point.
pub const BN128_OFF_DOMAIN: &str = "bn128-off-domain";
/// A `MINT` hook at a sort `MInt{..}` that names no width.
pub const MINT_SORT_WITHOUT_WIDTH: &str = "mint-sort-without-width";
/// The chosen class `float-destination`.
pub const FLOAT_DESTINATION: &str = "float-destination";
/// Which element a NaN literal names, the row of the chosen class `nan-sign`
/// (kk:t90-float-literal-forms, point nan-literal-identity).
pub const FLOAT_NAN_LITERAL_IDENTITY: &str = "float-nan-literal-identity";
/// Which NaN `--Float` of a NaN is (kk:t143-float-special-operands, point
/// nan-sign-after-negation).
pub const FLOAT_NAN_SIGN_AFTER_NEGATION: &str = "float-nan-sign-after-negation";
/// The case of `STRING.base2string`'s letter digits, the row of the chosen class `letter-case`
/// (kk:t466-string-int-conversions-off-syntax, point base2string-letter-case).
pub const BASE2STRING_LETTER_CASE: &str = "base2string-letter-case";
/// The chosen class `signed-zero`.
pub const SIGNED_ZERO: &str = "signed-zero";
/// The chosen class `fresh-name`.
pub const FRESH_NAME: &str = "fresh-name";
/// The chosen class `effect-order`.
pub const EFFECT_ORDER: &str = "effect-order";
/// The chosen class `fresh-association`.
pub const FRESH_ASSOCIATION: &str = "fresh-association";
/// The chosen class `float-rounding`.
pub const FLOAT_ROUNDING: &str = "float-rounding";

/// The READROWS rows KCore's registry does not carry yet. A row leaves this list in the commit
/// that adds it to [`crate::open_point::PARAMETERS`] (the registry mirror), and never comes
/// back: a test fails while a name is both pending and in the registry, so the list only shrinks
/// as KCore's batch lands.
///
/// `crates/k-rust-backend/registry-pending-rows.json` is this list as data, an array of
/// `{"name", "point"}` objects in this order, for readers that do not read Rust (KRS's
/// `check.py`). It is kept in sync by hand when the list changes; a test
/// (`tests/backend/open_points.rs`) fails while the two differ in any name, point or position.
pub const PENDING_ROWS: &[PendingRow] = &[
    PendingRow {
        name: STRING_TO_INT_OFF_SYNTAX,
        point: "String2Int of a text off INT's syntax",
    },
    PendingRow {
        name: RADIX_CONVERSION_OFF_DOMAIN,
        point: "String2Base and Base2String at a radix outside 2..36, or digits off the radix's syntax",
    },
    PendingRow {
        name: STRING_TO_TOKEN_NO_ELEMENT,
        point: "String2Token of a text that names no element of the sort",
    },
    PendingRow {
        name: DECODE_BYTES_UNDECODABLE,
        point: "decodeBytes of a byte sequence its encoding does not decode",
    },
    PendingRow {
        name: STRING_TO_BYTES_WIDE_CHAR,
        point: "String2Bytes of a string holding a code point above 255",
    },
    PendingRow {
        name: INT_TO_BYTES_NEGATIVE_LENGTH,
        point: "Int2Bytes at a negative length",
    },
    PendingRow {
        name: FLOAT_ROOT_OFF_DOMAIN,
        point: "rootFloat at a degree <= 0, or an even degree of a negative value or -0.0",
    },
    PendingRow {
        name: FLOAT_REM_OFF_DOMAIN,
        point: "%Float where the text gives no value",
    },
    PendingRow {
        name: LIST_FILL_NEGATIVE_LENGTH,
        point: "fillList at a negative length alone",
    },
    PendingRow {
        name: RANGEMAP_IMPROPER_RANGE,
        point: "RangeMap's elementRng, updateRng, removeRng and removeAll at an improper range",
    },
    PendingRow {
        name: ECDSA_OFF_DOMAIN,
        point: "ECDSAPubKey and ECDSARecover outside their documented inputs",
    },
    PendingRow {
        name: BN128_OFF_DOMAIN,
        point: "BN128Add, BN128Mul and BN128AtePairing at an argument that is no point",
    },
    PendingRow {
        name: MINT_SORT_WITHOUT_WIDTH,
        point: "a MINT hook at a sort MInt{..} that names no width",
    },
    PendingRow {
        name: FLOAT_DESTINATION,
        point: "the result format of a Float operation over a binary32 and a binary64 operand",
    },
    PendingRow {
        name: SIGNED_ZERO,
        point: "minFloat and maxFloat of +0.0 and -0.0",
    },
    PendingRow {
        name: FRESH_NAME,
        point: "the names of the binders substOne traverses",
    },
    PendingRow {
        name: EFFECT_ORDER,
        point: "whether a decided andBool, orBool, impliesBool or #if performs its irrelevant operand's effects",
    },
    PendingRow {
        name: FRESH_ASSOCIATION,
        point: "which of a rule's two or more ! names gets which offset from the generated counter",
    },
    PendingRow {
        name: FLOAT_ROUNDING,
        point: "Float2Int at a tie",
    },
];

/// The pending row named `name`.
pub fn pending(name: &str) -> Option<&'static PendingRow> {
    PENDING_ROWS.iter().find(|row| row.name == name)
}

/// A registry row whose point is met in krust's K frontend (`crates/k-rust`: the loader, the
/// token grammar, kompile) and nowhere in the backend's steps, so it is no
/// [`Parameter`]: no step reads it, no [`crate::open_point::ReadingScope`] records it, and
/// [`crate::open_point::PARAMETERS`], the mirror of what the backend reads, leaves it out.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrontendRow {
    /// The row's registry name.
    pub name: &'static str,
    /// The row's catalogue entry, `kk:<dir>`, as the registry states it.
    pub entry: &'static str,
}

/// The registry row of `kk:t434-literal-equal-prec-regex`: a literal token production and a
/// regex matching it at its whole length, both at one written precedence.
pub const LITERAL_EQUAL_PREC_REGEX: &str = "literal-equal-prec-regex";

/// The registry row of `kk:t430-literal-two-prec`: one literal in two token productions at two
/// precedences.
pub const LITERAL_TWO_TOKEN_PRODUCTIONS: &str = "literal-two-token-productions";

/// The registry row of `kk:t431-literal-keyword-and-token`: one literal as a keyword and in a
/// token production.
pub const LITERAL_KEYWORD_AND_TOKEN_PRODUCTION: &str = "literal-keyword-and-token-production";

/// The registry row of `kk:t433-literal-own-prec-before-regex`: a literal token production and
/// a regex matching it at its whole length at a higher precedence.
pub const LITERAL_OWN_PREC_BELOW_REGEX: &str = "literal-own-prec-below-regex";

/// The registry row of `kk:t435-literal-rule-view`: a literal token production beside a regex
/// matching it, in the view of a rule, a context, a claim or a configuration.
pub const LITERAL_OWN_PREC_IN_RULE_VIEW: &str = "literal-own-prec-in-rule-view";

/// The registry row of `kk:t230-claim-reading`, point claim-modality: the claim type of a claim
/// written with neither one-path nor all-path. The frontend writes the claim's KORE, its type
/// included, so no backend step reads the point.
pub const CLAIM_WITHOUT_PATH_ATTRIBUTE: &str = "claim-without-path-attribute";

/// The registry row of `kk:t230-claim-reading`, point unmentioned-counter: a cell a claim does
/// not mention, the generated counter, on the claim's right side. The frontend writes the
/// claim's KORE, the right side's cells included, so no backend step reads the point.
pub const CLAIM_UNMENTIONED_COUNTER: &str = "claim-unmentioned-counter";

/// The registry rows krust's frontend answers ([`FrontendRow`]), in the registry's order: an
/// explicit list, never a name pattern. Its source is KRS's frontend index,
/// `krs/semantics/kore/FRONTEND-TESTS.toml` (branch `kdfrontcov`, not on main yet), whose
/// entries are the lexer points kompile rejects the texts of, which have no KORE (the two claim
/// rows of `kk:t230-claim-reading` join them: kompile rejects that text, and the claim's KORE is
/// the frontend's writing); the
/// cross-check of this list against that index waits until the index is on main. Until then
/// `tests/backend/open_points.rs` checks each row here against the registry file and the
/// catalogue: a registry row with this entry, whose text kompile rejects (`[text] kompile =
/// "rejects"`, so no KORE of kompile's reaches a backend at the point), and no parameter of
/// [`crate::open_point::PARAMETERS`] shares its entry.
pub const FRONTEND_ROWS: &[FrontendRow] = &[
    FrontendRow {
        name: LITERAL_EQUAL_PREC_REGEX,
        entry: "kk:t434-literal-equal-prec-regex",
    },
    FrontendRow {
        name: LITERAL_TWO_TOKEN_PRODUCTIONS,
        entry: "kk:t430-literal-two-prec",
    },
    FrontendRow {
        name: LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
        entry: "kk:t431-literal-keyword-and-token",
    },
    FrontendRow {
        name: LITERAL_OWN_PREC_BELOW_REGEX,
        entry: "kk:t433-literal-own-prec-before-regex",
    },
    FrontendRow {
        name: LITERAL_OWN_PREC_IN_RULE_VIEW,
        entry: "kk:t435-literal-rule-view",
    },
    FrontendRow {
        name: CLAIM_WITHOUT_PATH_ATTRIBUTE,
        entry: "kk:t230-claim-reading",
    },
    FrontendRow {
        name: CLAIM_UNMENTIONED_COUNTER,
        entry: "kk:t230-claim-reading",
    },
];

/// Whether `name` is a frontend row ([`FRONTEND_ROWS`]).
pub fn is_frontend_row(name: &str) -> bool {
    FRONTEND_ROWS.iter().any(|row| row.name == name)
}

/// The row a recorded implementation-chosen value of class `class` at `hook` names: a class
/// names its own row, except `order` and `item` (collection-member-order), `letter-case`
/// (base2string-letter-case), `nan-sign` (float-nan-literal-identity) and `outside-domain`,
/// whose row is the hook's. `None` for an `outside-domain` value of a hook the shared set has no
/// row for: a hook a definition's own table serves outside krust's default table.
pub fn chosen_row(hook: &str, class: ChosenClass) -> Option<&'static str> {
    Some(match class {
        ChosenClass::Order | ChosenClass::Item => "collection-member-order",
        ChosenClass::FloatDestination => FLOAT_DESTINATION,
        ChosenClass::NanSign => FLOAT_NAN_LITERAL_IDENTITY,
        ChosenClass::LetterCase => BASE2STRING_LETTER_CASE,
        ChosenClass::SignedZero => SIGNED_ZERO,
        ChosenClass::FreshName => FRESH_NAME,
        ChosenClass::EffectOrder => EFFECT_ORDER,
        ChosenClass::FreshAssociation => FRESH_ASSOCIATION,
        ChosenClass::FloatRounding => FLOAT_ROUNDING,
        ChosenClass::OutsideDomain => return outside_domain_row(hook),
    })
}

/// The row of an `outside-domain` value of `hook` (`builtin::chosen_value`'s sites and the
/// default table's entries that declare the class).
fn outside_domain_row(hook: &str) -> Option<&'static str> {
    Some(match hook {
        "STRING.string2int" => STRING_TO_INT_OFF_SYNTAX,
        "STRING.string2base" | "STRING.base2string" => RADIX_CONVERSION_OFF_DOMAIN,
        "STRING.string2token" => STRING_TO_TOKEN_NO_ELEMENT,
        "BYTES.decodeBytes" => DECODE_BYTES_UNDECODABLE,
        "FLOAT.root" => FLOAT_ROOT_OFF_DOMAIN,
        "KRYPTO.ecdsaPubKey" | "KRYPTO.ecdsaRecover" | "SECP256K1.ecdsaRecover" => ECDSA_OFF_DOMAIN,
        "KRYPTO.bn128add" | "KRYPTO.bn128mul" | "KRYPTO.bn128ate" => BN128_OFF_DOMAIN,
        _ => return None,
    })
}

/// The hooks without an evaluator whose refusal on values names rows, and the rows: each row's
/// point is an application of the hook (or, for a namespace `NS.`, of a hook of the namespace)
/// off its described arguments. The refusal itself is no reading of the rows, and krust refuses
/// the in-domain applications too, for want of an evaluator. A `RangeMap` value is itself an
/// application of a `RANGEMAP` hook left unevaluated (`builtin::rangemap`), and which one a step
/// refuses first depends on the value's shape (`updateRng(.RangeMap, R, V)` is refused at
/// `RANGEMAP.unit`), so every `RANGEMAP` refusal names the row of the hooks still without an
/// evaluator, rangemap-improper-range. rangemap-off-domain's points have an evaluator, and a
/// refusal names it no longer.
const REFUSALS: &[(&str, &[&str])] = &[
    ("LIST.fill", &["list-off-range", LIST_FILL_NEGATIVE_LENGTH]),
    (
        "STRING.replace",
        &["replace-negative-count", "replace-empty-needle"],
    ),
    (
        "BYTES.memset",
        &[
            "memset-bounds",
            "memset-value-range",
            "bytes-negative-start",
        ],
    ),
    ("FLOAT.rem", &[FLOAT_REM_OFF_DOMAIN]),
    ("RANGEMAP.", &[RANGEMAP_IMPROPER_RANGE]),
];

/// The registry row of an equation whose marks state `owise` beside another number.
pub const EQUATION_OWISE_BESIDE_PRIORITY: &str = "equation-owise-beside-priority";

/// The registry row of an axiom whose priority attribute states no decimal numeral of digits
/// only.
pub const PRIORITY_NOT_A_NUMERAL: &str = "priority-not-a-numeral";

/// The rows the unsupported-hook refusal of `hook` names ([`REFUSALS`]); empty for a hook whose
/// refusal is about capability alone.
pub fn refusal_rows(hook: &str) -> &'static [&'static str] {
    REFUSALS
        .iter()
        .find(|(refused, _)| {
            *refused == hook || (refused.ends_with('.') && hook.starts_with(refused))
        })
        .map_or(&[], |(_, rows)| rows)
}

/// The text of the unsupported-hook refusal of `hook` for `reason`: the reason's own text, and,
/// for a hook without an evaluator whose off-domain points are rows, those rows, which the
/// refusal takes no reading of.
pub fn refusal_text(hook: &str, reason: &UnsupportedHookReason) -> String {
    let rows = refusal_rows(hook);
    match reason {
        UnsupportedHookReason::NotImplemented if !rows.is_empty() => format!(
            "{reason}; krust refuses rather than reads the registry row {}, whose points are such applications off their described arguments",
            rows.join(", ")
        ),
        _ => reason.to_string(),
    }
}

/// The problems of a conformance run's `readings.tsv` (`scripts/conformance-ratchet.sh`):
/// `<report>\t<parameter>\t<reading>` lines, one per distinct pair a krust process's readings
/// report (`--report-readings`) lists.
/// Each line must have three fields, its parameter must be a registry row
/// ([`crate::open_point::PARAMETERS`]; a pending row is none, since it has no readings yet) and
/// its reading one that row records ([`Parameter::records`]: one of its entry's readings, or
/// `rest` on a departure row), or one krust picks for itself at a row decided `rest`
/// ([`Parameter::krust_pick`], `unspecified` included). Empty lines are allowed; nothing else.
pub fn readings_tsv_problems(text: &str) -> Vec<String> {
    let mut problems = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let number = index + 1;
        if line.is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let [_, parameter, reading] = fields.as_slice() else {
            problems.push(format!(
                "line {number}: expected 3 tab-separated fields, found {}",
                fields.len()
            ));
            continue;
        };
        match Parameter::named(parameter) {
            None if pending(parameter).is_some() => problems.push(format!(
                "line {number}: {parameter} is a pending row, which no run reads"
            )),
            None => problems.push(format!("line {number}: {parameter} names no registry row")),
            Some(named) if !named.records(reading) && !named.krust_pick(reading) => {
                problems.push(format!(
                    "line {number}: {reading} is no reading of {parameter} ({})",
                    named.entry
                ));
            }
            Some(_) => {}
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::open_point::PARAMETERS;

    /// Whether `name` is a row of the shared set: a registry row the backend reads
    /// ([`PARAMETERS`]), a frontend one ([`FRONTEND_ROWS`]) or a pending one ([`PENDING_ROWS`]).
    fn is_known_row(name: &str) -> bool {
        PARAMETERS.iter().any(|parameter| parameter.name == name)
            || is_frontend_row(name)
            || pending(name).is_some()
    }

    #[test]
    fn every_class_but_outside_domain_names_a_known_row_whatever_the_hook() {
        for class in [
            ChosenClass::Order,
            ChosenClass::Item,
            ChosenClass::FloatDestination,
            ChosenClass::NanSign,
            ChosenClass::LetterCase,
            ChosenClass::SignedZero,
            ChosenClass::FreshName,
            ChosenClass::EffectOrder,
            ChosenClass::FreshAssociation,
            ChosenClass::FloatRounding,
        ] {
            let named = chosen_row("ANY.hook", class).expect("a class names its row");
            assert!(is_known_row(named), "{class:?}: {named}");
            // A class of its own row is spelled as the row, so a warning naming the class
            // names the row; `letter-case`'s row is the registry's base2string-letter-case, and
            // `nan-sign`'s float-nan-literal-identity.
            if !matches!(
                class,
                ChosenClass::Order
                    | ChosenClass::Item
                    | ChosenClass::LetterCase
                    | ChosenClass::NanSign
            ) {
                assert_eq!(named, class.name(), "{class:?}");
            }
        }
        assert_eq!(
            chosen_row("MAP.keys_list", ChosenClass::Order),
            Some("collection-member-order")
        );
        assert_eq!(
            chosen_row("SET.choice", ChosenClass::Item),
            Some("collection-member-order")
        );
    }

    /// Every hook `builtin::chosen_value` classifies outside-domain names its row; a hook no
    /// site classifies so names none.
    #[test]
    fn an_outside_domain_value_names_its_hooks_row() {
        // Moved: STRING.substr is classified outside-domain nowhere since its empty range strictly
        // inside became the registry row substr-empty-range-inside (asserted below).
        assert_eq!(chosen_row("STRING.substr", ChosenClass::OutsideDomain), None);
        // Moved: STRING.find is classified outside-domain nowhere since its negative start became
        // the registry row find-negative-index; moved too: STRING.rfind off the haystack is the
        // registry rows rfind-below-zero and rfind-direction, no class.
        assert_eq!(chosen_row("STRING.find", ChosenClass::OutsideDomain), None);
        assert_eq!(chosen_row("STRING.rfind", ChosenClass::OutsideDomain), None);
        for (hook, expected) in [
            ("STRING.string2int", STRING_TO_INT_OFF_SYNTAX),
            ("STRING.string2base", RADIX_CONVERSION_OFF_DOMAIN),
            ("STRING.base2string", RADIX_CONVERSION_OFF_DOMAIN),
            ("STRING.string2token", STRING_TO_TOKEN_NO_ELEMENT),
            ("BYTES.decodeBytes", DECODE_BYTES_UNDECODABLE),
            ("FLOAT.root", FLOAT_ROOT_OFF_DOMAIN),
        ] {
            assert_eq!(
                chosen_row(hook, ChosenClass::OutsideDomain),
                Some(expected),
                "{hook}"
            );
        }
        // The points of kk:t143-float-special-operands are registry readings, no class: no
        // site classifies these hooks outside-domain, and nan-sign (whose row is
        // float-nan-literal-identity) and signed-zero name their rows at every hook.
        for hook in ["FLOAT.abs", "FLOAT.neg", "FLOAT.floor", "FLOAT.div"] {
            assert_eq!(chosen_row(hook, ChosenClass::OutsideDomain), None, "{hook}");
        }
        for hook in ["FLOAT.sign", "FLOAT.abs", "FLOAT.neg"] {
            assert_eq!(
                chosen_row(hook, ChosenClass::NanSign),
                Some(FLOAT_NAN_LITERAL_IDENTITY),
                "{hook}"
            );
        }
        assert_eq!(
            chosen_row("FLOAT.sub", ChosenClass::SignedZero),
            Some(SIGNED_ZERO)
        );
        // base2string's letter digits are its own row, told apart by class.
        assert_eq!(
            chosen_row("STRING.base2string", ChosenClass::LetterCase),
            Some(BASE2STRING_LETTER_CASE)
        );
        assert_eq!(
            chosen_row("STRING.length", ChosenClass::OutsideDomain),
            None
        );
    }

    /// Every entry of the default table that declares a chosen class names a row.
    #[test]
    fn every_default_table_hook_with_a_chosen_class_names_a_known_row() {
        let table = crate::hook_table::default_table();
        let mut declared = Vec::new();
        for name in crate::hook_table::default_table_names() {
            let served = table.lookup(name).expect("a default table name is served");
            if served.entry().chosen_classes.is_empty() {
                continue;
            }
            declared.push(name);
            let named = chosen_row(name, ChosenClass::OutsideDomain)
                .unwrap_or_else(|| panic!("{name} declares a chosen class and names no row"));
            assert!(is_known_row(named), "{name}: {named}");
        }
        #[cfg(feature = "krypto")]
        assert!(declared.contains(&"KRYPTO.bn128add"), "{declared:?}");
    }

    #[test]
    fn a_refusal_names_its_rows_only_for_a_hook_without_an_evaluator_that_has_them() {
        let refusal = refusal_text("LIST.fill", &UnsupportedHookReason::NotImplemented);
        assert!(
            refusal.contains("list-off-range, list-fill-negative-length"),
            "{refusal}"
        );
        // A hook without an evaluator whose refusal is about capability alone.
        let capability = refusal_text("LIST.push", &UnsupportedHookReason::NotImplemented);
        assert_eq!(
            capability,
            UnsupportedHookReason::NotImplemented.to_string()
        );
        // Another reason at a hook with rows names none: the rows are about the missing
        // evaluator's points only.
        let other = UnsupportedHookReason::ArgumentOutOfRange {
            detail: "a detail".to_owned(),
        };
        assert_eq!(refusal_text("LIST.fill", &other), "a detail");
        assert_eq!(refusal_rows("FLOAT.rem"), &[FLOAT_REM_OFF_DOMAIN]);
        // `minValueFloat` has an evaluator: its refusal at a format the backend does not compute
        // names no row, and `p1x1` is the open point float-min-value-off-domain, read there.
        assert!(refusal_rows("FLOAT.minValue").is_empty());
        let format = UnsupportedHookReason::ArgumentOutOfRange {
            detail: "this backend does not evaluate FLOAT.minValue to the format p113x15".into(),
        };
        assert!(!refusal_text("FLOAT.minValue", &format).contains("float-min-value-off-domain"));
        // Every RANGEMAP hook, the unit a value's shape may make refused first included.
        for hook in ["RANGEMAP.unit", "RANGEMAP.elementRng", "RANGEMAP.updateRng"] {
            assert_eq!(refusal_rows(hook), &[RANGEMAP_IMPROPER_RANGE], "{hook}");
        }
        // A namespace key matches no other namespace's hook.
        assert!(refusal_rows("RANGEMAPX.unit").is_empty());
        assert!(refusal_rows("FLOAT.add").is_empty());
        for (hook, named) in REFUSALS {
            for name in *named {
                assert!(is_known_row(name), "{hook}: {name}");
            }
        }
    }

    #[test]
    fn readings_tsv_lines_name_registry_rows_and_their_readings() {
        let good = "a/b.krust.log\tlist-off-range\tno-value\n\nc.krust.stderr\tint-pow-negative\tinteger-power\n";
        assert_eq!(readings_tsv_problems(good), Vec::<String>::new());
        // krust's value at a `total` symbol, at a row decided `rest`; no such name elsewhere.
        assert_eq!(
            readings_tsv_problems("x\tfloat-to-int-non-finite\tunspecified\n"),
            Vec::<String>::new()
        );
        // krust's pick sign-kept at float-nan-sign-after-negation, a probe alternative; the
        // other probe alternative, which krust does not compute, is no recordable name.
        assert_eq!(
            readings_tsv_problems("x\tfloat-nan-sign-after-negation\tsign-kept\n"),
            Vec::<String>::new()
        );
        assert_eq!(
            readings_tsv_problems("x\tfloat-nan-sign-after-negation\tsign-flips\n"),
            vec![
                "line 1: sign-flips is no reading of float-nan-sign-after-negation \
                 (kk:t143-float-special-operands)"
                    .to_owned()
            ]
        );
        assert_eq!(
            readings_tsv_problems("x\tlist-off-range\tunspecified\n"),
            vec![
                "line 1: unspecified is no reading of list-off-range (kk:t356-list-off-range)"
                    .to_owned()
            ]
        );
        assert_eq!(
            readings_tsv_problems("x\tno-such-row\tno-value\n"),
            vec!["line 1: no-such-row names no registry row".to_owned()]
        );
        assert_eq!(
            readings_tsv_problems("x\tsigned-zero\tsome-value\n"),
            vec!["line 1: signed-zero is a pending row, which no run reads".to_owned()]
        );
        assert_eq!(
            readings_tsv_problems("x\tlist-off-range\tresidue\n"),
            vec![
                "line 1: residue is no reading of list-off-range (kk:t356-list-off-range)"
                    .to_owned()
            ]
        );
        assert_eq!(
            readings_tsv_problems("x\tlist-off-range\n"),
            vec!["line 1: expected 3 tab-separated fields, found 2".to_owned()]
        );
    }
}
