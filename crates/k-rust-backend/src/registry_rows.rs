//! The row set krust shares with KCore: every row of KCore's registry (`kcore/open-points.toml`,
//! mirrored by [`crate::open_point::PARAMETERS`]) and every row of the READROWS set that has not
//! landed there yet ([`PENDING_ROWS`]); the row each reading krust records names
//! ([`chosen_row`]); the rows a refusal names ([`refusal_rows`]); and the written equations of
//! hooked symbols whose cycles rows rule ([`HOOKED_CYCLE_RULINGS`]), the one table of them, which
//! krust's whole-text reader reads.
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

/// `STRING.string2token` of a text that names no element of the sort.
pub const STRING_TO_TOKEN_NO_ELEMENT: &str = "string-to-token-no-element";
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
/// `LIST.fill` at a negative length alone (kk:t799-list-fill-negative-length, decided
/// `no-value`: the length counts the elements replaced, and no run holds a negative number of
/// them). `LIST.fill` has no evaluator yet; when it has one, a negative length gives no value.
pub const LIST_FILL_NEGATIVE_LENGTH: &str = "list-fill-negative-length";
/// `KRYPTO.ecdsaPubKey` and `KRYPTO.ecdsaRecover` outside their documented inputs.
pub const ECDSA_OFF_DOMAIN: &str = "ecdsa-off-domain";
/// `KRYPTO.bn128add`, `bn128mul` and `bn128ate` at an argument that is no point.
pub const BN128_OFF_DOMAIN: &str = "bn128-off-domain";
/// A `MINT` hook at a sort `MInt{..}` that names no width.
pub const MINT_SORT_WITHOUT_WIDTH: &str = "mint-sort-without-width";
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
        name: INT_TO_BYTES_NEGATIVE_LENGTH,
        point: "Int2Bytes at a negative length",
    },
    PendingRow {
        name: FLOAT_ROOT_OFF_DOMAIN,
        point: "rootFloat at a degree <= 0, or an even degree of a negative value or -0.0",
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

// `FrontendRow`, the frontend rows' names and `FRONTEND_ROWS`, in a file of their own that the
// build script reads too, to leave these rows out of `open_point::PARAMETERS`.
include!("registry_frontend_rows.rs");

/// Whether `name` is a frontend row ([`FRONTEND_ROWS`]).
pub fn is_frontend_row(name: &str) -> bool {
    FRONTEND_ROWS.iter().any(|row| row.name == name)
}

/// The row a recorded implementation-chosen value of class `class` at `hook` names: a class
/// names its own row, except `order` and `item` (collection-member-order; `item` at
/// `RANGEMAP.choice` rangemap-choice-which-key) and `outside-domain`, whose row is the hook's.
/// `None` for an `outside-domain` value of a hook the shared set has no row for: a hook a
/// definition's own table serves outside krust's default table; and for `rangemap-order`,
/// `float-spelling`, `json-term`, `json-edge-term` and `json-text`, whose value K's text leaves
/// open with no point (kk:t566-rangemap-keys-list-values, kk:t471-float2string-spelling,
/// kk:t475-json-string-conversions, kk:t805-json-valid-text-edges, which `ChosenClass::ruling`
/// names): no row reads it.
pub fn chosen_row(hook: &str, class: ChosenClass) -> Option<&'static str> {
    Some(match class {
        ChosenClass::RangeMapOrder
        | ChosenClass::FloatSpelling
        | ChosenClass::JsonTerm
        | ChosenClass::JsonEdgeTerm
        | ChosenClass::JsonText => return None,
        ChosenClass::Item if hook == "RANGEMAP.choice" => "rangemap-choice-which-key",
        ChosenClass::Order | ChosenClass::Item => "collection-member-order",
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
        "FLOAT.root" => FLOAT_ROOT_OFF_DOMAIN,
        "KRYPTO.ecdsaPubKey" | "KRYPTO.ecdsaRecover" | "SECP256K1.ecdsaRecover" => ECDSA_OFF_DOMAIN,
        "KRYPTO.bn128add" | "KRYPTO.bn128mul" | "KRYPTO.bn128ate" => BN128_OFF_DOMAIN,
        _ => return None,
    })
}

/// The hooks without an evaluator whose refusal on values names rows, and the rows: each row's
/// point is an application of the hook (or, for a namespace `NS.`, of a hook of the namespace)
/// off its described arguments. The refusal itself is no reading of the rows, and krust refuses
/// the in-domain applications too, for want of an evaluator. `memsetBytes` has an evaluator only
/// where its value is stated (`builtin::bytes`), and refuses at every point of each of its rows:
/// a run that leaves `dest` (memset-bounds), a `v` off -128..127 (memset-value-range, and
/// memset-empty-value-range at a count of 0), a negative start (bytes-negative-start), a negative
/// count (memset-negative-count), and a count of 0 off the range (memset-empty-off-range). So its
/// refusal names all six. A key ending in `.` names every hook
/// of that namespace. No `RANGEMAP` refusal names a row: every `RANGEMAP` row's point
/// (rangemap-off-domain, rangemap-empty-range-element, rangemap-update-improper-range at
/// `updateRng`) is read by an evaluator (`builtin::rangemap`), and the one hook still without one
/// (`.RangeMap`) has no row of its own. `removeRng` and `removeAll` at an improper range give `M`
/// unchanged, the text's answer at kk:t717-rangemap-update-improper-range's settled point
/// remove-improper-range (KCore's rel51 dropped its row), which no row reads.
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
            "memset-negative-count",
            "memset-empty-value-range",
            "memset-empty-off-range",
        ],
    ),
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

/// A hooked symbol's written equation whose deep cycle on the symbol descends everywhere but at
/// points its hook's registry rows rule (k-rust-a8's ruling of 2026-12-05, lane TARGETCYC-4d;
/// read by `k_rust::whole_text`'s value-cycle search, which finds every other cycle of a hooked
/// symbol's written equations as an unruled hooked-equation cycle).
///
/// At a hooked symbol declared `total`, the hook gives the value; a written equation is a
/// sentence about that value (kk:t398, its point (3)). Where the cycle descends, each value is
/// fixed by the hook and by values below it, and asks no fixed point. Where it may fail to
/// descend, the equation asks one, which the hook's value need not satisfy: there the text would
/// have no model unless a registry row rules the point, its readings saying which sentence yields
/// (the equation, the declaration, or neither). A row ruling every such point leaves the cycle
/// decided by the hook and the row; a run that reaches the point reads it by the row (the
/// builtin's own reading, which a default-mode run records and a strict run stops at).
///
/// The ruling is of one equation, read by its shape, never of every equation at the hook: the
/// descent is an argument about that right side and premise. The shape names the symbols it
/// passes by their hooks, so it is read the same wherever the text declares them.
#[derive(Debug)]
pub struct HookedCycleRuling {
    /// The hook (`hook{}("...")`) of the cycle's symbol.
    pub hook: &'static str,
    /// The equation's right side.
    pub value: CycleShape,
    /// A conjunct of the equation's premise, an equality of the two shapes.
    pub premise: (CycleShape, CycleShape),
    /// The registry rows ruling the points where the cycle may fail to descend.
    pub rows: &'static [crate::open_point::OpenPoint],
}

/// A pattern's shape in a [`HookedCycleRuling`].
#[derive(Debug)]
pub enum CycleShape {
    /// The equation's argument at the position: the head's argument there, or the pattern its
    /// membership binds.
    Argument(usize),
    /// A domain value of this text.
    Literal(&'static str),
    /// An application of a symbol carrying the hook.
    Hooked(&'static str, &'static [CycleShape]),
    /// An application of the equation's own symbol.
    Own(&'static [CycleShape]),
}

/// The written equations whose cycles the registry rules ([`HookedCycleRuling`]).
///
/// `STRING.countAllOccurrences` (`domains.md`:1896-1899, `function, total`): its equation
/// `countAllOccurrences(S, T) = 1 +Int countAllOccurrences(substrString(S, findString(S, T, 0)
/// +Int lengthString(T), lengthString(S)), T)`, where `findString(S, T, 0) >=Int 0`, keeps `T`
/// and calls itself at the rest of `S` after the first occurrence, which ends within `S`: where
/// `T` is not `""`, that rest is shorter than `S` by at least `lengthString(T) >= 1`, so the
/// cycle descends in `lengthString(S)` and ends. At `T = ""` it calls itself at `S` again,
/// `x = 1 +Int x`: that point is the row count-empty-needle (kk:t176, with findString's empty
/// needle composed in, search-at-length), under each of whose readings one sentence yields (the
/// equation's `n + 1`, the declaration's no value, or an unnamed value), so no reading leaves the
/// text no model.
pub const HOOKED_CYCLE_RULINGS: &[HookedCycleRuling] = &[{
    use CycleShape::{Argument, Hooked, Literal, Own};
    const FIND: CycleShape = Hooked("STRING.find", &[Argument(0), Argument(1), Literal("0")]);
    HookedCycleRuling {
        hook: "STRING.countAllOccurrences",
        value: Hooked(
            "INT.add",
            &[
                Literal("1"),
                Own(&[
                    Hooked(
                        "STRING.substr",
                        &[
                            Argument(0),
                            Hooked("INT.add", &[FIND, Hooked("STRING.length", &[Argument(1)])]),
                            Hooked("STRING.length", &[Argument(0)]),
                        ],
                    ),
                    Argument(1),
                ]),
            ],
        ),
        premise: (Hooked("INT.ge", &[FIND, Literal("0")]), Literal("true")),
        rows: &[crate::open_point::OpenPoint::COUNT_EMPTY_NEEDLE],
    }
}];

/// The problems of a conformance run's `readings.tsv` (`scripts/conformance-ratchet.sh`):
/// `<report>\t<parameter>\t<reading>` lines, one per distinct pair a krust process's readings
/// report (`--report-readings`) lists.
/// Each line must have three fields, its parameter must be a registry row
/// ([`crate::open_point::PARAMETERS`]; a pending row is none, since it has no readings yet) and
/// its reading one that row records ([`Parameter::records`]: one of its entry's readings, `rest`
/// only where the entry has it, or a departure's column mutant at a row decided `rest`), or one
/// krust picks for itself at a row decided `rest`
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

    /// Every hooked-cycle ruling names a row, each a registry row the backend reads, and no two
    /// rulings share a hook: the whole-text reader reads a hook's cycles by its one ruling.
    #[test]
    fn every_hooked_cycle_ruling_names_registry_rows_one_ruling_per_hook() {
        let mut hooks = std::collections::BTreeSet::new();
        for ruling in HOOKED_CYCLE_RULINGS {
            assert!(!ruling.rows.is_empty(), "{}", ruling.hook);
            for row in ruling.rows {
                assert!(
                    Parameter::named(row.parameter_name()).is_some(),
                    "{}: {}",
                    ruling.hook,
                    row.parameter_name()
                );
            }
            assert!(hooks.insert(ruling.hook), "{} ruled twice", ruling.hook);
        }
    }

    #[test]
    fn every_class_but_outside_domain_and_rangemap_order_names_a_known_row_whatever_the_hook() {
        for class in [
            ChosenClass::Order,
            ChosenClass::Item,
            ChosenClass::FreshName,
            ChosenClass::EffectOrder,
            ChosenClass::FreshAssociation,
            ChosenClass::FloatRounding,
        ] {
            let named = chosen_row("ANY.hook", class).expect("a class names its row");
            assert!(is_known_row(named), "{class:?}: {named}");
            // A class of its own row is spelled as the row, so a warning naming the class
            // names the row.
            if !matches!(class, ChosenClass::Order | ChosenClass::Item) {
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
        // The order of a range map's keys_list and values at two or more pairs is no point
        // (kk:t566-rangemap-keys-list-values): no row, the class citing its ruling instead; and
        // it is not collection-member-order.
        for hook in ["RANGEMAP.keys_list", "RANGEMAP.values", "ANY.hook"] {
            assert_eq!(chosen_row(hook, ChosenClass::RangeMapOrder), None, "{hook}");
        }
        assert_eq!(
            ChosenClass::RangeMapOrder.ruling(),
            Some("kk:t566-rangemap-keys-list-values")
        );
        assert!(!is_known_row(ChosenClass::RangeMapOrder.name()));
        // Which string Float2String(F) is, is no point either (kk:t471-float2string-spelling).
        for hook in ["STRING.float2string", "ANY.hook"] {
            assert_eq!(chosen_row(hook, ChosenClass::FloatSpelling), None, "{hook}");
        }
        assert_eq!(
            ChosenClass::FloatSpelling.ruling(),
            Some("kk:t471-float2string-spelling")
        );
        assert!(!is_known_row(ChosenClass::FloatSpelling.name()));
    }

    /// Every hook `builtin::chosen_value` classifies outside-domain names its row; a hook no
    /// site classifies so names none.
    #[test]
    fn an_outside_domain_value_names_its_hooks_row() {
        // Moved: STRING.substr is classified outside-domain nowhere since its empty range strictly
        // inside became the registry row substr-empty-range-inside (asserted below).
        assert_eq!(
            chosen_row("STRING.substr", ChosenClass::OutsideDomain),
            None
        );
        // Moved: STRING.find is classified outside-domain nowhere since its negative start became
        // the registry row find-negative-index; moved too: STRING.rfind off the haystack is the
        // registry rows rfind-below-zero and rfind-direction, no class.
        assert_eq!(chosen_row("STRING.find", ChosenClass::OutsideDomain), None);
        assert_eq!(chosen_row("STRING.rfind", ChosenClass::OutsideDomain), None);
        // Moved: STRING.string2token is classified outside-domain nowhere since a text that names
        // no element of its sort became the registry row string-to-token-no-element
        // (kk:t529-string2token-hooked-sort), read as a parameter at its evaluator, no class.
        assert_eq!(
            chosen_row("STRING.string2token", ChosenClass::OutsideDomain),
            None
        );
        assert!(is_known_row(STRING_TO_TOKEN_NO_ELEMENT));
        // Moved: STRING.string2int named the pending row string-to-int-off-syntax, and
        // STRING.string2base and STRING.base2string the pending row radix-conversion-off-domain;
        // both rows are gone (kk:t466-string-int-conversions-off-syntax and
        // kk:t173-string2base-sign settle their points: no value off the stated domains, no
        // class), so the three hooks name none.
        for hook in [
            "STRING.string2int",
            "STRING.string2base",
            "STRING.base2string",
        ] {
            assert_eq!(chosen_row(hook, ChosenClass::OutsideDomain), None, "{hook}");
        }
        for name in ["string-to-int-off-syntax", "radix-conversion-off-domain"] {
            assert!(!is_known_row(name), "{name}");
        }
        // Moved: BYTES.decodeBytes named the pending row decode-bytes-undecodable; the Bytes that
        // encode no String are the points of kk:t541-decodebytes-ill-formed and
        // kk:t542-decodebytes-partial-code-unit at every declaration, registry rows read at the
        // evaluator, so no site classifies the hook outside-domain and the row is gone
        // (cause: DECPART).
        assert_eq!(
            chosen_row("BYTES.decodeBytes", ChosenClass::OutsideDomain),
            None
        );
        assert!(!is_known_row("decode-bytes-undecodable"));
        assert_eq!(
            chosen_row("FLOAT.root", ChosenClass::OutsideDomain),
            Some(FLOAT_ROOT_OFF_DOMAIN)
        );
        // The points of kk:t143-float-special-operands are registry readings, no class: no
        // site classifies these hooks outside-domain, and float-rounding names its own row at
        // every hook. (`signFloat` of a NaN is no class either: the registry reading
        // float-nan-literal-identity.)
        for hook in [
            "FLOAT.abs",
            "FLOAT.neg",
            "FLOAT.floor",
            "FLOAT.div",
            "FLOAT.sign",
        ] {
            assert_eq!(chosen_row(hook, ChosenClass::OutsideDomain), None, "{hook}");
        }
        assert_eq!(
            chosen_row("FLOAT.sub", ChosenClass::FloatRounding),
            Some(FLOAT_ROUNDING)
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
        // `%Float` has an evaluator, which reads its special operands at the five rows of
        // kk:t809-float-rem-special-operands without refusing: no refusal names a row.
        assert!(refusal_rows("FLOAT.rem").is_empty());
        // `minValueFloat` has an evaluator: its refusal at a format the backend does not compute
        // names no row, and `p1x1` is the open point float-min-value-off-domain, read there.
        assert!(refusal_rows("FLOAT.minValue").is_empty());
        let format = UnsupportedHookReason::ArgumentOutOfRange {
            detail: "this backend does not evaluate FLOAT.minValue to the format p113x15".into(),
        };
        assert!(!refusal_text("FLOAT.minValue", &format).contains("float-min-value-off-domain"));
        // The RANGEMAP hooks whose off-domain points are rows have evaluators, which read them
        // (`builtin::rangemap`): no RANGEMAP refusal names a row, the unit's included.
        for hook in [
            "RANGEMAP.unit",
            "RANGEMAP.elementRng",
            "RANGEMAP.updateRng",
            "RANGEMAP.removeRng",
            "RANGEMAP.removeAll",
            "RANGEMAP.keys_list",
        ] {
            assert!(refusal_rows(hook).is_empty(), "{hook}");
        }
        // The key a range map's `choice` gives at two or more keys names its own row.
        assert_eq!(
            chosen_row("RANGEMAP.choice", ChosenClass::Item),
            Some("rangemap-choice-which-key")
        );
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
        // A name that is neither a reading of the entry nor one of krust's own picks there is no
        // recordable name: sign-kept (moved: krust's own pick at float-nan-sign-after-negation
        // until a8's ruling of 2026-12-01, which nothing takes now), and sign-flips.
        assert_eq!(
            readings_tsv_problems("x\tfloat-nan-sign-after-negation\tsign-kept\n"),
            vec![
                "line 1: sign-kept is no reading of float-nan-sign-after-negation \
                 (kk:t143-float-special-operands)"
                    .to_owned()
            ]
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
            readings_tsv_problems("x\tfloat-rounding\tsome-value\n"),
            vec!["line 1: float-rounding is a pending row, which no run reads".to_owned()]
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
