//! The row set krust shares with KCore: every row of KCore's registry (`kcore/open-points.toml`,
//! mirrored by [`PARAMETERS`]) and every row of the READROWS set that has not landed there yet
//! ([`PENDING_ROWS`]); krust's typed disposition at each ([`DISPOSITIONS`]); the row each
//! reading krust records names ([`chosen_row`]); and the rows a refusal names
//! ([`refusal_rows`]).
//!
//! A reading krust records is a parameter reading (`open_point::ParameterReading`, which names
//! its parameter, a registry row) or an implementation-chosen value (`builtin::ChosenValue`,
//! its hook and class): [`chosen_row`] names the row of each of the latter. A pending row has no
//! entry and no readings yet: it is no [`open_point::Parameter`], no step reads it as one, and a
//! run's parameter readings never name it ([`readings_tsv_problems`]).

use crate::builtin::{ChosenClass, UnsupportedHookReason};
use crate::open_point::{PARAMETERS, Parameter};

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
/// The chosen class `nan-sign`.
pub const NAN_SIGN: &str = "nan-sign";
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
/// that adds it to [`PARAMETERS`] (the registry mirror), and never comes back: a test fails while
/// a name is both pending and in the registry, so the list only shrinks as KCore's batch lands.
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
        name: NAN_SIGN,
        point: "the sign bit signFloat gives of a NaN",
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
/// [`PARAMETERS`], the mirror of what the backend reads, leaves it out. It has a disposition
/// like every other row of the shared set ([`DISPOSITIONS`]).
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
/// [`PARAMETERS`] shares its entry.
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

/// Every row of the shared set: the registry's that the backend reads ([`PARAMETERS`]), in its
/// order, then the registry's frontend ones ([`FRONTEND_ROWS`]), then the pending ones
/// ([`PENDING_ROWS`]).
pub fn known_rows() -> impl Iterator<Item = &'static str> {
    PARAMETERS
        .iter()
        .map(|parameter| parameter.name)
        .chain(FRONTEND_ROWS.iter().map(|row| row.name))
        .chain(PENDING_ROWS.iter().map(|row| row.name))
}

/// Whether `name` is a row of the shared set.
pub fn is_known_row(name: &str) -> bool {
    known_rows().any(|known| known == name)
}

/// krust's disposition at a row, in the form of the registry's typed `krust` field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Disposition {
    /// krust answers the row's point as its decided reading (or its policy's pick); at a row
    /// whose default is `rest`, which names no value, a default-mode run takes krust's own
    /// value where it picks one (`open_point::Parameter::krust_pick`, owner ruling relayed by
    /// a8 2026-11-28) and records it by name, as no decided reading (replaceat-empty-off-range's
    /// `letter`), while a strict run stops and work that must hold in every reading concludes
    /// only what holds under every interpretation; where krust picks nothing it records `rest`
    /// where a step reads the point and nothing where no step does
    /// (function-application-without-equation); at an undecided row, it takes no reading there
    /// in any mode.
    Follows,
    /// krust refuses the step at the row's point, and the refusal names the row
    /// ([`refusal_rows`], a load refusal, or a frontend lexing halt at a row decided `rest`
    /// where the frontend's choice is to refuse).
    Refuses,
    /// krust answers the point in fewer cases than a reading would, contradicting none: it
    /// leaves the application unevaluated, withholds it outside an execution, or takes one
    /// admitted value only in an execution and marks the leaf with the row ([`chosen_row`]).
    Weaker,
    /// krust meets no instance of the point.
    NotApplicable,
}

/// Why a disposition token is not one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DispositionTokenError {
    /// `differs`, which the shared set rejects: krust may answer a point less than a reading
    /// does, never otherwise.
    Differs,
    /// Some other token.
    Unknown(String),
}

impl Disposition {
    /// The disposition `token` spells: `follows`, `refuses`, `weaker` or `n/a`.
    pub fn parse(token: &str) -> Result<Self, DispositionTokenError> {
        match token {
            "follows" => Ok(Self::Follows),
            "refuses" => Ok(Self::Refuses),
            "weaker" => Ok(Self::Weaker),
            "n/a" => Ok(Self::NotApplicable),
            "differs" => Err(DispositionTokenError::Differs),
            other => Err(DispositionTokenError::Unknown(other.to_owned())),
        }
    }

    /// The token that spells this disposition.
    pub fn token(self) -> &'static str {
        match self {
            Self::Follows => "follows",
            Self::Refuses => "refuses",
            Self::Weaker => "weaker",
            Self::NotApplicable => "n/a",
        }
    }
}

/// krust's disposition at one row: the row's name, the disposition's token
/// ([`Disposition::parse`]) and a one-line reason naming the code it rests on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RowDisposition {
    pub row: &'static str,
    pub krust: &'static str,
    pub reason: &'static str,
}

const fn row(row: &'static str, krust: &'static str, reason: &'static str) -> RowDisposition {
    RowDisposition { row, krust, reason }
}

/// The reason shared by the chosen classes' rows: what an execution and every other route do.
const MARKED: &str = "an execution takes one admitted value and marks the leaf ImplementationChosenValue naming this row (builtin::chosen_value, registry_rows::chosen_row); every other route leaves the application unevaluated";

/// krust's disposition at every row of the shared set ([`known_rows`]), one entry each. Checked
/// against the registry file and [`PENDING_ROWS`] by `tests/backend/open_points.rs`.
pub const DISPOSITIONS: &[RowDisposition] = &[
    // The registry's rows, in its order.
    row(
        "rule-blocks-with-undefined-result",
        "follows",
        "rewrite::step reads applied-blocks and records it (OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT)",
    ),
    row(
        "hook-at-declared-sort",
        "follows",
        "builtin::set reads hook-carries at an overlap and records it (OpenPoint::HOOK_AT_DECLARED_SORT)",
    ),
    row(
        "functional-attribute-meaning",
        "follows",
        "where a symbol's one value rests on functional{}() alone (definition::functional_attribute_alone: no written one-value sentence, no constructed role, not function{}() beside total{}()) its attributes state no one value (SymbolAttributes::one_value_rests_on_functional_axiom), and the step that discharges such an application's definedness asks functional-axiom there (definedness::apply_ceil_equation, open_point::rests_on_functional_axiom; a rule whose load discharge rested on it asks at each step by it, rewrite::apply): a default-mode run records it on that step's results, a strict run halts there (open(functional-attribute-meaning)); the load records nothing of it (a8 ruling 2026-11-28)",
    ),
    row(
        "rule-with-two-priorities",
        "follows",
        "rule_order reads priority-smaller and records it (OpenPoint::RULE_WITH_TWO_PRIORITIES)",
    ),
    row(
        "rule-owise-beside-priority",
        "follows",
        "rule_order reads least-candidate's pick and records it (OpenPoint::RULE_OWISE_BESIDE_PRIORITY)",
    ),
    row(
        EQUATION_OWISE_BESIDE_PRIORITY,
        "follows",
        "a function equation of owise beside one other number ranks at the less of the two, least-candidate's pick, its written premise kept (owise_premise); simplify::scan reads the pick where the equation that applied and an equation whose number lies between the two may both apply at an application, and records it (OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY); strict mode stops there; the deferred single-step selection decides nothing at such a function",
    ),
    row(
        "mint-literal-out-of-range",
        "follows",
        "literal.rs reads residue and records it (OpenPoint::MINT_LITERAL_OUT_OF_RANGE)",
    ),
    row(
        "overload-uncovered-arguments",
        "follows",
        "every separation or decomposition by roots of a production of an overload family of constructor productions asks open_point::separates_overload_family, the family's closure read at load (OverloadGraph::family): the matcher's and the unifier's root refutations and same-application decompositions (Matcher::conclude, past a decomposition, asks only where a refutation rests on it), the overload lowering (Matcher::no_lowering, may_be_injected_from), the instance-normal scan's root test, Term::apart_with, predicate_truth, KEQUAL and the rule index; a meet-closed family reads overload-equal and records it, one that is not reads overload-equal-covered-only, separating nothing and naming the point, and a strict run stops (OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS)",
    ),
    row(
        "cell-below-its-collection",
        "weaker",
        "krust answers the row wherever it builds the one-instance form and withholds elsewhere, contradicting nothing: definition::BackendDefinition::canonical_injection makes inj{C, Y}(c) YItem(c) at a Set or List cell collection and, at a Map one, the binding of the key the definition's one key equation (f(cell(X1, ..., Xn)) = Xi, found by shape) states, and inj{C, T}(c) above Y inj{Y, T} of that collection, wherever the internalizer, the matcher or the unifier builds or meets it; an instance whose key is not computed (a variable, a function application, no key equation or several) keeps its injection, which the matcher, the unifier and match_injection_equality (Withheld: simplify, KEQUAL, definedness) leave open against its collection, and which is not constructor-like (SymbolAttributes::cell_collection_instance), so the context-free truth of an equation (rewrite::predicates::predicate_truth, predicate_root_truth) leaves a ground one open against its collection too, at any depth (every term holding a ground kept injection, a configuration included, is then not constructor-like, so it is not taken as defined, as unequal to another constructor-like term, or as concrete for a rule's concrete/symbolic side condition by the syntactic readings); recording nothing",
    ),
    row(
        PRIORITY_NOT_A_NUMERAL,
        "refuses",
        "rule::RuleAttributes::parse refuses at load every axiom whose priority attribute states no decimal numeral of digits only (empty, another string, sort parameters, no argument or several, no string literal), naming this row (AxiomError::PriorityNotANumeral; following unstated is ticket krust-priority-unstated-follows)",
    ),
    row(
        "rewrite-free-set-variable",
        "follows",
        "a step through a rewrite rule whose left side holds a set variable reads model-condition and records it (OpenPoint::REWRITE_FREE_SET_VARIABLE, apply::set_variable_answer): it gives the diagonal successors beside an undecided remainder naming the point (step::with_set_variable_alternative), so stuck, final, no-path and exact-successor answers past it are withheld; a left side that matches only with a set variable at several elements gives only that open point, and one refuted with each set-variable occurrence read as its own element variable gives no step",
    ),
    row(
        "equation-nonexecutable-beside-owise",
        "weaker",
        "simplify::scan reads in-order where an owise equation applies and a non-executable sibling may, records it, and blocks the owise equation, keeping the application unevaluated (OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE); strict mode stops there; the sibling's own value, which in-order gives, is not computed",
    ),
    row(
        "function-application-without-equation",
        "follows",
        "rest names no value and no answer rests on it: a partial application no equation fixes keeps an opaque definedness obligation the successor carries (definedness.rs, rewrite::apply), which holds under every interpretation, so no reading is taken or recorded and strict mode has no step to stop at; a cycle stops with EvaluationCycle",
    ),
    row(
        "int-pow-negative",
        "follows",
        "builtin::int_pow reads stated-value-else-none's pick and records it (OpenPoint::INT_POW_NEGATIVE)",
    ),
    row(
        "int-powmod-negative",
        "follows",
        "builtin::int_powmod reads stated-value-else-none's pick and records it (OpenPoint::INT_POWMOD_NEGATIVE)",
    ),
    row(
        "replace-negative-count",
        "refuses",
        "STRING.replace has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, naming this row",
    ),
    row(
        "memset-bounds",
        "refuses",
        "BYTES.memset has no evaluator: on values the step is the unsupported-hook refusal, naming this row",
    ),
    row(
        "memset-value-range",
        "refuses",
        "BYTES.memset has no evaluator: on values the step is the unsupported-hook refusal, naming this row",
    ),
    row(
        "bytes-negative-start",
        "weaker",
        "builtin::bytes reads no-value at replaceAtBytes and records it (OpenPoint::BYTES_NEGATIVE_START, absent_at_open_point); memsetBytes has no evaluator and is the unsupported-hook refusal naming this row",
    ),
    row(
        "replaceat-empty-off-range",
        "follows",
        "decided rest: at replaceAtBytes of an empty src off range a default-mode run takes krust's own pick letter, records it by name (not decided) and gives \\bottom, Stated (OpenPoint::REPLACEAT_EMPTY_OFF_RANGE, bytes.rs:340-349 empty_off_range, open_point::chosen_or_picked); at a symbol declared total the declaration excludes letter and the application is left unevaluated, defined, naming the point, krust's answer there, recorded as its pick unspecified (open_point::UNSPECIFIED, not decided; builtin::at_open_points); a strict run stops there; work in no scope withholds, unevaluated with its definedness unknown; an Explore assignment keeps its reading (rest: recorded, unevaluated)",
    ),
    row(
        "rangemap-off-domain",
        "refuses",
        "RANGEMAP has no evaluator: on values lookup, find_range and concat (or the RangeMap value's own hook, refused first) are the unsupported-hook refusal, and every RANGEMAP refusal names this row",
    ),
    row(
        "list-off-range",
        "weaker",
        "builtin::list reads no-value at get, make, range, update and updateAll and records it (OpenPoint::LIST_OFF_RANGE); fillList has no evaluator and is the unsupported-hook refusal naming this row",
    ),
    row(
        "chr-ord-off-range",
        "follows",
        "builtin::string reads no-value and records it (OpenPoint::CHR_ORD_OFF_RANGE)",
    ),
    row(
        BASE2STRING_LETTER_CASE,
        "weaker",
        "an execution takes lowercase, the decided reading (builtin::string base_to_string, to_str_radix), and marks the leaf ImplementationChosenValue naming this row (builtin::chosen_value, chosen_row); a choice_sampling seed may take uppercase; every other route leaves the application unevaluated",
    ),
    row(
        "collection-order-and-choice",
        "follows",
        "builtin::map and builtin::set read empty-no-value at an empty choice and record it (OpenPoint::COLLECTION_ORDER_AND_CHOICE)",
    ),
    row(
        "collection-member-order",
        "weaker",
        "an execution reads value-order and records it (builtin::member_order, OpenPoint::COLLECTION_MEMBER_ORDER); a proof route withholds the application as class order or item, naming this row (chosen_row)",
    ),
    row(
        "mint-division-by-zero",
        "follows",
        "builtin::mint reads stated-value-else-none's pick and records it (OpenPoint::MINT_DIVISION_BY_ZERO)",
    ),
    row(
        "float-format-nonpositive-field",
        "follows",
        "builtin::float reads no-value and records it (OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD)",
    ),
    row(
        "int-to-bytes-unsigned-negative",
        "weaker",
        "Int2BytesNoLen has no evaluator and no domains.md equation covers Unsigned at I < 0: the application stays unevaluated, claiming no length (no value is computed under either reading)",
    ),
    row(
        "bytes-to-int-empty",
        "follows",
        "builtin::bytes reads zero and records it (OpenPoint::BYTES_TO_INT_EMPTY)",
    ),
    row(
        "hookless-token-literal",
        "follows",
        "a step whose outcome rests on a hookless domain value (crate::hookless: the matcher, the unifier, rewrite::step's clash walk, the Map and Set hooks, KEQUAL, definedness, the SMT translation) takes distinct-elements and records it in default mode, and a strict run stops (OpenPoint::HOOKLESS_TOKEN_LITERAL; the t443 sites are lane krust-hookless-token-check's)",
    ),
    row(
        "replaceat-end-bound",
        "follows",
        "builtin::bytes reads description and records it (OpenPoint::REPLACEAT_END_BOUND)",
    ),
    row(
        "total-attribute-meaning",
        "weaker",
        "definition.rs symbol_attributes reads nothing from total{}() without function{}() (the symbol is SymbolType::Plain, a macro or alias Function(Partial), its definedness owed): states-nothing, weaker than the default at-least-one (ticket krust-total-alone-at-least-one), recorded by BackendDefinition::load_readings wherever such a symbol owes definedness (open_point::TOTAL_ALONE_STATES_NOTHING)",
    ),
    row(
        "injective-attribute-meaning",
        "weaker",
        "term.rs SymbolAttributes::head_role reads neither injectivity nor one value from injective{}(): in the row's scope (a symbol written without function{}() or with anywhere{}(), SymbolAttributes::injective_in_attribute_row_scope) attribute-only, weaker than the default unique-output, recorded by BackendDefinition::load_readings wherever such a symbol has no exactly-one-value fact (open_point::INJECTIVE_ALONE_ATTRIBUTE_ONLY); at a function{}() without anywhere{}(), which the row does not reach, krust reads nothing from the attribute and records nothing of the row; no application is decomposed or refuted by its arguments on the attribute, and a match at a non-free head is one instance whose exactness a step withholds (MissingFact::Injectivity)",
    ),
    row(
        "anywhere-production-value",
        "follows",
        "BackendDefinition::irreducible_application_is_defined reads is-value, load_readings records it, and a strict run halts where a step rests on it (OpenPoint::ANYWHERE_PRODUCTION_VALUE)",
    ),
    row(
        "k-sequence-freeness",
        "follows",
        "what rests on (c), every sequence finite, is the refutation of X = t by a rigid cycle through kseq (term::head::RigidCycle::refutes, read by the matcher's and the unifier's bind): it takes free-sequences and records it in default mode, a strict run stops, and work no run answers with keeps the pair (OpenPoint::K_SEQUENCE_FREENESS); kseq's and dotk's clash and componentwise comparison in compare_roots are (b), which constructor{}() states under every reading of kk:t396 where no sentence equates their terms (constructor-attribute-meaning's otherwise), and their one value is functional-attribute-meaning's",
    ),
    row(
        FLOAT_ABS_ZERO,
        "follows",
        "builtin::float reads abs-positive-zero at absFloat of either zero of binary32 and binary64 and records it (OpenPoint::FLOAT_ABS_ZERO); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_ABS_INFINITY,
        "follows",
        "builtin::float reads abs-infinity at absFloat of either infinity of binary32 and binary64, giving the format's positive infinity, and records it (OpenPoint::FLOAT_ABS_INFINITY); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_ABS_NAN,
        "follows",
        "builtin::float reads abs-nan at absFloat of a NaN of binary32 and binary64, giving the format's NaN, and records it (OpenPoint::FLOAT_ABS_NAN); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_NEG_ZERO,
        "follows",
        "builtin::float reads neg-flip-zero at --Float of a zero but binary64's 0.0 (stated, domains.md:1554) and records it (OpenPoint::FLOAT_NEG_ZERO); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_NEG_INFINITY,
        "follows",
        "builtin::float reads neg-infinity at --Float of either infinity of binary32 and binary64, giving the infinity of the other sign, and records it (OpenPoint::FLOAT_NEG_INFINITY); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_NEG_NAN,
        "follows",
        "builtin::float reads neg-nan at --Float of a NaN of binary32 and binary64, giving the format's NaN, and records it (OpenPoint::FLOAT_NEG_NAN); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        FLOAT_ZERO_RESULT_SIGN,
        "follows",
        "builtin::float reads per-case's pick at a zero result of +Float and -Float over two finite operands of one format, binary32 or binary64, but binary64's 0.0 -Float 0.0 (stated, domains.md:1553): nan-and-negative-zero (-0) at a sum of two negative zeros, signed-limits (+0) elsewhere, and records it (float::binary_point, OpenPoint::FLOAT_ZERO_RESULT_SIGN); operands of two formats are marked float-destination instead",
    ),
    row(
        FLOAT_ZERO_DIVISOR,
        "follows",
        "builtin::float reads per-case's pick at /Float of a zero divisor, both operands of one format, binary32 or binary64: signed-limits (the infinity of the quotient's sign) at a finite nonzero or infinite dividend, nan-and-negative-zero (NaN) at a zero or NaN dividend, and records it (float::binary_point, OpenPoint::FLOAT_ZERO_DIVISOR); operands of two formats are marked float-destination instead",
    ),
    row(
        FLOAT_FLOOR_INFINITY,
        "follows",
        "builtin::float reads signed-limits at floorFloat of either infinity of binary32 and binary64, giving the infinity itself, and records it (OpenPoint::FLOAT_FLOOR_INFINITY); another format is the ArgumentOutOfRange refusal",
    ),
    row(
        "substr-start-after-end",
        "follows",
        "builtin::string reads empty-string at substrString with startIndex > endIndex, every such pair, gives \"\" and records it (OpenPoint::SUBSTR_START_AFTER_END, string::start_after_end)",
    ),
    row(
        "substr-empty-range-inside",
        "follows",
        "builtin::string reads empty-range at substrString of every empty range but those at 0 and the length of a non-empty string, inside the string, (0, 0) of \"\", below 0 or past the length, gives \"\" and records it (OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE, string::empty_range_inside)",
    ),
    row(
        "substr-end-past-length",
        "follows",
        "builtin::string reads characters-in-range at substrString with 0 <= startIndex < endIndex and endIndex past the length, gives the code points from startIndex to the end (\"\" at startIndex >= length) and records it (OpenPoint::SUBSTR_END_PAST_LENGTH, string::characters_in_range)",
    ),
    row(
        "substr-negative-start",
        "follows",
        "builtin::string reads characters-in-range at substrString with startIndex < 0 and startIndex < endIndex, gives the code points at the indices of [startIndex..endIndex) that exist and records it (OpenPoint::SUBSTR_NEGATIVE_START, string::characters_in_range)",
    ),
    row(
        "find-negative-index",
        "follows",
        "decided rest: at findString from a negative start a default-mode run takes krust's own pick from-start, search(S, N, 0), and records it by name (not decided), with search-at-length's pick occurs-at-length at the empty haystack and needle (OpenPoint::FIND_NEGATIVE_INDEX, string.rs:513-527 find, string::rest_at); a strict run stops there; work in no scope withholds, unevaluated; an Explore assignment of rest is recorded and computes nothing; findChar has no evaluator and reaches it through its domains.md equation",
    ),
    row(
        "count-empty-needle",
        "follows",
        "decided rest: at countAllOccurrences(S, \"\") of a value S a default-mode run takes krust's own pick description, n + 1, with search-at-length's pick occurs-at-length, and records both by name (not decided) (OpenPoint::COUNT_EMPTY_NEEDLE, string.rs:284-301 count_all_occurrences, string::empty_needle); a strict run stops there; work in no scope withholds, unevaluated, defined where its arguments are; at a symbolic S, and under an Explore assignment of rest, the rows' rest is recorded and nothing is computed",
    ),
    row(
        "replace-empty-needle",
        "refuses",
        "STRING.replace has no evaluator (builtin::evaluated NOT_EVALUATED): on values where no equation of the definition applies the step is the unsupported-hook refusal, naming this row; where domains.md's replace equations are loaded they run, and at the empty needle on a nonempty haystack at k >= 2 they give the equation mutant, unrecorded. replaceAll(S, \"\", R) has an evaluator: the policy picks rest there (no description states a value at the count, itself rest), and at values a default-mode run takes krust's own pick description-past-length, R before each code point and after the last, with count-empty-needle's description and search-at-length's occurs-at-length, records the three by name (not decided) and gives that string under the result bound (OpenPoint::REPLACE_EMPTY_NEEDLE, string.rs:307-320 replace_all, string::empty_needle); a strict run stops there; work in no scope withholds; at a symbolic S the three rows' rest is recorded and nothing is computed",
    ),
    row(
        "rfind-direction",
        "follows",
        "builtin::string reads at-or-before at rfindString wherever the last occurrence at or before the index and the last at or after it differ, past the length included, gives the former and records it (OpenPoint::RFIND_DIRECTION, string::directed), the empty needle below the length included (the index itself); where they agree, no reading; rfindChar reaches it through its domains.md equations",
    ),
    row(
        "search-at-length",
        "follows",
        "decided rest: at findString(S, \"\", n) and rfindString(S, \"\", I) at I >= n (with rfind-direction's at-or-before), and beside count-empty-needle and replace-empty-needle at countAllOccurrences and replaceAll at the empty needle, a default-mode run takes krust's own pick occurs-at-length, \"\" found at the length (n), records it by name (not decided) and gives what it gives (OpenPoint::SEARCH_AT_LENGTH, string.rs:529-549 find, string::rest_at, string::empty_needle); a strict run stops there; work in no scope withholds, unevaluated; an Explore assignment of rest is recorded and computes nothing; replaceFirst(\"\", \"\", R) and replace(\"\", \"\", R, K) reach it through findString(\"\", \"\", 0) in domains.md's equations",
    ),
    row(
        "rfind-below-zero",
        "follows",
        "decided rest: at rfindString from a negative start a default-mode run takes krust's own pick bound-at-or-before, -1 (no position at or before I < 0), and records it by name (not decided) (OpenPoint::RFIND_BELOW_ZERO, string.rs:502-512 find, string::rest_at); a strict run stops there; work in no scope withholds, unevaluated, its definedness unknown; an Explore assignment of rest is recorded and computes nothing; rfindChar reaches it through its domains.md equations",
    ),
    row(
        "float-infinity-token-order",
        "follows",
        "builtin::float compare reads ends at <Float, <=Float, >Float, >=Float and ==Float with an infinite operand and no NaN, but < and > of one token with itself, gives the extended order's truth and records it, and so at isNaN of the token (false) (OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, float::at_an_infinity_token, float::is_nan); a strict run stops there, work in no scope withholds; an infinity a hook computes is the same token and is read alike",
    ),
    row(
        "float-arith-mixed-formats",
        "weaker",
        "at operands of two formats an execution takes a value (some-value's answer) at +Float, -Float, *Float and /Float and marks the leaf ImplementationChosenValue of class float-destination (builtin::chosen_value, float::mixed_destination; float.rs:592-593), whose row chosen_row names is the pending row float-destination, not this one; every other route leaves the application unevaluated",
    ),
    row(
        "float-rem-quotient-tie",
        "weaker",
        "FLOAT.rem has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, which names float-rem-off-domain, not this row, so no value is taken at a tie",
    ),
    row(
        "float-isinfinite-at-infinity-tokens",
        "follows",
        "isInfinite has no hook: its equation's >Float and <Float at an infinity token are builtin::float compare's point, which reads ends of float-infinity-token-order, the coupled row whose readings these are, and records that row (OpenPoint::FLOAT_INFINITY_TOKEN_ORDER); a strict run stops there",
    ),
    row(
        "list-mint-variants-off-range",
        "weaker",
        "LIST.getMInt, LIST.updateMInt and LIST.sizeMInt have no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, naming no row, so no value is taken at the point",
    ),
    row(
        "memset-empty-off-range",
        "weaker",
        "BYTES.memset has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, which names memset-bounds, memset-value-range and bytes-negative-start, not this row, so no value is taken at the point",
    ),
    row(
        "memset-negative-count",
        "weaker",
        "BYTES.memset has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, which names memset-bounds, memset-value-range and bytes-negative-start, not this row, so no value is taken at a negative count",
    ),
    row(
        "memset-empty-value-range",
        "weaker",
        "BYTES.memset has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, which names memset-bounds, memset-value-range and bytes-negative-start, not this row, so no value is taken at the point",
    ),
    row(
        "string2float-off-syntax",
        "weaker",
        "STRING.string2float has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, naming no row, so no value is taken at any string",
    ),
    row(
        "overload-covered-arguments",
        "follows",
        "Matcher::resolve_overloads' lift to a common production and the overload lowering (Matcher::lower_normalized_overload_to_sort) take overload-equal through open_point::takes_overload_equations, recording it in a run's scope, and a strict run stops; BackendDefinition::load_readings records it at every definition where a constructor production overloads a constructor production, and the load's verdicts and data_heads lift and lower under it (open_point::OVERLOAD_COVERED_EQUAL; interim, ticket krust-load-claims-carry-readings)",
    ),
    row(
        "constructor-overloading-function",
        "follows",
        "the lift of a function's application to the constructor production overloading it, the lowering to it, and the root separation of a subject's application of the constructor take overload-equal through open_point::takes_overload_equations, recording it in a run's scope; a strict run stops and work outside a run withholds (OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION)",
    ),
    row(
        "overloading-constructor-in-left-side",
        "weaker",
        "the matcher never refutes a left side's application of a constructor production overloading a function against a term of another root (open_point::separates_overloading_constructor_pattern, Matcher::may_be_injected_from): the pair is left undecided and a run stops there, open(overloading-constructor-in-left-side), in every mode (a strict run stops first at another point the step rests on, if any: functional-attribute-meaning where the constructor has its one value from functional{}() alone), also at an even n, where the text states done0() through the overload axiom",
    ),
    row(
        "bytes-conversion-added-enum-constructor",
        "weaker",
        "builtin::bytes bytes_to_int and int_to_bytes read only BYTES' own Endianness and Signedness constructors (read_endianness, read_signedness; bytes.rs:927-959), so at a foreign value the application is NotApplicable and left unevaluated on every route, and Int2BytesNoLen, held only by BYTES' equations, is left as no equation fixes it",
    ),
    row(
        "floatformat-input-precision",
        "weaker",
        "STRING.floatFormat has no evaluator (builtin/evaluated.rs NOT_EVALUATED; string.rs's dispatch has no arm): on values the step is the unsupported-hook refusal, naming no row, so no digit count is taken at any format",
    ),
    row(
        "floatformat-exponent-digits",
        "weaker",
        "decided rest, and no value is taken: STRING.floatFormat has no evaluator (builtin/evaluated.rs NOT_EVALUATED), so on values the step is the unsupported-hook refusal, naming no row, rather than a recorded rest",
    ),
    row(
        "floatformat-negative-zero-sign",
        "weaker",
        "decided rest, and no value is taken: STRING.floatFormat has no evaluator (builtin/evaluated.rs NOT_EVALUATED), so on values the step is the unsupported-hook refusal, naming no row, rather than a recorded rest",
    ),
    row(
        "substitution-uncovered-argument",
        "weaker",
        "builtin::substitution subst_one computes only where the description covers the arguments: a third argument that is no KVar, or a subterm it cannot decide, is NotApplicable and left unevaluated on every route, recording no rest (substitution.rs:303-305, 232-236); substMany has no evaluator (NOT_EVALUATED), the unsupported-hook refusal naming no row",
    ),
    row(
        "recursive-alias-application",
        "weaker",
        "alias.rs measure_aliases refuses a definition with a recursive alias at load (DefinitionError::AliasCycle), the text undefined's reading rules valid with its theory unchanged: krust answers no such text, naming no row",
    ),
    row(
        "float-inexact-conversion",
        "follows",
        "nearest-even at every inexact conversion: roundFloat's round_to (an as-f32 cast), Int2Float's correctly rounded to_f32/to_f64 and a literal's correctly rounded str::parse (builtin/float.rs:628-642, 956-982; k-rust-domain float.rs parse_f32, parse_f64); no reading is recorded, ChosenClass::FloatRounding marking only Float2Int's tie (float-rounding)",
    ),
    row(
        "random-and-uuid-results",
        "weaker",
        "INT.rand, INT.srand and STRING.uuid have no evaluator (builtin/evaluated.rs NOT_EVALUATED): on values the step is the unsupported-hook refusal, naming no row, so no draw is taken",
    ),
    row(
        "rangemap-empty-range-element",
        "weaker",
        "no RANGEMAP hook has an evaluator (RANGEMAP is outside hook_table HOST_NAMESPACES): elementRng at an empty or reversed range is the unsupported-hook refusal, which names rangemap-off-domain and rangemap-improper-range, not this row",
    ),
    row(
        "rangemap-element-injective",
        "weaker",
        "injective{}() on r|-> is read by no algorithm (term.rs SymbolAttributes::head_role; injective-attribute-meaning's attribute-only), and r|-> is a hooked function no RANGEMAP evaluator serves, so no two applications are decomposed or refuted by their arguments: neither injective-word nor injective-gloss is taken",
    ),
    row(
        "rangemap-choice-key-or-range",
        "weaker",
        "no RANGEMAP hook has an evaluator (RANGEMAP is outside hook_table HOST_NAMESPACES): RANGEMAP.choice is the unsupported-hook refusal, which names rangemap-off-domain and rangemap-improper-range, not this row, so neither a key nor a range is taken",
    ),
    row(
        "rangemap-choice-empty",
        "weaker",
        "no RANGEMAP hook has an evaluator (RANGEMAP is outside hook_table HOST_NAMESPACES): RANGEMAP.choice of .RangeMap is the unsupported-hook refusal, which names rangemap-off-domain and rangemap-improper-range, not this row",
    ),
    row(
        "rangemap-contiguous-split-writing",
        "weaker",
        "no RANGEMAP hook has an evaluator (RANGEMAP is outside hook_table HOST_NAMESPACES): concatenation and size of range maps are the unsupported-hook refusal, which names rangemap-off-domain and rangemap-improper-range, not this row, so no writing is taken",
    ),
    row(
        "string2json-invalid-json",
        "weaker",
        "JSON is outside hook_table HOST_NAMESPACES and reserved (k-rust-hook-validate namespaces.rs), so String2JSON has no evaluator: on values the step is the unsupported-hook refusal, naming no row, so no value is taken at any string",
    ),
    row(
        "float-literal-forms",
        "weaker",
        "k-rust-domain float.rs is_float_syntax accepts the productions' forms (1e3 included) and refuses a sign before a bare point, +.5 and -.5, prose-form's value (InvalidFloatToken at a step, NotALiteral at load), naming no row: krust answers fewer literals than the policy, contradicting none",
    ),
    row(
        "float-inexact-arithmetic-rounding",
        "follows",
        "nearest-even at every inexact result of one format's +Float, -Float, *Float and /Float, native f32 and f64 arithmetic (builtin/float.rs:566-603); no reading is recorded; operands of two formats are marked float-destination",
    ),
    row(
        "float-min-value-off-domain",
        "follows",
        "builtin::float reads no-value at minValueFloat(1, 1) and records it (OpenPoint::FLOAT_MIN_VALUE_OFF_DOMAIN, float::minimum_value, absent_at_open_point); a strict run stops there",
    ),
    row(
        "atan2-argument-order",
        "weaker",
        "FLOAT.atan2 has no evaluator (builtin::evaluated NOT_EVALUATED): on values the step is the unsupported-hook refusal, naming no row, so no value is taken under either argument order",
    ),
    row(
        "bytes-mint-argument-signedness",
        "follows",
        "builtin::bytes get_mint, update_mint, substring_mint, replace_at_mint and pad_mint (bytes.rs:537-679) take their MInt arguments' integers from mint_integers (bytes.rs:479-515) and answer through the Int operations' own code (byte_at, updated, substring_of, replaced_at, padded); where some argument's top bit is 1 and the variant's agree check (the Int operation's domain checks at the unsigned and the signed integers and the Bytes lengths) finds the two answers differ, mint_integers reads unsigned and records it (OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, at_open_point) before the Int operation runs, and a strict run stops there; where both give no value, and at low-bit arguments, nothing is read",
    ),
    row(
        "decodebytes-ill-formed-input",
        "weaker",
        "builtin::bytes decode_bytes gives an undescribed bottom at whole code units its encoding does not decode (std::str::from_utf8, String::from_utf16, char::from_u32; bytes.rs:110-136); builtin::chosen_value classes it outside-domain (builtin.rs:788-796), so an execution takes no-value's answer and marks the leaf ImplementationChosenValue naming the pending row decode-bytes-undecodable (outside_domain_row), not this one; every other route withholds it",
    ),
    row(
        "decodebytes-partial-code-unit",
        "weaker",
        "builtin::bytes decode_utf16 and decode_utf32 give none at a nonempty remainder (bytes.rs:984-1023), and decode_bytes makes that an undecodable bottom (bytes.rs:110-136); builtin::chosen_value classes it outside-domain (builtin.rs:788-796), so an execution takes no-value's answer and marks the leaf ImplementationChosenValue naming the pending row decode-bytes-undecodable (outside_domain_row), not this one; every other route withholds it",
    ),
    row(
        "encodebytes-surrogate",
        "follows",
        "builtin::bytes encode_bytes reads its String through string::read_string, a UTF-8 text (bytes.rs:138-144, string.rs:891-898), which holds no surrogate, and chrChar makes none (at a surrogate's number it is the point chrchar-surrogate-number, string.rs:816-837 chr, no value in default mode, unevaluated elsewhere): an application at a String holding a surrogate is left unevaluated with its definedness condition on every route, which is rest's answer; no step reads the point, so nothing is recorded",
    ),
    row(
        "string-surrogate-code-points",
        "follows",
        "a String value is a Rust str, UTF-8 text of scalar values (string::read_string), so none holds a surrogate: a \\dv String whose literal escapes a surrogate is rejected as no String (k_rust_kore kore::string read_code_point, invalid Unicode scalar value), as is a K literal (outer::parser, names no Unicode scalar value), and no hook makes one (chrChar at a surrogate's number is the point chrchar-surrogate-number, no value in default mode and unevaluated elsewhere, string.rs chr; decodeBytes gives none at a lone surrogate unit, bytes.rs decode_bytes; Bytes2String gives U+0000..U+00FF); no answer rests on a surrogate character, so no reading is recorded",
    ),
    row(
        "chrchar-surrogate-number",
        "follows",
        "decided rest: at chrChar of 0xD800..0xDFFF a default-mode run takes krust's own pick no-value, records it by name (not decided) and gives \\bottom, Stated (OpenPoint::CHRCHAR_SURROGATE_NUMBER, string.rs:816-837 chr, open_point::chosen_or_picked); at a symbol declared total the declaration excludes no-value and the application is left unevaluated, defined, naming the point, krust's answer there, recorded as its pick unspecified (open_point::UNSPECIFIED, not decided; builtin::at_open_points); a strict run stops there; work in no scope withholds, unevaluated, naming the point; an Explore assignment keeps its reading (rest: recorded, unevaluated)",
    ),
    row(
        "constructor-cycle-through-injection",
        "weaker",
        "term::head::rigid_occurrence, occurs_rigidly and occurs_rigidly_below_k_sequence take an injection as no path of a cycle (head.rs:1146, :1186, :1117), so the unifier's bind keeps X = c(inj(X)) and X = inj(c(X)) as an equation (unification.rs:462-468) and the matcher's binding defers the pair to its caller (matching/mod.rs:3533-3536), in every reading mode, recording nothing: krust refutes no cycle through an injection, where injection-inclusion refutes those along written subsort pairs, so it answers fewer, contradicting none (ticket krust-injection-cycle-at-subsort-pairs, which folds into krust-constructor-attribute-sites)",
    ),
    row(
        "string-code-point-above-255",
        "follows",
        "decided rest: builtin::string above_255 (string.rs:824-846) reads OpenPoint::STRING_CODE_POINT_ABOVE_255 wherever a String involved holds a code point above U+00FF and the hook's answer differs under the mutant utf8-bytes (byte_spelling, string.rs:741): lengthString (:282), substrString at valid indices (:183-189), findString and rfindString where the directions agree (:538-541), ordChar of one such character (:1020), chrChar of a number above 255 that is no surrogate (:992), the six comparisons (:90-92), countAllOccurrences (:315-317) and replaceAll (:366-381); a default-mode run takes krust's own pick code-points (the text, haskell and krust columns' mutant), the code-point answer, records it by name (not decided) and gives it (open_point::chosen_or_picked), at a step and in the simplification of a run's start alike; a strict run stops there; work in no scope withholds, unevaluated; an Explore assignment of rest is recorded and computes nothing; the term layer (==K, matching, unification, apartness) still separates two String values whose byte spellings agree with no record, and rfindString where the directions differ stops at rfind-direction, not here",
    ),
    // The frontend rows, in FRONTEND_ROWS' order: the site is in crates/k-rust.
    row(
        LITERAL_EQUAL_PREC_REGEX,
        "weaker",
        "a program parse lexes the token as the literal by literal-first and records the reading on its answer, success or failure (k-rust inner::ProgramParser: ParsedProgram::readings, ProgramParseError::readings); the rule and configuration views, a literal at prec(0) beside the layout (Scanner::halt_at_layout) and the Bison exporter's halting rule still stop lexing at the token, citing kk:t434-literal-equal-prec-regex, and the CLI and the configuration assembler carry no record (ticket krust-frontend-reading-record; tests/frontend_registry_rows.rs)",
    ),
    row(
        LITERAL_TWO_TOKEN_PRODUCTIONS,
        "refuses",
        "refuses as kompile does; frontend's choice at a rest row: lexing stops at the token where the entry's readings part, the halt naming this row (k-rust inner/parser.rs two_precedences_halt_message), and a program parse where every reading parses alike (bar(abc) at the catalogue's text) parses with no reading recorded (tests/frontend_registry_rows.rs)",
    ),
    row(
        LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
        "refuses",
        "refuses as kompile does; frontend's choice at a rest row: lexing stops at the literal, the halt naming this row (k-rust inner/parser.rs two_precedences_halt_message; exp(abc) and foo(abc) at the catalogue's text; tests/frontend_registry_rows.rs)",
    ),
    row(
        LITERAL_OWN_PREC_BELOW_REGEX,
        "refuses",
        "refuses as kompile does; frontend's choice at a rest row: a program parse stops lexing at the token a regex of a higher precedence matches at its whole length, the halt naming this row (k-rust inner/parser.rs beside_regex_halt_message; kw(abc) and name(abc) at the catalogue's text; tests/frontend_registry_rows.rs)",
    ),
    row(
        LITERAL_OWN_PREC_IN_RULE_VIEW,
        "weaker",
        "a rule, context, claim or configuration stops lexing at the token with the t433 or t434 halt, citing the entry as unsettled with kk:t437-lexemes-in-rule-view as the view's basis, by kk:t435-literal-rule-view (k-rust inner/parser.rs beside_regex_halt_message); it records no rest",
    ),
    // The pending rows, in PENDING_ROWS' order.
    row(
        STRING_TO_INT_OFF_SYNTAX,
        "weaker",
        "an execution takes the evaluator's bottom (Undescribed) and marks it outside-domain naming this row; withheld on every other route",
    ),
    row(
        RADIX_CONVERSION_OFF_DOMAIN,
        "weaker",
        "an execution takes the evaluator's bottom (Undescribed) and marks it outside-domain naming this row; withheld on every other route",
    ),
    row(
        STRING_TO_TOKEN_NO_ELEMENT,
        "weaker",
        "an execution takes the evaluator's bottom (Undescribed) and marks it outside-domain naming this row; withheld elsewhere, and on every route at a total symbol",
    ),
    row(
        DECODE_BYTES_UNDECODABLE,
        "weaker",
        "an execution takes the evaluator's bottom (Undescribed) and marks it outside-domain naming this row; withheld on every other route",
    ),
    row(
        STRING_TO_BYTES_WIDE_CHAR,
        "weaker",
        "withheld on every route: left unevaluated, Unspecified (bytes.rs, string2bytes)",
    ),
    row(
        INT_TO_BYTES_NEGATIVE_LENGTH,
        "weaker",
        "withheld on every route: left unevaluated, Unspecified (bytes.rs, int2bytes)",
    ),
    row(
        FLOAT_ROOT_OFF_DOMAIN,
        "weaker",
        "marked outside-domain in an execution, naming this row (float::root_outside_domain, chosen_row); withheld on every other route",
    ),
    row(
        FLOAT_TO_INT_NON_FINITE,
        "follows",
        "decided rest at a total symbol: at Float2Int of NaN or an infinity a default-mode run leaves the application unevaluated, Unspecified naming OpenPoint::FLOAT_TO_INT_NON_FINITE, defined at a defined operand where the symbol is declared total: the integer the declaration gives and no reading names, krust's answer, recorded as its pick unspecified (open_point::UNSPECIFIED, not decided; float.rs:1198-1205 non_finite_to_int, open_point::chosen_or_picked, builtin::at_open_point); a strict run stops there; work in no scope withholds, unevaluated, naming the point; an Explore assignment keeps its reading (rest: recorded, unevaluated; no assignment takes the mutant no-value)",
    ),
    row(
        FLOAT_REM_OFF_DOMAIN,
        "refuses",
        "FLOAT.rem has no evaluator: on values the step is the unsupported-hook refusal, naming this row",
    ),
    row(
        LIST_FILL_NEGATIVE_LENGTH,
        "refuses",
        "LIST.fill has no evaluator: on values the step is the unsupported-hook refusal, naming this row",
    ),
    row(
        RANGEMAP_IMPROPER_RANGE,
        "refuses",
        "RANGEMAP has no evaluator: on values elementRng, updateRng, removeRng and removeAll are the unsupported-hook refusal, and every RANGEMAP refusal names this row",
    ),
    row(
        ECDSA_OFF_DOMAIN,
        "weaker",
        "the KRYPTO provider's outcome is served as outside-domain: marked in an execution naming this row (hook_table, chosen_row); withheld on every other route",
    ),
    row(
        BN128_OFF_DOMAIN,
        "weaker",
        "the KRYPTO provider's outcome is served as outside-domain: marked in an execution naming this row (hook_table, chosen_row); withheld on every other route",
    ),
    row(
        MINT_SORT_WITHOUT_WIDTH,
        "weaker",
        "withheld on every route: left unevaluated, Unspecified (mint.rs, no_width)",
    ),
    row(FLOAT_DESTINATION, "weaker", MARKED),
    row(NAN_SIGN, "weaker", MARKED),
    row(SIGNED_ZERO, "weaker", MARKED),
    row(FRESH_NAME, "weaker", MARKED),
    row(
        EFFECT_ORDER,
        "weaker",
        "an execution with a console attached performs the decided operator's effects in order and marks the leaf naming this row (simplify::note_effect_order, chosen_row)",
    ),
    row(
        FRESH_ASSOCIATION,
        "weaker",
        "an execution builds an association-open rule's candidate and marks the leaf naming this row (rewrite::apply::note_fresh_association, chosen_row)",
    ),
    row(FLOAT_ROUNDING, "weaker", MARKED),
];

/// A row where krust takes, silently, a reading other than the row's decided one, or
/// some reading of an undecided row: no disposition fits (`differs` is rejected), so the row
/// waits here, with the code behind the verdict, until krust's behaviour is changed to conform
/// to a ruling. This list never grows for new behaviour: an entry is added only to record
/// behaviour already on main that a row newly shared exposes, naming the branch that fixes it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BlockedRow {
    pub row: &'static str,
    /// What krust does instead, in one line, naming the code.
    pub problem: &'static str,
}

/// The rows no disposition fits yet ([`BlockedRow`]).
pub const BLOCKED: &[BlockedRow] = &[
    // Pre-existing behaviour found on main: the default was taken but recorded nowhere. Some
    // sites now read the row; the rest still take it silently. No count rests on it.
    BlockedRow {
        row: "constructor-term-value-count",
        problem: "one-value, unrecorded at several sites: both readings give a constructor term a value, so definedness rests on neither, and at most one value is one-value's alone at a constructor whose one-value sentence (F1) is not written, in a kompiled text kseq and dotk only (SymbolAttributes::one_value_rests_on_constructor_reading; at kseq and dotk, declared functional{}() too, functional-axiom is recorded beside it); read through SymbolAttributes::constructor_one_value_read (open_point::rests_on_constructor_one_value: default mode records it on the path, a strict scope stops at open(constructor-term-value-count), no scope withholds) by every SymbolAttributes::has_one_value(AtMost) caller, the matcher's bind of a variable twice to one such term, a rule's use of a variable bound to one more than once outside its left side (rewrite::apply), the functional-pattern test (recover::functional_pattern_node, which smt's term translation and congruence read), KEQUAL's true (builtin.rs evaluate_equality), and, through Term::at_most_one_element_read beside the hookless literal's sentence (b), a map or set key seen twice, shared by a concatenation, or replaced or removed in place (builtin/map.rs, builtin/set.rs; the evaluator wrapper names the unread point), and a collection placement binding one variable twice to one term (matching/collections.rs merge); also the simplifier's repeated-collection step (simplify.rs, at Term::repeated_collection_key; a strict run stops there), the unifier's bind X := t (unification.rs Unifier::bind; not read, the pair stays an equation), and the admission of a match target's set-variable equation t = v as holding at each element, which needs v at most one element and is decided outside a run, so withholds (definition.rs holds_at_each_element); the other hookless-keyed sites rest on sentence (a) or compare domain values only (deferred.rs, rewrite/step.rs clashes_at_every_instance, smt.rs's opaque-predicate scan), so no constructor reading is theirs; still unread: (iv) the collection hooks that decide by term identity over constructor-like elements, which concrete_set and the summaries admit with no hookless literal among them: SET.in, LIST.in and MAP.in_keys true, MAP.lookupOrDefault's bound value, SET.union and SET.intersection keeping a shared element, SET.inclusion and MAP.inclusion true, SET.list2set's dedup, MAP.difference (a shared key with equal values, and M -Map M), MAP.removeAll and MAP.updateAll at a shared key; each answer changes where the shared term denotes two elements, taken pointwise (MAP.lookup's does not: a mismatched pair has no value). No count rests on the row (ruling a8): krust's counts are of patterns, branches of the execution tree, not of elements; a linear step from pattern t gives exactly one successor pattern r-sigma under both readings; the dedup and leaf merge are idempotent ([[T]] union [[T]] = [[T]]); one-path and all-path proofs quantify per element of the start, and linear steps carry each element's choice independently. So rewrite::step rule_has_one_successor and SequentialDeterminism with proof.rs path_certifiable, rewrite::execute's single-successor continuation (depth, stops, passed_stops), RPC execute's single state, depth and next-states (k-rust rpc.rs), search retention and the --bound count, the StateSet leaf merge (rewrite::execute merge_final_leaves), ExplorationMerge, search's ExpandedStates::admit, the in-run and search dedup with solution dedup (k-rust backend/execution.rs), and krun's exit code and captured stdout of exactly one leaf read nothing of it; only an answer that counts elements (exactly one model) would, and krust gives none (ticket krust-ctor-value-count-load-reading)",
    },
    // The follows audit: the same defect at four more rows the table listed as follows, of
    // which functional-attribute-meaning is now recorded by the load and disposed follows.
    BlockedRow {
        row: "constructor-attribute-meaning",
        problem: "the default's no confusion, silent and in every reading mode, at the pairs a sentence equates: two free constructors' roots clash in term::head::compare_roots (RootComparison::Distinct) and one's applications decompose (SameApplication), which holds under every reading wherever no sentence of the theory equates their terms (kk:t396 reason (4); kseq and dotk in every kompiled text), so an ordinary clash rests on nothing; but krust reads a constructor{}() symbol c : S, S -> S with unit{}(e()) as HeadRole::FreeConstructor (definition.rs symbol_attributes: a declared unit states no algebraic axiom), and loads an executable equation headed by a free constructor (confluence P5 ConstructorHeaded), and at a pair such a unit law or equation equates stated-laws-only gives no no confusion, yet every separation and decomposition of c (matcher_root_policy, unification_root_policy, rewrite::step clashes_at_every_instance, simplify::decompose_free_application, Term::apart_with, predicate_truth, KEQUAL, the rule index, instance_normal) takes it with no record; no junk is read only from a written no-junk axiom (definition.rs FiniteConstructorDomain::complete), weaker than the default, and nothing rests on it; to be recorded by a per-symbol fact of the load that every such site reads (ticket krust-ctor-value-count-load-reading)",
    },
    BlockedRow {
        row: "start-counter",
        problem: "initializer-value, the default, but silent and in every reading mode: krun starts a run from a program at its admitted start (k-rust kompile::initial_configuration, KompiledStart::admit), whose <generatedCounter> content initGeneratedCounterCell's equation states and which notes initializer-value on the AdmittedStart, but no run's readings carry it; kink, krs-exec, krust fuzz and the napi binding start at the assembled LblinitGeneratedTopCell(..) application, which the backend evaluates by the same equations, and no open point records it there either, so a strict run does not stop where its end depends on the counter; the fix is not a per-definition load reading (krust-ctor-value-count-load-reading's) but a reading recorded on every run from such a start (ticket krust-start-counter-reading)",
    },
    // KK-REG releases 1-3 and 5: rows newly shared that expose behaviour already on main, a
    // reading taken silently, in the registry's order.
    BlockedRow {
        row: "float-zero-literal-sign",
        problem: "written-sign, the default, read and recorded at the FLOAT hooks (builtin::float float_sign, at_zero_operand_signs and negation_or_absolute_value read OpenPoint::FLOAT_ZERO_LITERAL_SIGN at signFloat of a zero token and at a result whose datum rests on a zero operand's sign; a strict run stops there), and in the term layer through head::ReadingPair::FloatZeroSigns (apartness, ==K, the matcher, the unifier, the rule index, rewrite::step's clash walk, predicate_truth, map and set keys: ceil_free, the definedness walk, the map and set hooks' absence check, simplify's set membership, deferred's distinct literals, the matcher's key absence), but still silent at sites that separate two different keys or bindings by their texts without that route: the collection solver's two bindings of one variable (matching/collections.rs, which asks only hookless::decides_symbolically), SET.difference (builtin/set.rs difference, guarded for hookless keys alone), and the SMT translation of Float equalities (smt.rs, not audited for zero pairs); and the canonicalizer writes every zero literal of one sign as one token (k-rust-domain float canonical_float_text), identifying -0.0 with a hook's negative zero (ticket krust-float-zero-literal-sign)",
    },
    BlockedRow {
        row: "bytes-string-char-map",
        problem: "latin1, the default, but silent and in every reading mode: Bytes2String maps each byte to the code point of its value (builtin/bytes.rs:970-972 decode_8_bit, char::from(byte)) and String2Bytes each code point at most 255 to its byte (bytes.rs:88-97), and no open point records it (ticket krust-bytes-latin1-map)",
    },
    BlockedRow {
        row: "hookless-token-beyond-regex",
        problem: "element, the default, but silent and in every reading mode, in the frontend: the row is K level only (kk:t443 (6)), and k-rust's rule parser lowers #token(t, S) to the token of S whose text is t at every text, one no production of S parses included (inner/parser.rs, InternalLabel::KToken), with no record; the backend holds no token regex, and what the written \\dv denotes there is hookless-token-literal's, which crate::hookless reads and records at every site (ticket krust-hookless-dv-reading)",
    },
    BlockedRow {
        row: "bytes-pad-added-length",
        problem: "fewest, the default, but silent and in every reading mode: builtin::bytes pad and padded (which the MInt pads share) return the input where the length is at most its own and otherwise add the missing bytes only (bytes.rs:399-455), and no open point records it (ticket krust-bytes-pad-fewest)",
    },
    // KK-REG releases 6, 7 and 8: the same, exposed by rows newly shared.
    BlockedRow {
        row: "substitution-variable-position",
        problem: "variable-last, the default, but silent and in every reading mode: builtin::substitution subst_one reads substOne(body, replacement, variable), the KVar the argument after the slash (substitution.rs:299-305), and no open point records it (ticket krust-substitution-variable-position)",
    },
    BlockedRow {
        row: "claim-without-path-attribute",
        problem: "claim-all-path, the default, but silent: with no one-path or all-path attribute a claim takes the module's, else the default_claims_to_all_path option, true for kprove and --for-proving, and is written weakAlwaysFinally (k-rust kompile/module_to_kore.rs:919-922), and no reading is recorded (ticket krust-claim-without-path-attribute)",
    },
    BlockedRow {
        row: "claim-unmentioned-counter",
        problem: "counter-any, the default, but silent: a claim that does not mention the generated counter gets <generatedCounter> _GenN => ?_GenM, an existential on the right side (k-rust kompile/passes/resolve_fresh_constants.rs:385-395), and no reading is recorded (ticket krust-claim-unmentioned-counter)",
    },
    // A rewrite rule's requires reads the two rows and records them (rule::RequiresReads,
    // rewrite::apply requires_reading_answer); the rows stay here for the other slots.
    BlockedRow {
        row: "requires-of-several-values-or",
        problem: "can-evaluate-to-true, the default, but silent at an equation's requires (rule.rs internalize_requires) and a claim's (ConditionSlot::First): PredicateReading::Slot reads \\equals(P, true), P a connective over terms that may denote several values, as P, and no open point records it there; a rewrite rule's requires records it (rule::RequiresReads, OpenPoint::REQUIRES_OF_SEVERAL_VALUES_OR) (ticket krust-equation-requires-readings)",
    },
    BlockedRow {
        row: "requires-predicate-at-bool",
        problem: "can-evaluate-to-true, the default, but silent at an equation's requires (rule.rs internalize_requires) and a claim's (ConditionSlot::First): PredicateReading::Slot reads \\equals(P, true), P a predicate at Bool, as P, and no open point records it there; a rewrite rule's requires records it (rule::RequiresReads, OpenPoint::REQUIRES_PREDICATE_AT_BOOL) (ticket krust-equation-requires-readings)",
    },
    BlockedRow {
        row: "float-literal-above-range",
        problem: "overflow-to-infinity, a value where the default is rest, silent and in every reading mode: k-rust-domain float.rs parse_f32 and parse_f64 read a decimal above the format's range by str::parse, which gives the infinity of its sign, and no open point records it (ticket krust-float-literal-above-range)",
    },
    // KK-REG release 12: the same, exposed by a row newly shared.
    BlockedRow {
        row: "constructor-terms-finite",
        problem: "generated, the default, but silent and in every reading mode: the unifier's bind and the matcher's binding refute X = c(..X..) at a free constructor (unification.rs:460 and matching/mod.rs:3529, term::head::rigid_occurrence, VariableRecursion(RigidCycle)), and no open point records it; a claim's guard \\equals(Y, s(Y)) is kept rather than refuted, which is only weaker (ticket krust-constructor-attribute-sites, which records t710's reading at the occurs-check sites)",
    },
];

/// The disposition krust states at `row`, if the table has one.
pub fn disposition(row: &str) -> Option<&'static RowDisposition> {
    DISPOSITIONS.iter().find(|entry| entry.row == row)
}

/// What is wrong with a disposition table against a row set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DispositionProblem {
    /// A row of the set with no disposition.
    Missing(String),
    /// A disposition naming no row of the set.
    UnknownRow(String),
    /// A row with two or more dispositions.
    Duplicate(String),
    /// A disposition whose token is `differs`.
    Differs(String),
    /// A disposition whose token is none of the four.
    UnknownToken { row: String, token: String },
    /// A disposition whose reason is empty or longer than one line.
    Reason(String),
    /// A `refuses` row that no refusal names: no hook's ([`refusal_rows`]), no load refusal's
    /// and no frontend lexing halt's.
    RefusalNamesNoRow(String),
}

/// The problems of `table` against the row set `rows`: every row of `rows` has exactly one
/// disposition, every disposition names a row of `rows`, its token is one of `follows`,
/// `refuses`, `weaker`, `n/a` (never `differs`), its reason is one non-empty line, and a
/// `refuses` row is named by some refusal: a hook's ([`refusal_rows`]), a load refusal's or a
/// frontend lexing halt's.
///
/// A row of `blocked` stands in for a disposition: it counts as the row's one entry, must name a
/// row of `rows`, and must state its problem in one line.
pub fn disposition_problems(
    rows: &[&str],
    table: &[RowDisposition],
    blocked: &[BlockedRow],
) -> Vec<DispositionProblem> {
    let mut problems = Vec::new();
    for row in rows {
        let entries = table.iter().filter(|entry| entry.row == *row).count()
            + blocked.iter().filter(|entry| entry.row == *row).count();
        match entries {
            0 => problems.push(DispositionProblem::Missing((*row).to_owned())),
            1 => {}
            _ => problems.push(DispositionProblem::Duplicate((*row).to_owned())),
        }
    }
    for entry in blocked {
        if !rows.contains(&entry.row) {
            problems.push(DispositionProblem::UnknownRow(entry.row.to_owned()));
        }
        if entry.problem.trim().is_empty() || entry.problem.contains('\n') {
            problems.push(DispositionProblem::Reason(entry.row.to_owned()));
        }
    }
    for entry in table {
        if !rows.contains(&entry.row) {
            problems.push(DispositionProblem::UnknownRow(entry.row.to_owned()));
        }
        match Disposition::parse(entry.krust) {
            Ok(Disposition::Refuses)
                if !REFUSALS.iter().any(|(_, named)| named.contains(&entry.row))
                    && !LOAD_REFUSALS.contains(&entry.row)
                    && !FRONTEND_REFUSALS.contains(&entry.row) =>
            {
                problems.push(DispositionProblem::RefusalNamesNoRow(entry.row.to_owned()));
            }
            Ok(_) => {}
            Err(DispositionTokenError::Differs) => {
                problems.push(DispositionProblem::Differs(entry.row.to_owned()));
            }
            Err(DispositionTokenError::Unknown(token)) => {
                problems.push(DispositionProblem::UnknownToken {
                    row: entry.row.to_owned(),
                    token,
                });
            }
        }
        if entry.reason.trim().is_empty() || entry.reason.contains('\n') {
            problems.push(DispositionProblem::Reason(entry.row.to_owned()));
        }
    }
    problems
}

/// The row a recorded implementation-chosen value of class `class` at `hook` names: a class
/// names its own row, except `order` and `item` (collection-member-order), `letter-case`
/// (base2string-letter-case) and `outside-domain`, whose row is the hook's. `None` for an `outside-domain` value of a hook the shared set has no
/// row for: a hook a definition's own table serves outside krust's default table.
pub fn chosen_row(hook: &str, class: ChosenClass) -> Option<&'static str> {
    Some(match class {
        ChosenClass::Order | ChosenClass::Item => "collection-member-order",
        ChosenClass::FloatDestination => FLOAT_DESTINATION,
        ChosenClass::NanSign => NAN_SIGN,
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
/// application of a `RANGEMAP` hook, and which one a step refuses first depends on the value's
/// shape (`rangeLookup(.RangeMap, K)` is refused at `RANGEMAP.unit`), so every `RANGEMAP`
/// refusal names both of the namespace's rows.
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
    (
        "RANGEMAP.",
        &["rangemap-off-domain", RANGEMAP_IMPROPER_RANGE],
    ),
];

/// The registry row of an equation whose marks state `owise` beside another number.
pub const EQUATION_OWISE_BESIDE_PRIORITY: &str = "equation-owise-beside-priority";

/// The registry row of an axiom whose priority attribute states no decimal numeral of digits
/// only.
pub const PRIORITY_NOT_A_NUMERAL: &str = "priority-not-a-numeral";

/// The rows a load refusal names, outside the hooks: an axiom whose priority attribute states no
/// decimal numeral of digits only is refused at load naming [`PRIORITY_NOT_A_NUMERAL`]
/// (`rule::AxiomError::PriorityNotANumeral`).
const LOAD_REFUSALS: &[&str] = &[PRIORITY_NOT_A_NUMERAL];

/// The frontend rows a lexing halt of krust's K frontend names (k-rust `inner::HaltReason`):
/// rows decided `rest` where the frontend's choice is to refuse, halting at the token, its
/// headline naming the row.
const FRONTEND_REFUSALS: &[&str] = &[
    LITERAL_TWO_TOKEN_PRODUCTIONS,
    LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
    LITERAL_OWN_PREC_BELOW_REGEX,
];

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
/// Each line must have three fields, its parameter must be a registry row ([`PARAMETERS`]; a
/// pending row is none, since it has no readings yet) and its reading one that row records
/// ([`Parameter::records`]: one of its entry's readings, or `rest` on a departure row), or one
/// krust picks for itself at a row decided `rest` ([`Parameter::krust_pick`], `unspecified`
/// included). Empty lines are allowed; nothing else.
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

    fn rows() -> Vec<&'static str> {
        known_rows().collect()
    }

    #[test]
    fn the_table_states_a_disposition_at_every_known_row_and_no_other() {
        assert_eq!(
            disposition_problems(&rows(), DISPOSITIONS, BLOCKED),
            Vec::new()
        );
    }

    /// Each mutant of the table fails for its own cause; the real table is the contrast above.
    #[test]
    fn a_missing_unknown_or_differing_disposition_is_a_problem_naming_its_cause() {
        let known = rows();
        let without: Vec<RowDisposition> = DISPOSITIONS
            .iter()
            .copied()
            .filter(|entry| entry.row != NAN_SIGN)
            .collect();
        assert_eq!(
            disposition_problems(&known, &without, BLOCKED),
            vec![DispositionProblem::Missing(NAN_SIGN.to_owned())]
        );

        let mut unknown = DISPOSITIONS.to_vec();
        unknown.push(row("no-such-row", "follows", "a reason"));
        assert_eq!(
            disposition_problems(&known, &unknown, BLOCKED),
            vec![DispositionProblem::UnknownRow("no-such-row".to_owned())]
        );

        let differs: Vec<RowDisposition> = DISPOSITIONS
            .iter()
            .map(|entry| {
                if entry.row == NAN_SIGN {
                    row(NAN_SIGN, "differs", entry.reason)
                } else {
                    *entry
                }
            })
            .collect();
        assert_eq!(
            disposition_problems(&known, &differs, BLOCKED),
            vec![DispositionProblem::Differs(NAN_SIGN.to_owned())]
        );

        let unread: Vec<RowDisposition> = DISPOSITIONS
            .iter()
            .map(|entry| {
                if entry.row == NAN_SIGN {
                    row(NAN_SIGN, "refuses", entry.reason)
                } else {
                    *entry
                }
            })
            .collect();
        assert_eq!(
            disposition_problems(&known, &unread, BLOCKED),
            vec![DispositionProblem::RefusalNamesNoRow(NAN_SIGN.to_owned())]
        );

        // A blocked row stands in for its disposition: without it the row is missing, and
        // beside a disposition it is a duplicate.
        let blocked = BLOCKED[0].row;
        assert_eq!(
            disposition_problems(&known, DISPOSITIONS, &BLOCKED[1..]),
            vec![DispositionProblem::Missing(blocked.to_owned())]
        );
        let mut both = DISPOSITIONS.to_vec();
        both.push(row(blocked, "follows", "a reason"));
        assert_eq!(
            disposition_problems(&known, &both, BLOCKED),
            vec![DispositionProblem::Duplicate(blocked.to_owned())]
        );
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
            // names the row; `letter-case`'s row is the registry's base2string-letter-case.
            if !matches!(
                class,
                ChosenClass::Order | ChosenClass::Item | ChosenClass::LetterCase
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
        // site classifies these hooks outside-domain, and nan-sign and signed-zero name their
        // own rows at every hook.
        for hook in ["FLOAT.abs", "FLOAT.neg", "FLOAT.floor", "FLOAT.div"] {
            assert_eq!(chosen_row(hook, ChosenClass::OutsideDomain), None, "{hook}");
        }
        for hook in ["FLOAT.abs", "FLOAT.neg"] {
            assert_eq!(
                chosen_row(hook, ChosenClass::NanSign),
                Some(NAN_SIGN),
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
        for hook in ["RANGEMAP.unit", "RANGEMAP.elementRng", "RANGEMAP.lookup"] {
            assert_eq!(
                refusal_rows(hook),
                &["rangemap-off-domain", RANGEMAP_IMPROPER_RANGE],
                "{hook}"
            );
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
            readings_tsv_problems("x\tnan-sign\tsome-value\n"),
            vec!["line 1: nan-sign is a pending row, which no run reads".to_owned()]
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
