//! Well-known KORE identities the frontend emits and the backend reads.
//!
//! Spellings live here once; every crate compares through the predicates below.
//! Nothing is interned: the enums are the vocabulary, the representations keep their strings.
//! The identifier prefixes (`Sort`, `Lbl`, `Var`) are not here: only the frontend applies and
//! strips them, so they live with its encoder.

use crate::kore::ast::{Attributes, Pattern, Sort, Symbol};

/// Symbols emitted with fixed KORE spellings and shared across frontend and backend code.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum WellKnownSymbol {
    /// `inj{From, To}(From) : To [sortInjection{}()]`, the prelude's polymorphic injection.
    Inj,
    /// `kseq{}(KItem, K) : K`, the K-sequence cons.
    KSeq,
    /// `dotk{}() : K`, the empty K sequence.
    DotK,
    /// `append{}(K, K) : K`.
    Append,
    /// `rawTerm{}(KItem)`, the LLVM backend's wrapper around a top-level injected term.
    RawTerm,
    /// `Lbl'-LT-'k'-GT-'{}(K) : KCell`, the generated computation cell.
    KCell,
}

impl WellKnownSymbol {
    pub const ALL: [Self; 6] = [
        Self::Inj,
        Self::KSeq,
        Self::DotK,
        Self::Append,
        Self::RawTerm,
        Self::KCell,
    ];

    /// The KORE symbol name.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inj => "inj",
            Self::KSeq => "kseq",
            Self::DotK => "dotk",
            Self::Append => "append",
            Self::RawTerm => "rawTerm",
            Self::KCell => "Lbl'-LT-'k'-GT-'",
        }
    }
}

/// Sorts of the KORE prelude and of the generated configuration that two crates test for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BuiltinSort {
    K,
    KItem,
    Bool,
    Int,
    String,
    Bytes,
    Float,
    Map,
    Set,
    List,
    KConfigVar,
    GeneratedTopCell,
    GeneratedCounterCell,
}

impl BuiltinSort {
    pub const ALL: [Self; 13] = [
        Self::K,
        Self::KItem,
        Self::Bool,
        Self::Int,
        Self::String,
        Self::Bytes,
        Self::Float,
        Self::Map,
        Self::Set,
        Self::List,
        Self::KConfigVar,
        Self::GeneratedTopCell,
        Self::GeneratedCounterCell,
    ];

    /// The KORE spelling (`"SortK"`, `"SortKItem"`, …).
    pub const fn kore_name(self) -> &'static str {
        match self {
            Self::K => "SortK",
            Self::KItem => "SortKItem",
            Self::Bool => "SortBool",
            Self::Int => "SortInt",
            Self::String => "SortString",
            Self::Bytes => "SortBytes",
            Self::Float => "SortFloat",
            Self::Map => "SortMap",
            Self::Set => "SortSet",
            Self::List => "SortList",
            Self::KConfigVar => "SortKConfigVar",
            Self::GeneratedTopCell => "SortGeneratedTopCell",
            Self::GeneratedCounterCell => "SortGeneratedCounterCell",
        }
    }

    /// The K spelling (`"K"`, `"KItem"`, …); `kore_name` is `"Sort"` followed by it for every
    /// variant.
    pub const fn k_name(self) -> &'static str {
        match self {
            Self::K => "K",
            Self::KItem => "KItem",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::String => "String",
            Self::Bytes => "Bytes",
            Self::Float => "Float",
            Self::Map => "Map",
            Self::Set => "Set",
            Self::List => "List",
            Self::KConfigVar => "KConfigVar",
            Self::GeneratedTopCell => "GeneratedTopCell",
            Self::GeneratedCounterCell => "GeneratedCounterCell",
        }
    }
}

/// The KORE head of K's one parametric builtin sort, `MInt{W}`: `SortMInt{Sort<W>{}}`, whose one
/// argument names the width. It is not a [`BuiltinSort`], whose sorts are nullary.
pub const MINT_SORT: &str = "SortMInt";

/// Attribute symbols the frontend emits into `definition.kore` and the backend reads.
///
/// `as_str` is the KORE identifier as written, including K's identifier encoding of
/// keywords and punctuation (`alias'Kywd'`, `symbol'Kywd'`, `UNIQUE'Unds'ID`,
/// `org'Stop'kframework'Stop'attributes'Stop'Source`; `-` is an identifier character and
/// stays); the K key each one comes from is the frontend's business
/// (`k_rust::definition::AttributeKey`).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum KoreAttribute {
    // The emitted K keys, in the order of the frontend's key table.
    Label,
    Concrete,
    Symbolic,
    Token,
    Hook,
    Comm,
    Priority,
    Circularity,
    Trusted,
    Depends,
    Cool,
    NonExecutable,
    Owise,
    PreservesDefinedness,
    SmtLemma,
    Anywhere,
    Simplification,
    Syntactic,
    Colors,
    Element,
    Format,
    Klabel,
    Smtlib,
    SmtHook,
    Unit,
    Update,
    Symbol,
    Alias,
    AliasRec,
    Assoc,
    Binder,
    Bracket,
    Cell,
    Constructor,
    Deprecated,
    FreshGenerator,
    Function,
    Functional,
    Idem,
    Impure,
    Injective,
    Macro,
    MacroRec,
    Memo,
    NoEvaluators,
    Total,
    Concat,
    CoolLike,
    HasDomainValues,
    Nat,
    Priorities,
    Source,
    Location,
    SymbolOverload,
    Terminals,
    UniqueId,
    // Markers the emitter or the prelude writes that are not K keys of a sentence.
    /// An irreducible application of this value production is a value of its sort.
    /// This refines `function` without asserting totality or freeness.
    ValueProduction,
    SortInjection,
    Subsort,
    TopCellInitializer,
    /// The spelling of `symbol-overload` in older generated definitions; the backend reads
    /// it beside `SymbolOverload`, the emitter never writes it.
    Overload,
    /// On a claim: the readings of KCore's open parameters (`kcore/open-points.toml`) the
    /// frontend took in writing the claim's KORE, at points of the K text the KORE no longer
    /// shows (the modality of a claim with no path attribute, the right side's generated counter
    /// a claim does not mention). String arguments in pairs, each a parameter's registry name
    /// followed by the reading. What the claim states rests on them, so its proof does.
    ClaimReadings,
    /// On an axiom (a rewrite rule or an equation): the readings of KCore's open parameters
    /// (`kcore/open-points.toml`) the axiom rests on at points of the K text its KORE no longer
    /// shows (a `#token` of a hookless sort whose text no token production of the sort matches,
    /// `hookless-token-beyond-regex`). String arguments in pairs, each a parameter's registry
    /// name followed by the reading. The axiom states what the K text states under them only,
    /// so each step or application by it rests on them.
    AxiomReadings,
}

impl KoreAttribute {
    pub const ALL: [Self; 63] = [
        Self::Label,
        Self::Concrete,
        Self::Symbolic,
        Self::Token,
        Self::Hook,
        Self::Comm,
        Self::Priority,
        Self::Circularity,
        Self::Trusted,
        Self::Depends,
        Self::Cool,
        Self::NonExecutable,
        Self::Owise,
        Self::PreservesDefinedness,
        Self::SmtLemma,
        Self::Anywhere,
        Self::Simplification,
        Self::Syntactic,
        Self::Colors,
        Self::Element,
        Self::Format,
        Self::Klabel,
        Self::Smtlib,
        Self::SmtHook,
        Self::Unit,
        Self::Update,
        Self::Symbol,
        Self::Alias,
        Self::AliasRec,
        Self::Assoc,
        Self::Binder,
        Self::Bracket,
        Self::Cell,
        Self::Constructor,
        Self::Deprecated,
        Self::FreshGenerator,
        Self::Function,
        Self::Functional,
        Self::Idem,
        Self::Impure,
        Self::Injective,
        Self::Macro,
        Self::MacroRec,
        Self::Memo,
        Self::NoEvaluators,
        Self::Total,
        Self::Concat,
        Self::CoolLike,
        Self::HasDomainValues,
        Self::Nat,
        Self::Priorities,
        Self::Source,
        Self::Location,
        Self::SymbolOverload,
        Self::Terminals,
        Self::UniqueId,
        Self::ValueProduction,
        Self::SortInjection,
        Self::Subsort,
        Self::TopCellInitializer,
        Self::Overload,
        Self::ClaimReadings,
        Self::AxiomReadings,
    ];

    /// The variants no K attribute key produces: the six markers the emitter or the prelude
    /// writes by hand, and the legacy `overload` the backend only reads.
    pub const WITHOUT_KEY: [Self; 7] = [
        Self::ValueProduction,
        Self::SortInjection,
        Self::Subsort,
        Self::TopCellInitializer,
        Self::Overload,
        Self::ClaimReadings,
        Self::AxiomReadings,
    ];

    /// The KORE identifier as written in `definition.kore`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Label => "label",
            Self::Concrete => "concrete",
            Self::Symbolic => "symbolic",
            Self::Token => "token",
            Self::Hook => "hook",
            Self::Comm => "comm",
            Self::Priority => "priority",
            Self::Circularity => "circularity",
            Self::Trusted => "trusted",
            Self::Depends => "depends",
            Self::Cool => "cool",
            Self::NonExecutable => "non-executable",
            Self::Owise => "owise",
            Self::PreservesDefinedness => "preserves-definedness",
            Self::SmtLemma => "smt-lemma",
            Self::Anywhere => "anywhere",
            Self::Simplification => "simplification",
            Self::Syntactic => "syntactic",
            Self::Colors => "colors",
            Self::Element => "element",
            Self::Format => "format",
            Self::Klabel => "klabel",
            Self::Smtlib => "smtlib",
            Self::SmtHook => "smt-hook",
            Self::Unit => "unit",
            Self::Update => "update",
            Self::Symbol => "symbol'Kywd'",
            Self::Alias => "alias'Kywd'",
            Self::AliasRec => "alias-rec",
            Self::Assoc => "assoc",
            Self::Binder => "binder",
            Self::Bracket => "bracket",
            Self::Cell => "cell",
            Self::Constructor => "constructor",
            Self::Deprecated => "deprecated",
            Self::FreshGenerator => "freshGenerator",
            Self::Function => "function",
            Self::Functional => "functional",
            Self::Idem => "idem",
            Self::Impure => "impure",
            Self::Injective => "injective",
            Self::Macro => "macro",
            Self::MacroRec => "macro-rec",
            Self::Memo => "memo",
            Self::NoEvaluators => "no-evaluators",
            Self::Total => "total",
            Self::Concat => "concat",
            Self::CoolLike => "cool-like",
            Self::HasDomainValues => "hasDomainValues",
            Self::Nat => "nat",
            Self::Priorities => "priorities",
            Self::Source => "org'Stop'kframework'Stop'attributes'Stop'Source",
            Self::Location => "org'Stop'kframework'Stop'attributes'Stop'Location",
            Self::SymbolOverload => "symbol-overload",
            Self::Terminals => "terminals",
            Self::UniqueId => "UNIQUE'Unds'ID",
            Self::ValueProduction => "value-production",
            Self::SortInjection => "sortInjection",
            Self::Subsort => "subsort",
            Self::TopCellInitializer => "topCellInitializer",
            Self::Overload => "overload",
            Self::ClaimReadings => "kRustClaimReadings",
            Self::AxiomReadings => "kRustAxiomReadings",
        }
    }
}

/// The rank of a rule whose `priority` or `simplification` attribute names none.
pub const DEFAULT_RULE_PRIORITY: u64 = 50;

/// The rank of an `owise` rule: K's text gives `owise` the number 200
/// (kk:t02-step-successors [ruling.kore] (1); user_manual.md 1739-1741).
///
/// A rule applies only where no rule of its group with a smaller rank does, and rules of one
/// rank are alternatives of each other; so an `owise` rule yields to every rule of a smaller
/// number and ties with one of 200.
pub const OWISE_RULE_PRIORITY: u64 = 200;

/// The largest rank a rule may have: 2^53 - 1, the largest integer every consumer of the wire
/// represents exactly, the binding's JavaScript `number` included (`Number.MAX_SAFE_INTEGER`).
/// A larger number is valid KORE whose rank the wire would not carry exactly, so the backend
/// does not run it (ticket krust-priority-numbers).
pub const MAX_RULE_PRIORITY: u64 = (1 << 53) - 1;

/// The rank a `priority` or `simplification` attribute's string names: the default for the empty
/// string, otherwise a decimal numeral of digits only, read as a natural number no larger than
/// [`MAX_RULE_PRIORITY`]. `None` for every other string.
///
/// A priority ranks the rules of a group: a rule applies only where no rule of a smaller rank
/// does. The empty string reads as the default for a `simplification` attribute only: a
/// `priority` that states no decimal numeral of digits only, the empty string included, is the
/// registry row priority-not-a-numeral, whose policy the frontend and the backend apply before
/// this function reads a priority (`k_rust_backend::open_point::priority_numeral_digits`): a
/// sign and digits naming a non-negative integer (`"+5"`, `"-0"`) reach it as their digits, and
/// every other such string is refused at the sentence and at load. This function itself reads
/// no sign, since a `simplification` string is no point of that row.
/// The frontend refuses at the sentence every other value this function does not read.
pub fn rule_priority(value: &str) -> Option<u64> {
    if value.is_empty() {
        Some(DEFAULT_RULE_PRIORITY)
    } else if value.bytes().all(|byte| byte.is_ascii_digit()) {
        value.parse().ok().filter(|&rank| rank <= MAX_RULE_PRIORITY)
    } else {
        None
    }
}

/// One attribute's arguments failed the shape the reader expects.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MalformedAttribute {
    pub attribute: KoreAttribute,
    /// `"one string"` or `"one nullary symbol"`.
    pub expected: &'static str,
}

impl Symbol {
    /// True when the symbol's name is the well-known symbol's spelling.
    pub fn is(&self, symbol: WellKnownSymbol) -> bool {
        self.name == symbol.as_str()
    }
}

impl Sort {
    /// True for the nullary application of the builtin's KORE name.
    pub fn is_builtin(&self, sort: BuiltinSort) -> bool {
        matches!(
            self,
            Self::Application { name, arguments }
                if arguments.is_empty() && name == sort.kore_name()
        )
    }

    /// The nullary application of the builtin's KORE name.
    pub fn builtin(sort: BuiltinSort) -> Self {
        Self::Application {
            name: sort.kore_name().to_owned(),
            arguments: Vec::new(),
        }
    }
}

impl Attributes {
    /// The symbol and arguments of the first application of `attribute`, whatever its
    /// arguments and sort parameters (`subsort{Sub, Sup}()` carries its payload in the sort
    /// parameters).
    pub fn application(&self, attribute: KoreAttribute) -> Option<(&Symbol, &[Pattern])> {
        self.0.iter().find_map(|pattern| match pattern {
            Pattern::Application { symbol, arguments } if symbol.name == attribute.as_str() => {
                Some((symbol, arguments.as_slice()))
            }
            _ => None,
        })
    }

    /// True when some application of `attribute` is present; arguments are ignored.
    pub fn has(&self, attribute: KoreAttribute) -> bool {
        self.application(attribute).is_some()
    }

    /// The arguments of the first application of `attribute`.
    pub fn arguments(&self, attribute: KoreAttribute) -> Option<&[Pattern]> {
        self.application(attribute).map(|(_, arguments)| arguments)
    }

    /// `[String(s)]` → `Some(s)`; absent → `None`; any other shape → error.
    pub fn string(&self, attribute: KoreAttribute) -> Result<Option<&str>, MalformedAttribute> {
        match self.arguments(attribute) {
            None => Ok(None),
            Some([Pattern::String(value)]) => {
                value.as_utf8().map(Some).map_err(|_| MalformedAttribute {
                    attribute,
                    expected: "one UTF-8 string",
                })
            }
            Some(_) => Err(MalformedAttribute {
                attribute,
                expected: "one string",
            }),
        }
    }

    /// The string of every application of `attribute`, in written order: each must be `[String(s)]`
    /// (else an error, as `string`). An attribute may be written more than once, and the order of
    /// attributes is never significant (kore-syntax.md:228), so a reader that needs one value
    /// decides what several mean; it does not take the first.
    pub fn strings(&self, attribute: KoreAttribute) -> Result<Vec<&str>, MalformedAttribute> {
        self.0
            .iter()
            .filter_map(|pattern| match pattern {
                Pattern::Application { symbol, arguments } if symbol.name == attribute.as_str() => {
                    Some(arguments.as_slice())
                }
                _ => None,
            })
            .map(|arguments| match arguments {
                [Pattern::String(value)] => value.as_utf8().map_err(|_| MalformedAttribute {
                    attribute,
                    expected: "one UTF-8 string",
                }),
                _ => Err(MalformedAttribute {
                    attribute,
                    expected: "one string",
                }),
            })
            .collect()
    }

    /// As `string`, and `[]` → `Some("")` (`simplification` without a priority).
    pub fn string_or_empty(
        &self,
        attribute: KoreAttribute,
    ) -> Result<Option<&str>, MalformedAttribute> {
        match self.arguments(attribute) {
            Some([]) => Ok(Some("")),
            _ => self.string(attribute),
        }
    }

    /// `[Application { symbol, arguments: [] }]` → `Some(&symbol.name)`; absent → `None`; any
    /// other shape → error.
    pub fn nullary_symbol(
        &self,
        attribute: KoreAttribute,
    ) -> Result<Option<&str>, MalformedAttribute> {
        match self.arguments(attribute) {
            None => Ok(None),
            Some([Pattern::Application { symbol, arguments }]) if arguments.is_empty() => {
                Ok(Some(&symbol.name))
            }
            Some(_) => Err(MalformedAttribute {
                attribute,
                expected: "one nullary symbol",
            }),
        }
    }
}

#[cfg(test)]
mod tests {

    #[test]
    fn rule_priority_reads_the_default_and_the_naturals_the_wire_carries() {
        assert_eq!(rule_priority(""), Some(DEFAULT_RULE_PRIORITY));
        assert_eq!(rule_priority("0"), Some(0));
        assert_eq!(rule_priority("254"), Some(254));
        assert_eq!(rule_priority("255"), Some(255));
        assert_eq!(rule_priority("300"), Some(300));
        assert_eq!(rule_priority("007"), Some(7));
        assert_eq!(
            rule_priority("9007199254740991"),
            Some(9_007_199_254_740_991)
        );
        assert_eq!(MAX_RULE_PRIORITY, 9_007_199_254_740_991);
        for value in [
            "9007199254740992",
            "18446744073709551616",
            "+40",
            "-1",
            "abc",
            " 5",
            "5.0",
            "1e2",
        ] {
            assert_eq!(rule_priority(value), None, "{value}");
        }
    }

    use super::*;
    use crate::kore::lexical::symbol_problems;

    #[test]
    fn kore_name_is_sort_followed_by_k_name() {
        for sort in BuiltinSort::ALL {
            assert_eq!(
                sort.kore_name(),
                format!("Sort{}", sort.k_name()),
                "{sort:?}"
            );
            assert!(Sort::builtin(sort).is_builtin(sort), "{sort:?}");
        }
    }

    #[test]
    fn well_known_symbol_spellings_are_distinct_kore_symbols() {
        let spellings: Vec<_> = WellKnownSymbol::ALL
            .iter()
            .map(|symbol| symbol.as_str())
            .collect();
        for (index, spelling) in spellings.iter().enumerate() {
            assert!(symbol_problems(spelling).is_empty(), "{spelling}");
            assert!(!spellings[index + 1..].contains(spelling), "{spelling}");
        }
        let symbol = Symbol {
            name: "inj".into(),
            sort_parameters: Vec::new(),
        };
        assert!(symbol.is(WellKnownSymbol::Inj));
        assert!(!symbol.is(WellKnownSymbol::KSeq));
    }

    #[test]
    fn is_builtin_rejects_a_parametric_application_of_the_same_name() {
        let parametric = Sort::Application {
            name: BuiltinSort::Map.kore_name().to_owned(),
            arguments: vec![Sort::builtin(BuiltinSort::K)],
        };
        assert!(!parametric.is_builtin(BuiltinSort::Map));
        assert!(!Sort::Variable("SortMap".into()).is_builtin(BuiltinSort::Map));
        assert!(!Sort::builtin(BuiltinSort::Set).is_builtin(BuiltinSort::Map));
    }

    #[test]
    fn kore_attribute_spellings_are_distinct_kore_identifiers() {
        let spellings: Vec<_> = KoreAttribute::ALL
            .iter()
            .map(|attribute| attribute.as_str())
            .collect();
        for (index, spelling) in spellings.iter().enumerate() {
            assert!(symbol_problems(spelling).is_empty(), "{spelling}");
            assert!(!spellings[index + 1..].contains(spelling), "{spelling}");
        }
        for marker in KoreAttribute::WITHOUT_KEY {
            assert!(KoreAttribute::ALL.contains(&marker));
        }
    }

    #[test]
    fn attribute_predicates_read_the_first_application_by_shape() {
        let application = |name: &str, arguments: Vec<Pattern>| Pattern::Application {
            symbol: Symbol {
                name: name.into(),
                sort_parameters: Vec::new(),
            },
            arguments,
        };
        let attributes = Attributes(vec![
            application("simplification", Vec::new()),
            application("priority", vec![Pattern::String("50".into())]),
            application("element", vec![application("Lblelt", Vec::new())]),
            application("hook", vec![application("Lblnot", Vec::new())]),
        ]);
        assert!(attributes.has(KoreAttribute::Simplification));
        assert!(!attributes.has(KoreAttribute::Owise));
        assert!(
            attributes
                .arguments(KoreAttribute::Simplification)
                .is_some_and(<[Pattern]>::is_empty)
        );
        assert!(attributes.arguments(KoreAttribute::Owise).is_none());
        assert_eq!(
            attributes.string_or_empty(KoreAttribute::Simplification),
            Ok(Some(""))
        );
        assert_eq!(
            attributes.string(KoreAttribute::Simplification),
            Err(MalformedAttribute {
                attribute: KoreAttribute::Simplification,
                expected: "one string",
            })
        );
        assert_eq!(attributes.string(KoreAttribute::Priority), Ok(Some("50")));
        assert_eq!(attributes.string(KoreAttribute::Owise), Ok(None));
        assert_eq!(
            attributes.nullary_symbol(KoreAttribute::Element),
            Ok(Some("Lblelt"))
        );
        assert_eq!(
            attributes.string(KoreAttribute::Hook),
            Err(MalformedAttribute {
                attribute: KoreAttribute::Hook,
                expected: "one string",
            })
        );
        assert_eq!(attributes.nullary_symbol(KoreAttribute::Owise), Ok(None));
        assert_eq!(
            attributes.nullary_symbol(KoreAttribute::Priority),
            Err(MalformedAttribute {
                attribute: KoreAttribute::Priority,
                expected: "one nullary symbol",
            })
        );
    }
}
