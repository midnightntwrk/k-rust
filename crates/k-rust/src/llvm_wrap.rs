//! What a native case needs around it to run on the LLVM backend, and what LLVM's end of it is
//! by meaning.
//!
//! - [`add_k_prelude`]: the declarations of `SortKItem`, `SortK` and `inj` (with its
//!   `sortInjection{}()` attribute) and `inj`'s axiom, taken from the one KORE prelude krust emits
//!   ([`standard_kore_prelude`]), written at the start of the case's module.
//! - [`normalize_llvm_end`]: an end pattern LLVM writes, read as the set of finals it denotes, with
//!   each Float domain value in its canonical text ([`normalize_llvm_end_spelled`]: or in kore.k's
//!   spelling of its value).

use std::collections::BTreeSet;
use std::fmt;

use k_rust_domain::{KoreKFloatRefusal, canonical_float_text, kore_k_float_text};

use crate::kompile::standard_kore_prelude;
use crate::kore::ast::{Definition, Pattern, Sentence, Sort};
use crate::kore::form_rewrites::{FormRewriteError, Rewritten, SentenceAdded, prepend_sentences};
use crate::kore::parser::{parse_definition, parse_pattern};
use crate::kore::query::{applied_symbols, attribute_string};
use crate::kore::walk::{clone_node, rebuild};

/// The names whose declaration in a case makes [`add_k_prelude`] refuse it: the names its
/// sentences declare (`SortK`, `SortKItem`, `inj`), and the prelude's `kseq` and `dotk`, which
/// name K's sequence over those sorts, so a case declaring them means its own K.
pub const K_PRELUDE_RESERVED: [&str; 5] = ["inj", "kseq", "dotk", "SortK", "SortKItem"];

const SORT_K: &str = "SortK";
const SORT_K_ITEM: &str = "SortKItem";
const INJ: &str = "inj";

/// The sentences [`add_k_prelude`] writes, each exactly as [`standard_kore_prelude`] has it, in
/// the prelude's order: the declarations of the sorts `SortK` and `SortKItem` and of the symbol
/// `inj`, and every axiom of the prelude that applies `inj` and nothing else.
///
/// Every one of them adds a name or states nothing of the theory: the sorts and the symbol are
/// new names (a case declaring one is refused), and `inj`'s one axiom, its composition law,
/// carries `simplification{}()`, which makes it a claim, no sentence of the theory
/// (kk:t217-simp-ens). No sentence of the case mentions a new name, so the case's own sorts and
/// symbols are interpreted as before in every model of the extended text, and every model of the
/// case extends to one of it.
#[must_use]
pub fn k_prelude_sentences() -> Vec<Sentence> {
    let prelude = standard_kore_prelude();
    prelude
        .modules
        .into_iter()
        .flat_map(|module| module.sentences)
        .filter(|sentence| match sentence {
            Sentence::SortDeclaration { name, .. } => name == SORT_K || name == SORT_K_ITEM,
            Sentence::SymbolDeclaration { symbol, .. } => symbol.name == INJ,
            Sentence::Axiom { pattern, .. } => applied_symbols(pattern)
                .into_iter()
                .eq(std::iter::once(INJ)),
            _ => false,
        })
        .collect()
}

/// `text`, a native case's KORE definition of one module, with [`k_prelude_sentences`] written at
/// the start of its module and every other byte unchanged (`kore::form_rewrites::
/// prepend_sentences`), and one report per sentence written. Every sentence of the case moves four
/// places later in its module.
///
/// # Errors
///
/// A text that does not parse; one with no module or more than one; one that declares a name of
/// [`K_PRELUDE_RESERVED`], refused naming each such name and its sentence; and a text written that
/// does not read back as the case with exactly those sentences added.
pub fn add_k_prelude(text: &str) -> Result<Rewritten<SentenceAdded>, FormRewriteError> {
    prepend_sentences(text, &k_prelude_sentences(), &K_PRELUDE_RESERVED)
}

/// The sort LLVM writes an end's disjunction at, whatever the case's own sorts.
pub const LLVM_END_SORT: &str = "SortGeneratedTopCell";

/// An end LLVM wrote, read by [`normalize_llvm_end`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LlvmEnd {
    /// The finals the end denotes the union of, each once, in [`Pattern`]'s order.
    pub finals: Vec<Pattern>,
    /// Each Float domain value the end writes in another text than its canonical one, once per
    /// sort and text, in the order the finals first write it.
    pub floats: Vec<FloatRespelled>,
}

/// A Float domain value of an end, as LLVM wrote it and in its canonical text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FloatRespelled {
    /// Its sort's name.
    pub sort: String,
    pub written: String,
    pub canonical: String,
}

/// Why [`normalize_llvm_end`] could not read an end.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LlvmEndRefusal(pub String);

impl fmt::Display for LlvmEndRefusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "the LLVM end is refused: {}", self.0)
    }
}

impl std::error::Error for LlvmEndRefusal {}

/// The end `end_text`, one KORE pattern as LLVM writes a search's end, of the case whose KORE
/// definition is `definition_text`, read as the set of finals it denotes:
///
/// 1. the finals: the operands of an `\or{SortGeneratedTopCell{}}` at the top, an operand that is
///    itself such an `\or` read the same way; any other end is one final. An end denotes the
///    union of its finals, which neither their order nor a repetition changes, so they are a set,
///    as krust's own answer gives its finals (`direct_answer::normal_end`): each once, in
///    [`Pattern`]'s order;
/// 2. each `\dv` at a sort the definition declares with `hook{}("FLOAT.Float")` holds a literal
///    of FLOAT-SYNTAX, which names one value (`k_rust_domain::canonical_float_text`); it is
///    written in that value's canonical text, so two spellings of one value (`0.15e4` and
///    `1500.0p53x11`) are one. Every other `\dv` is kept as written.
///
/// The `\or`'s sort is matched as written: LLVM writes `SortGeneratedTopCell` whatever the case's
/// sorts, so no final is checked against the definition's signature. The finals are not put in
/// the normal form of a conditioned end; `kore::end_form::normalize_end` takes that on both sides
/// of a comparison.
///
/// # Errors
///
/// A definition or an end that does not parse; a `\dv` at a sort the definition does not declare
/// (it is not known whether it is a Float), or at a sort variable; and a Float `\dv` whose text is
/// not UTF-8 or that `canonical_float_text` refuses, naming the value and the refusal.
pub fn normalize_llvm_end(
    definition_text: &str,
    end_text: &str,
) -> Result<LlvmEnd, LlvmEndRefusal> {
    normalize_llvm_end_spelled(definition_text, end_text, FloatSpelling::Canonical)
}

/// The text a Float `\dv` of an end is written in by [`normalize_llvm_end_spelled`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FloatSpelling {
    /// The value's canonical text (`k_rust_domain::canonical_float_text`), as
    /// [`normalize_llvm_end`] writes it.
    Canonical,
    /// kore.k's spelling of the value (`k_rust_domain::kore_k_float_text`): `1500.0p53x11`. A
    /// NaN or an infinity has none and is kept as written (one NaN text would erase a computed
    /// NaN's sign, the open point `float-nan-sign-after-negation`, decided `rest`); an above-range
    /// or unreadable literal refuses the end.
    KoreK,
}

/// [`normalize_llvm_end`], each Float `\dv` written in `spelling`; a respelled value's
/// [`FloatRespelled::canonical`] holds the text it is written in.
///
/// # Errors
///
/// As [`normalize_llvm_end`]; with [`FloatSpelling::KoreK`], a Float `\dv` that
/// `kore_k_float_text` refuses other than at a NaN or an infinity.
pub fn normalize_llvm_end_spelled(
    definition_text: &str,
    end_text: &str,
    spelling: FloatSpelling,
) -> Result<LlvmEnd, LlvmEndRefusal> {
    let definition = parse_definition(definition_text)
        .map_err(|error| LlvmEndRefusal(format!("the definition is not KORE: {error}")))?;
    let end = parse_pattern(end_text)
        .map_err(|error| LlvmEndRefusal(format!("the end is not a KORE pattern: {error}")))?;
    let sorts = SortHooks::of(&definition);
    let mut written = Vec::new();
    disjuncts(&end, &mut written);
    let mut floats = Vec::new();
    let mut finals = written
        .into_iter()
        .map(|pattern| respell_floats(pattern, &sorts, spelling, &mut floats))
        .collect::<Result<Vec<_>, _>>()?;
    finals.sort();
    finals.dedup();
    Ok(LlvmEnd { finals, floats })
}

/// The sorts a definition declares, and which of them carry `hook{}("FLOAT.Float")`.
struct SortHooks {
    declared: BTreeSet<String>,
    float: BTreeSet<String>,
}

impl SortHooks {
    fn of(definition: &Definition) -> Self {
        let mut declared = BTreeSet::new();
        let mut float = BTreeSet::new();
        for sentence in definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
        {
            if let Sentence::SortDeclaration {
                name, attributes, ..
            } = sentence
            {
                declared.insert(name.clone());
                if attribute_string(attributes, "hook") == Some("FLOAT.Float") {
                    float.insert(name.clone());
                }
            }
        }
        Self { declared, float }
    }
}

/// The finals of `pattern` ([`normalize_llvm_end`]'s step 1), pushed in written order.
fn disjuncts<'p>(pattern: &'p Pattern, finals: &mut Vec<&'p Pattern>) {
    match pattern {
        Pattern::Or {
            sort: Sort::Application { name, arguments },
            arguments: operands,
        } if name == LLVM_END_SORT && arguments.is_empty() => {
            for operand in operands {
                disjuncts(operand, finals);
            }
        }
        other => finals.push(other),
    }
}

/// `pattern` with each Float `\dv` in `spelling`, each one respelled recorded in `floats` once.
fn respell_floats(
    pattern: &Pattern,
    sorts: &SortHooks,
    spelling: FloatSpelling,
    floats: &mut Vec<FloatRespelled>,
) -> Result<Pattern, LlvmEndRefusal> {
    let mut refusal = None;
    let rebuilt = rebuild(pattern, |node, children: Vec<Pattern>| {
        let Pattern::DomainValue { sort, value } = node else {
            return clone_node(node, children);
        };
        match canonical_dv(sort, value.as_bytes(), sorts, spelling) {
            Ok(None) => node.clone(),
            Ok(Some(respelled)) => {
                let canonical = Pattern::DomainValue {
                    sort: sort.clone(),
                    value: respelled.canonical.as_str().into(),
                };
                if respelled.written != respelled.canonical && !floats.contains(&respelled) {
                    floats.push(respelled);
                }
                canonical
            }
            Err(reason) => {
                refusal.get_or_insert_with(|| LlvmEndRefusal(format!("{node}: {reason}")));
                node.clone()
            }
        }
    });
    refusal.map_or(Ok(rebuilt), Err)
}

/// The text in `spelling` of the `\dv` of `sort` and text `value` when `sort` is a Float sort,
/// `None` when it is another sort the definition declares or a NaN or an infinity kore.k's
/// spelling keeps as written, or why it is refused.
fn canonical_dv(
    sort: &Sort,
    value: &[u8],
    sorts: &SortHooks,
    spelling: FloatSpelling,
) -> Result<Option<FloatRespelled>, String> {
    let Sort::Application { name, arguments } = sort else {
        return Err("a domain value at a sort variable".to_owned());
    };
    if !sorts.declared.contains(name) {
        return Err(format!(
            "its sort {name} is not declared by the definition, so whether it is a Float is \
             not known"
        ));
    }
    if !arguments.is_empty() || !sorts.float.contains(name) {
        return Ok(None);
    }
    let written = std::str::from_utf8(value)
        .map_err(|_| "a Float domain value whose text is not UTF-8".to_owned())?;
    let canonical = match spelling {
        FloatSpelling::Canonical => canonical_float_text(written)
            .map_err(|refusal| format!("no canonical Float text: {refusal:?}"))?,
        FloatSpelling::KoreK => match kore_k_float_text(written) {
            Ok(text) => text,
            Err(KoreKFloatRefusal::NaN | KoreKFloatRefusal::Infinity) => return Ok(None),
            Err(refusal) => return Err(format!("no kore.k spelling: {refusal}")),
        },
    };
    Ok(Some(FloatRespelled {
        sort: name.clone(),
        written: written.to_owned(),
        canonical,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const CASE: &str = "[]\nmodule M\n  sort S{} []\n  hooked-sort F{} [hook{}(\"FLOAT.Float\")]\n  \
                        hooked-sort N{} [hook{}(\"INT.Int\")]\n  symbol c{}(F{}, N{}) : S{} []\nendmodule []\n";

    fn names(sentences: &[Sentence]) -> Vec<(&'static str, Option<&str>)> {
        sentences
            .iter()
            .map(|sentence| match sentence {
                Sentence::SortDeclaration { name, .. } => ("sort", Some(name.as_str())),
                Sentence::SymbolDeclaration { symbol, .. } => {
                    ("symbol", Some(symbol.name.as_str()))
                }
                Sentence::Axiom { .. } => ("axiom", None),
                _ => ("other", None),
            })
            .collect()
    }

    #[test]
    fn the_prelude_sentences_are_two_sorts_inj_and_its_one_axiom() {
        let sentences = k_prelude_sentences();
        assert_eq!(
            names(&sentences),
            [
                ("sort", Some("SortK")),
                ("sort", Some("SortKItem")),
                ("symbol", Some("inj")),
                ("axiom", None),
            ]
        );
        let Sentence::SymbolDeclaration { attributes, .. } = &sentences[2] else {
            unreachable!()
        };
        assert!(crate::kore::query::attribute(attributes, "sortInjection").is_some());
        let Sentence::Axiom { attributes, .. } = &sentences[3] else {
            unreachable!()
        };
        assert!(crate::kore::query::attribute(attributes, "simplification").is_some());
    }

    #[test]
    fn the_prelude_opens_the_case_module_and_the_case_reads_back_after_it() {
        let result = add_k_prelude(CASE).unwrap();
        let added: Vec<(usize, &str, Option<&str>)> = result
            .applied
            .iter()
            .map(|added| (added.sentence, added.kind, added.name.as_deref()))
            .collect();
        assert_eq!(
            added,
            [
                (0, "sort", Some("SortK")),
                (1, "sort", Some("SortKItem")),
                (2, "symbol", Some("inj")),
                (3, "axiom", None),
            ]
        );
        let before = parse_definition(CASE).unwrap();
        let after = parse_definition(&result.text).unwrap();
        assert_eq!(after.modules[0].sentences[..4], k_prelude_sentences()[..]);
        assert_eq!(
            after.modules[0].sentences[4..],
            before.modules[0].sentences[..]
        );
        assert!(result.text.ends_with(&CASE["[]\nmodule M\n  ".len()..]));
    }

    #[test]
    fn a_case_declaring_any_reserved_name_is_refused_naming_it() {
        for (declaration, name) in [
            ("sort SortK{} []", "SortK"),
            ("sort SortKItem{} []", "SortKItem"),
            ("symbol inj{A, B}(A) : B []", "inj"),
            ("symbol kseq{}() : S{} []", "kseq"),
            ("symbol dotk{}() : S{} []", "dotk"),
        ] {
            let text = format!("[]\nmodule M\n  sort S{{}} []\n  {declaration}\nendmodule []\n");
            match add_k_prelude(&text) {
                Err(FormRewriteError::RefusedText { reason }) => assert_eq!(
                    reason,
                    format!("it already declares {name} (sentence 1 of module \"M\")")
                ),
                other => panic!("{name}: expected a refusal, got {other:?}"),
            }
        }
    }

    fn end(text: &str) -> LlvmEnd {
        normalize_llvm_end(CASE, text).unwrap_or_else(|error| panic!("{error}"))
    }

    fn final_texts(end: &LlvmEnd) -> Vec<String> {
        end.finals.iter().map(ToString::to_string).collect()
    }

    #[test]
    fn llvm_float_spellings_read_as_their_canonical_text() {
        for (written, canonical) in [
            ("0.15000000000000000e4", "1.5000000000000000e+03p53x11"),
            ("1500.0p53x11", "1.5000000000000000e+03p53x11"),
            ("0.500000000e0f", "5.00000000e-01p24x8"),
            ("0.12500000000000000e0", "1.2500000000000000e-01p53x11"),
            ("-0.62500000000000000e-1", "-6.2500000000000000e-02p53x11"),
            // Not a binary64 datum: the canonical text is the nearest value's.
            ("0.25000000000000000e-2", "2.5000000000000001e-03p53x11"),
            (
                "0.10000000000000000e1p53x11",
                "1.0000000000000000e+00p53x11",
            ),
            ("0.0", "0e+00p53x11"),
            ("-0.0f", "-0e+00p24x8"),
            ("Infinity", "Infinityp53x11"),
            ("-Infinityf", "-Infinityp24x8"),
            ("NaN", "NaNp53x11"),
            ("NaNf", "NaNp24x8"),
        ] {
            let read = end(&format!(
                "c{{}}(\\dv{{F{{}}}}(\"{written}\"), \\dv{{N{{}}}}(\"1\"))"
            ));
            assert_eq!(
                final_texts(&read),
                [format!(
                    "c{{}}(\\dv{{F{{}}}}(\"{canonical}\"), \\dv{{N{{}}}}(\"1\"))"
                )],
                "{written}"
            );
            let respelled: Vec<(&str, &str)> = read
                .floats
                .iter()
                .map(|float| (float.written.as_str(), float.canonical.as_str()))
                .collect();
            let expected: &[(&str, &str)] = if written == canonical {
                &[]
            } else {
                &[(written, canonical)]
            };
            assert_eq!(respelled, expected, "{written}");
        }
    }

    #[test]
    fn an_or_at_the_llvm_sort_is_a_set_of_finals_and_any_other_end_one_final() {
        let one = "c{}(\\dv{F{}}(\"1.0\"), \\dv{N{}}(\"1\"))";
        let same = "c{}(\\dv{F{}}(\"0.10000000000000000e1\"), \\dv{N{}}(\"1\"))";
        let two = "c{}(\\dv{F{}}(\"2.0\"), \\dv{N{}}(\"0\"))";
        let wrapped = end(&format!(
            "\\or{{SortGeneratedTopCell{{}}}}({two}, \\or{{SortGeneratedTopCell{{}}}}({one}, {same}), {two})"
        ));
        let reversed = end(&format!("\\or{{SortGeneratedTopCell{{}}}}({one}, {two})"));
        assert_eq!(wrapped.finals.len(), 2);
        assert_eq!(wrapped.finals, reversed.finals);
        let mut sorted = wrapped.finals.clone();
        sorted.sort();
        assert_eq!(sorted, wrapped.finals);

        let single = end(&format!("\\or{{SortGeneratedTopCell{{}}}}({one})"));
        assert_eq!(single.finals, end(one).finals);
        assert_eq!(single.finals.len(), 1);
        let empty = end("\\or{SortGeneratedTopCell{}}()");
        assert!(empty.finals.is_empty());
        // An `\or` at another sort is one final, kept as written.
        let other = end(&format!("\\or{{S{{}}}}({one}, {two})"));
        assert_eq!(other.finals.len(), 1);
        assert!(matches!(other.finals[0], Pattern::Or { .. }));
    }

    #[test]
    fn an_end_it_cannot_read_is_refused_naming_why() {
        let refused = |text: &str| normalize_llvm_end(CASE, text).unwrap_err().to_string();
        assert!(refused("c{}(").contains("the end is not a KORE pattern"));
        assert!(
            refused("c{}(\\dv{F{}}(\"1.0x\"), \\dv{N{}}(\"1\"))")
                .contains("\\dv{F{}}(\"1.0x\"): no canonical Float text: NotALiteral")
        );
        assert!(
            refused("c{}(\\dv{G{}}(\"1.0\"), \\dv{N{}}(\"1\"))")
                .contains("its sort G is not declared by the definition")
        );
        assert!(
            normalize_llvm_end("module", "c{}()")
                .unwrap_err()
                .to_string()
                .contains("the definition is not KORE")
        );
    }

    #[test]
    fn kore_k_spelling_writes_finite_values_and_keeps_nan_and_infinities_as_written() {
        let spelled = |written: &str| {
            normalize_llvm_end_spelled(
                CASE,
                &format!("c{{}}(\\dv{{F{{}}}}(\"{written}\"), \\dv{{N{{}}}}(\"1\"))"),
                FloatSpelling::KoreK,
            )
        };
        let final_of = |text: &str| format!("c{{}}(\\dv{{F{{}}}}(\"{text}\"), \\dv{{N{{}}}}(\"1\"))");
        for (written, text) in [
            ("1.5000000000000000e+03p53x11", "1500.0p53x11"),
            ("0.15000000000000000e4", "1500.0p53x11"),
            ("-0.0f", "-0.0p24x8"),
            ("0.500000000e0f", "0.5p24x8"),
            ("NaN", "NaN"),
            ("NaNf", "NaNf"),
            ("-Infinity", "-Infinity"),
            ("Infinityp24x8", "Infinityp24x8"),
        ] {
            let read = spelled(written).unwrap_or_else(|error| panic!("{written}: {error}"));
            assert_eq!(final_texts(&read), [final_of(text)], "{written}");
            let respelled: Vec<(&str, &str)> = read
                .floats
                .iter()
                .map(|float| (float.written.as_str(), float.canonical.as_str()))
                .collect();
            let expected: &[(&str, &str)] = if written == text {
                &[]
            } else {
                &[(written, text)]
            };
            assert_eq!(respelled, expected, "{written}");
        }
        assert!(
            spelled("1.0e400")
                .unwrap_err()
                .to_string()
                .contains("no kore.k spelling: the literal is above range")
        );
        assert!(
            spelled("1.0x")
                .unwrap_err()
                .to_string()
                .contains("no kore.k spelling: the literal has no canonical Float text")
        );
    }
}
