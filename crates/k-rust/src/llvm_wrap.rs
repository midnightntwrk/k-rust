//! What a native case needs around it to run on the LLVM backend, and what LLVM's end of it is
//! by meaning.
//!
//! - [`add_k_prelude`]: the declarations of `SortKItem`, `SortK` and `inj` (with its
//!   `sortInjection{}()` attribute) and `inj`'s axiom, taken from the one KORE prelude krust emits
//!   ([`standard_kore_prelude`]), written at the start of the case's module. A case that already
//!   holds one of these sentences, or the prelude's declaration of `kseq` or `dotk`, identically
//!   keeps its own and that sentence is not written again; one that declares such a name otherwise
//!   is refused.
//! - [`normalize_llvm_end`]: an end pattern LLVM writes, read as the set of finals it denotes, with
//!   each Float domain value in its canonical text ([`normalize_llvm_end_spelled`]: or in kore.k's
//!   spelling of its value).

use std::collections::BTreeSet;
use std::fmt;

use k_rust_domain::{KoreKFloatRefusal, canonical_float_text, kore_k_float_text};

use crate::kompile::standard_kore_prelude;
use crate::kore::ast::{Definition, Pattern, Sentence, Sort};
use crate::kore::form_rewrites::{FormRewriteError, Rewritten, SentenceAdded, prepend_sentences};
use crate::kore::parser::{NULL_SORT, parse_definition, parse_pattern_with_null_sorts};
use crate::kore::query::{applied_symbols, attribute_string};
use crate::kore::walk::{clone_node, rebuild};

/// The names a case may declare only as [`standard_kore_prelude`] does, for [`add_k_prelude`]:
/// the names its sentences declare (`SortK`, `SortKItem`, `inj`), and the prelude's `kseq` and
/// `dotk`, which name K's sequence over those sorts.
///
/// A case that declares one of them exactly once, by a sentence equal to the prelude's one
/// declaration of it, declares the prelude's own name with the prelude's own signature, so it is
/// accepted and that declaration is not written again. A case that declares one otherwise (by
/// another sentence, more than once, or a name the prelude does not declare exactly once) means a
/// name of its own under the prelude's name, and is refused. `kseq` and `dotk` are never written:
/// accepting their identical declaration adds nothing, and no sentence about them is added.
pub const K_PRELUDE_RESERVED: [&str; 5] = ["inj", "kseq", "dotk", "SortK", "SortKItem"];

/// The `kind` of the report [`add_k_prelude`] gives for a sentence of the case that it found equal
/// to one it would have written, and did not write.
pub const REUSED: &str = "reused";

const SORT_K: &str = "SortK";
const SORT_K_ITEM: &str = "SortKItem";
const INJ: &str = "inj";

/// The sentences [`add_k_prelude`] writes into a case that holds none of them, each exactly as
/// [`standard_kore_prelude`] has it, in the prelude's order: the declarations of the sorts `SortK`
/// and `SortKItem` and of the symbol `inj`, and every axiom of the prelude that applies `inj` and
/// nothing else.
///
/// Every one of them adds a name or states nothing of the theory. Each declaration written
/// declares a name the case does not declare: a case declaring it is refused, or, when its one
/// declaration of it is this very sentence, keeps that declaration and this one is not written.
/// So every name is declared exactly once in the text written, and a sentence of the case that
/// mentions one of these names means the prelude's declaration of it. `inj`'s one axiom, its
/// composition law, carries `simplification{}()`, which makes it a claim, no sentence of the
/// theory (kk:t217-simp-ens), and it is written only when the case does not already hold it.
/// The case's own names are interpreted as before in every model of the text written, the new
/// names freely, and every model of the case extends to one of the text written.
#[must_use]
pub fn k_prelude_sentences() -> Vec<Sentence> {
    prelude_sentences(&standard_kore_prelude())
}

fn prelude_sentences(prelude: &Definition) -> Vec<Sentence> {
    prelude
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| match sentence {
            Sentence::SortDeclaration { name, .. } => name == SORT_K || name == SORT_K_ITEM,
            Sentence::SymbolDeclaration { symbol, .. } => symbol.name == INJ,
            Sentence::Axiom { pattern, .. } => applied_symbols(pattern)
                .into_iter()
                .eq(std::iter::once(INJ)),
            _ => false,
        })
        .cloned()
        .collect()
}

/// The name a sort, symbol or alias declaration declares; `None` for any other sentence.
fn declared_name(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::SortDeclaration { name, .. } => Some(name),
        Sentence::SymbolDeclaration { symbol, .. } => Some(&symbol.name),
        Sentence::AliasDeclaration { alias, .. } => Some(&alias.name),
        _ => None,
    }
}

/// The one sort, symbol or alias declaration of `name` among all of `prelude`'s modules; `None`
/// when it declares `name` nowhere or more than once.
fn prelude_declaration<'p>(prelude: &'p Definition, name: &str) -> Option<&'p Sentence> {
    let mut declarations = prelude
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| declared_name(sentence) == Some(name));
    let first = declarations.next()?;
    declarations.next().is_none().then_some(first)
}

/// `text`, a native case's KORE definition of one module, with the sentences of
/// [`k_prelude_sentences`] it does not already hold written at the start of its module and every
/// other byte unchanged (`kore::form_rewrites::prepend_sentences`).
///
/// A sentence of the case is held as a prelude sentence when it is equal to it as a [`Sentence`]:
/// the same name, sort parameters, argument and result sorts, and the same attributes in the same
/// order. A case's declaration of a name of [`K_PRELUDE_RESERVED`] is accepted only when it is the
/// case's one declaration of that name and equal to the prelude's one declaration of it; the
/// prelude's sentence for that name is then not written. A case axiom equal to `inj`'s axiom
/// keeps that axiom from being written again. See [`k_prelude_sentences`] for why the text written
/// has every model of the case.
///
/// `applied` reports each sentence written, then each sentence of the case so held, with kind
/// [`REUSED`], its name (`None` for the axiom), and its position in the text written; every
/// position is one in the text written, which puts the reports in sentence order. Each sentence of
/// the case moves later by the number of sentences written; when nothing is written the text comes
/// back unchanged.
///
/// # Errors
///
/// A text that does not parse; one with no module or more than one; one that declares a name of
/// [`K_PRELUDE_RESERVED`] in a way not accepted above, refused naming each such name and each
/// sentence declaring it; and a text written that does not read back as the case with exactly
/// those sentences added.
pub fn add_k_prelude(text: &str) -> Result<Rewritten<SentenceAdded>, FormRewriteError> {
    let prelude = standard_kore_prelude();
    let mut written = prelude_sentences(&prelude);
    let definition = parse_definition(text).map_err(FormRewriteError::Parse)?;
    let [module] = definition.modules.as_slice() else {
        // Refused by `prepend_sentences`, which names how many modules the text has.
        return prepend_sentences(text, &written, &K_PRELUDE_RESERVED);
    };
    let mut reused: Vec<(usize, Option<String>)> = Vec::new();
    let mut reserved = Vec::new();
    for name in K_PRELUDE_RESERVED {
        let mut declarations = module
            .sentences
            .iter()
            .enumerate()
            .filter(|(_, sentence)| declared_name(sentence) == Some(name));
        match (declarations.next(), declarations.next()) {
            (Some((index, sentence)), None)
                if prelude_declaration(&prelude, name) == Some(sentence) =>
            {
                reused.push((index, Some(name.to_owned())));
            }
            _ => reserved.push(name),
        }
    }
    written.retain(|sentence| match declared_name(sentence) {
        Some(name) => !reused
            .iter()
            .any(|(_, held)| held.as_deref() == Some(name)),
        None => match module.sentences.iter().position(|held| held == sentence) {
            Some(index) => {
                reused.push((index, None));
                false
            }
            None => true,
        },
    });
    let mut result = prepend_sentences(text, &written, &reserved)?;
    reused.sort_by_key(|(index, _)| *index);
    result
        .applied
        .extend(reused.into_iter().map(|(index, name)| SentenceAdded {
            module: module.name.clone(),
            sentence: index + written.len(),
            kind: REUSED,
            name,
        }));
    Ok(result)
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
/// (it is not known whether it is a Float), or at a sort variable; a Float `\dv` whose text is
/// not UTF-8 or that `canonical_float_text` refuses, naming the value and the refusal; and a sort
/// written `(null)`, which only [`normalize_llvm_end_spelled`], given the end's sort, reads.
pub fn normalize_llvm_end(
    definition_text: &str,
    end_text: &str,
) -> Result<LlvmEnd, LlvmEndRefusal> {
    normalize_llvm_end_spelled(definition_text, end_text, None, FloatSpelling::Canonical)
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
    /// literal is written as its own rational's exact decimal and `pNxM`; an unreadable literal
    /// refuses the end.
    KoreK,
}

/// [`normalize_llvm_end`] of an end at the sort `end_sort` (the start's sort, when known), each
/// Float `\dv` written in `spelling`; a respelled value's [`FloatRespelled::canonical`] holds the
/// text it is written in.
///
/// A final whose own sort the end writes as `(null)` (LLVM's search interpreter prints a term's
/// sort from the place the term fills, and a final fills none, so it writes `(null)` for the sort
/// of a final that is a `\dv` and for the target sort of a final that is an injection) is read at
/// `end_sort`: every final of a search from a start at sort S is at S, since each step
/// `\rewrites{S}(φ, ψ)` relates two patterns of the one sort S. The final's own sort is the sort
/// of a `\dv`, and, for an application of a symbol declared with a sort variable as its result
/// sort (`inj{From, To}(From) : To`), the sort parameter in that variable's place. `(null)`
/// anywhere else, or with no `end_sort`, is refused: nothing else in the end determines it. The
/// filled final is not checked against the definition's signature here; the caller reads each
/// final at `end_sort`.
///
/// # Errors
///
/// As [`normalize_llvm_end`]; a `(null)` this reads no sort for, naming the final; with
/// [`FloatSpelling::KoreK`], a Float `\dv` that `kore_k_float_text` refuses other than at a NaN or
/// an infinity.
pub fn normalize_llvm_end_spelled(
    definition_text: &str,
    end_text: &str,
    end_sort: Option<&Sort>,
    spelling: FloatSpelling,
) -> Result<LlvmEnd, LlvmEndRefusal> {
    let definition = parse_definition(definition_text)
        .map_err(|error| LlvmEndRefusal(format!("the definition is not KORE: {error}")))?;
    let end = parse_pattern_with_null_sorts(end_text)
        .map_err(|error| LlvmEndRefusal(format!("the end is not a KORE pattern: {error}")))?;
    let mut written = Vec::new();
    disjuncts(&end, &mut written);
    let sorted = written
        .into_iter()
        .map(|final_| with_own_sort(final_, end_sort, &definition))
        .collect::<Result<Vec<_>, _>>()?;
    let (mut finals, floats) = respell_float_dvs(&definition, &sorted, spelling)?;
    finals.sort();
    finals.dedup();
    Ok(LlvmEnd { finals, floats })
}

/// Each of `patterns` with every `\dv` at a sort `definition` declares with
/// `hook{}("FLOAT.Float")` written in `spelling` ([`normalize_llvm_end`]'s step 2), in the given
/// order, and each Float value written in another text than that one, once per sort and text, in
/// the order the patterns first write it. Every other `\dv` is kept as written, as is a NaN or an
/// infinity under [`FloatSpelling::KoreK`].
///
/// # Errors
///
/// A `\dv` at a sort `definition` does not declare, or at a sort variable; a Float `\dv` whose
/// text is not UTF-8 or that `spelling` refuses. The refusal's text names the `\dv` and why.
pub fn respell_float_dvs<'p>(
    definition: &Definition,
    patterns: impl IntoIterator<Item = &'p Pattern>,
    spelling: FloatSpelling,
) -> Result<(Vec<Pattern>, Vec<FloatRespelled>), LlvmEndRefusal> {
    let sorts = SortHooks::of(definition);
    let mut floats = Vec::new();
    let respelled = patterns
        .into_iter()
        .map(|pattern| respell_floats(pattern, &sorts, spelling, &mut floats))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((respelled, floats))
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

/// `final_` with its own sort, where the end writes it as `(null)`, read as `end_sort`
/// ([`normalize_llvm_end_spelled`]); refused where a `(null)` is left.
fn with_own_sort(
    final_: &Pattern,
    end_sort: Option<&Sort>,
    definition: &Definition,
) -> Result<Pattern, LlvmEndRefusal> {
    let mut filled = final_.clone();
    if let Some(end_sort) = end_sort {
        match &mut filled {
            Pattern::DomainValue { sort, .. } if is_null_sort(sort) => *sort = end_sort.clone(),
            Pattern::Application { symbol, .. } => {
                if let Some(place) = result_sort_parameter(definition, &symbol.name)
                    && let Some(parameter) = symbol.sort_parameters.get_mut(place)
                    && is_null_sort(parameter)
                {
                    *parameter = end_sort.clone();
                }
            }
            _ => {}
        }
    }
    if !filled.sort_variables().contains(NULL_SORT) {
        return Ok(filled);
    }
    let own = |pattern: &Pattern| match pattern {
        Pattern::DomainValue { sort, .. } => is_null_sort(sort),
        Pattern::Application { symbol, .. } => result_sort_parameter(definition, &symbol.name)
            .and_then(|place| symbol.sort_parameters.get(place))
            .is_some_and(is_null_sort),
        _ => false,
    };
    Err(LlvmEndRefusal(if end_sort.is_none() && own(final_) {
        format!(
            "the final {final_} writes `(null)` for its own sort, which the backend did not print, \
             and no end sort was given to read it as"
        )
    } else {
        format!(
            "the final {final_} writes `(null)` in place of a sort other than its own (a `\\dv`'s \
             sort, or the result-sort parameter of its root symbol), a sort the backend did not \
             print and the end's sort does not give"
        )
    }))
}

fn is_null_sort(sort: &Sort) -> bool {
    matches!(sort, Sort::Variable(name) if name == NULL_SORT)
}

/// The place, among the sort parameters of the symbol `name` as `definition` declares it, of the
/// sort variable its result sort is, if it is one.
fn result_sort_parameter(definition: &Definition, name: &str) -> Option<usize> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                result_sort: result @ Sort::Variable(_),
                ..
            } if symbol.name == name => symbol
                .sort_parameters
                .iter()
                .position(|parameter| parameter == result),
            _ => None,
        })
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
    use crate::kore::ast::{Attributes, Module, Symbol};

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

    /// The prelude's one declaration of `name`.
    fn own(name: &str) -> Sentence {
        prelude_declaration(&standard_kore_prelude(), name)
            .unwrap_or_else(|| panic!("the prelude declares {name} once"))
            .clone()
    }

    /// The prelude's axioms among [`k_prelude_sentences`].
    fn own_axioms() -> Vec<Sentence> {
        k_prelude_sentences()
            .into_iter()
            .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
            .collect()
    }

    /// `sentence` with the attribute `extra{}()` added after its own.
    fn with_extra_attribute(mut sentence: Sentence) -> Sentence {
        let attributes = match &mut sentence {
            Sentence::Import { attributes, .. }
            | Sentence::SortDeclaration { attributes, .. }
            | Sentence::SymbolDeclaration { attributes, .. }
            | Sentence::AliasDeclaration { attributes, .. }
            | Sentence::Axiom { attributes, .. }
            | Sentence::Claim { attributes, .. } => attributes,
        };
        attributes.0.push(Pattern::Application {
            symbol: Symbol {
                name: "extra".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        });
        sentence
    }

    /// The sort declaration `sort S{} []`.
    fn sort_s() -> Sentence {
        Sentence::SortDeclaration {
            hooked: false,
            name: "S".to_owned(),
            parameters: Vec::new(),
            attributes: Attributes::default(),
        }
    }

    /// The text the crate's printer writes for one module `M` of `sentences`.
    fn case_text(sentences: Vec<Sentence>) -> String {
        Definition {
            attributes: Attributes::default(),
            modules: vec![Module {
                name: "M".to_owned(),
                sentences,
                attributes: Attributes::default(),
            }],
        }
        .to_string()
    }

    fn reports(result: &Rewritten<SentenceAdded>) -> Vec<(usize, &str, Option<&str>)> {
        result
            .applied
            .iter()
            .map(|added| (added.sentence, added.kind, added.name.as_deref()))
            .collect()
    }

    fn refusal(text: &str) -> String {
        match add_k_prelude(text) {
            Err(FormRewriteError::RefusedText { reason }) => reason,
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    #[test]
    fn the_prelude_declares_each_reserved_name_exactly_once() {
        let prelude = standard_kore_prelude();
        for name in K_PRELUDE_RESERVED {
            assert!(prelude_declaration(&prelude, name).is_some(), "{name}");
        }
        assert_eq!(own_axioms().len(), 1);
    }

    #[test]
    fn a_case_declaring_sort_k_as_the_prelude_does_keeps_it_and_gets_the_rest() {
        let text = case_text(vec![sort_s(), own(SORT_K)]);
        let result = add_k_prelude(&text).unwrap();
        assert_eq!(
            reports(&result),
            [
                (0, "sort", Some(SORT_K_ITEM)),
                (1, "symbol", Some(INJ)),
                (2, "axiom", None),
                (4, REUSED, Some(SORT_K)),
            ]
        );
        let after = parse_definition(&result.text).unwrap();
        let expected: Vec<Sentence> = k_prelude_sentences()
            .into_iter()
            .filter(|sentence| *sentence != own(SORT_K))
            .chain([sort_s(), own(SORT_K)])
            .collect();
        assert_eq!(after.modules[0].sentences, expected);
        assert_eq!(after.modules[0].sentences[4], own(SORT_K));
    }

    #[test]
    fn a_case_holding_every_prelude_sentence_comes_back_unchanged_all_reused() {
        let mut sentences: Vec<Sentence> = K_PRELUDE_RESERVED.into_iter().map(own).collect();
        sentences.extend(own_axioms());
        sentences.push(sort_s());
        let text = case_text(sentences);
        let result = add_k_prelude(&text).unwrap();
        assert_eq!(result.text, text);
        assert_eq!(
            reports(&result),
            [
                (0, REUSED, Some(INJ)),
                (1, REUSED, Some("kseq")),
                (2, REUSED, Some("dotk")),
                (3, REUSED, Some(SORT_K)),
                (4, REUSED, Some(SORT_K_ITEM)),
                (5, REUSED, None),
            ]
        );
        // A second run over a text the prelude was written into changes nothing either.
        let once = add_k_prelude(&case_text(vec![sort_s()])).unwrap();
        let twice = add_k_prelude(&once.text).unwrap();
        assert_eq!(twice.text, once.text);
        assert!(twice.applied.iter().all(|added| added.kind == REUSED));
        assert_eq!(twice.applied.len(), once.applied.len());
    }

    #[test]
    fn a_case_declaring_kseq_as_the_prelude_does_is_accepted_and_kseq_reused() {
        let text = case_text(vec![sort_s(), own("kseq")]);
        let result = add_k_prelude(&text).unwrap();
        assert_eq!(
            reports(&result),
            [
                (0, "sort", Some(SORT_K)),
                (1, "sort", Some(SORT_K_ITEM)),
                (2, "symbol", Some(INJ)),
                (3, "axiom", None),
                (5, REUSED, Some("kseq")),
            ]
        );
        let after = parse_definition(&result.text).unwrap();
        assert_eq!(after.modules[0].sentences[5], own("kseq"));
    }

    #[test]
    fn a_case_declaring_any_reserved_name_otherwise_is_refused_naming_it() {
        for name in K_PRELUDE_RESERVED {
            let text = case_text(vec![sort_s(), with_extra_attribute(own(name))]);
            assert_eq!(
                refusal(&text),
                format!("it already declares {name} (sentence 1 of module \"M\")"),
                "{name}"
            );
        }
        // Only the conflicting name is named, not the one declared as the prelude does.
        let text = case_text(vec![own(SORT_K), with_extra_attribute(own("kseq"))]);
        assert_eq!(
            refusal(&text),
            "it already declares kseq (sentence 1 of module \"M\")"
        );
    }

    #[test]
    fn a_reserved_name_declared_twice_is_refused_even_as_the_prelude_declares_it() {
        let text = case_text(vec![own(SORT_K), sort_s(), own(SORT_K)]);
        assert_eq!(
            refusal(&text),
            "it already declares SortK (sentence 0 of module \"M\"), SortK (sentence 2 of module \
             \"M\")"
        );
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
    fn kore_k_spelling_writes_finite_and_above_range_literals_and_keeps_nan_and_infinities() {
        let spelled = |written: &str| {
            normalize_llvm_end_spelled(
                CASE,
                &format!("c{{}}(\\dv{{F{{}}}}(\"{written}\"), \\dv{{N{{}}}}(\"1\"))"),
                None,
                FloatSpelling::KoreK,
            )
        };
        let final_of = |text: &str| format!("c{{}}(\\dv{{F{{}}}}(\"{text}\"), \\dv{{N{{}}}}(\"1\"))");
        for (written, text) in [
            ("1.5000000000000000e+03p53x11", "1500.0p53x11"),
            ("0.15000000000000000e4", "1500.0p53x11"),
            ("-0.0f", "-0.0p24x8"),
            ("0.500000000e0f", "0.5p24x8"),
            // Above range: the literal's own rational, unrounded, `1.0e39f` as `1.e39p24x8`.
            (
                "-1.0e39f",
                "-1000000000000000000000000000000000000000.0p24x8",
            ),
            (
                "1.e39p24x8",
                "1000000000000000000000000000000000000000.0p24x8",
            ),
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
            spelled("1.0x")
                .unwrap_err()
                .to_string()
                .contains("no kore.k spelling: the literal has no canonical Float text")
        );
    }
}
