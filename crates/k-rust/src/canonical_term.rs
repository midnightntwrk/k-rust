//! A K term of a compiled definition in the one form k-rust compares terms in, so that two terms
//! equal in meaning by the collection laws compare equal however their collections are written.
//!
//! There is no canonical form of KAST of its own. The term is read into the KORE pattern it
//! denotes in the definition's main module, as compilation reads a term: its injections added at
//! its own top sort (`kompile::SortInjector::inject_at_top`), then converted
//! (`kompile::term_to_kore_from_resolved`). Its
//! collections are put in the canonical form of `kore::canonical::order_collections` under the
//! laws the definition's KORE declarations give, and the result is read back as KAST
//! (`kast::convert::Converter`). Which concatenations commute, and which symbols are their units,
//! comes from the hook attributes of the definition's own KORE declarations (`SET.concat` and
//! `MAP.concat` commute, `LIST.concat` does not; kk:t34-collection-values [ruling.kore] (2)(b),
//! kk:t405-hook-attribute [ruling.kore] (2)), never from a symbol's name; no two operands are
//! merged (kk:t35-set-concat-overlap).

use std::collections::HashMap;
use std::fmt;

use crate::definition::ResolvedDefinition;
use crate::kast::{
    Term,
    convert::{Converter, sort_hooks},
};
use crate::kompile::{SortInjector, term_to_kore_from_resolved};
use crate::kore::{
    ast::{Definition, Pattern, Sentence},
    canonical::{CollectionLaws, order_collections},
    query,
};

/// The canonical form of terms of one compiled definition.
#[derive(Clone, Debug)]
pub struct TermCanonicalizer {
    laws: CollectionLaws,
    sort_hooks: HashMap<String, String>,
}

/// Why a term has no canonical form: it does not denote a KORE pattern of the definition, or that
/// pattern does not read back as KAST.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalTermError {
    ToKore(String),
    ToKast(String),
}

impl fmt::Display for CanonicalTermError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ToKore(error) => write!(formatter, "the term denotes no KORE pattern: {error}"),
            Self::ToKast(error) => {
                write!(
                    formatter,
                    "the canonical pattern does not read as KAST: {error}"
                )
            }
        }
    }
}

impl std::error::Error for CanonicalTermError {}

impl TermCanonicalizer {
    /// The canonical form under the laws of `definition`, a compiled definition's KORE text
    /// (`definition.kore`) parsed.
    #[must_use]
    pub fn of(definition: &Definition) -> Self {
        let sorts = query::sentences(
            definition,
            query::Filter {
                kind: Some(query::SentenceKind::Sort),
                ..query::Filter::default()
            },
        );
        let sort_hooks = sort_hooks(sorts.iter().filter_map(|located| {
            let Sentence::SortDeclaration {
                name, attributes, ..
            } = located.sentence
            else {
                return None;
            };
            Some((name.as_str(), query::attribute_string(attributes, "hook")?))
        }));
        Self {
            laws: CollectionLaws::of(definition),
            sort_hooks,
        }
    }

    /// `term`, a term of `resolved`'s module `module`, in canonical form: the KORE pattern it
    /// denotes with its collections ordered, and that pattern read back as KAST. Two terms are
    /// equal by the collection laws exactly where their canonical KAST terms are equal.
    ///
    /// # Errors
    ///
    /// Where the term denotes no KORE pattern of the module (a label it does not declare, a term
    /// of no sort), or the pattern does not read back.
    pub fn canonical(
        &self,
        resolved: &ResolvedDefinition,
        module: &str,
        term: &Term,
    ) -> Result<(Pattern, Term), CanonicalTermError> {
        let to_kore = |error: &dyn fmt::Display| CanonicalTermError::ToKore(error.to_string());
        let injected = SortInjector::new(resolved, module)
            .and_then(|injector| injector.inject_at_top(term))
            .map_err(|error| to_kore(&error))?;
        let mut pattern = term_to_kore_from_resolved(resolved, module, &injected)
            .map_err(|error| to_kore(&error))?;
        order_collections(&mut pattern, &self.laws);
        let term = Converter::new(&self.sort_hooks)
            .convert(&pattern)
            .map_err(|error| CanonicalTermError::ToKast(error.to_string()))?;
        Ok((pattern, term))
    }
}
