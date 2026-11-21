//! Which Definition-IR sentences have a place in the author's source.
//!
//! A sentence has a place exactly when the author wrote it at an item: a rule, equation,
//! simplification, alias, desugar, context or claim, the configuration, a production the author
//! declared, a sort, a subsort, a precedence or associativity declaration, a lexical or layout
//! regex, a context alias, or `raw_k!` text. A sentence KRS derives from other syntax has none,
//! since no item of the author's is the sentence: a token or bracket production KRS generates for
//! a sort, a syntactic list's cons and terminator, the production of a function lifted out of a
//! `let` block or a `k::matches!`, and a `__krs` helper.
//!
//! The emitted K's `// KRS` line (krs-compiler's `emit::annotation`) and the native definition's
//! `Source` attribute (krs-k-rust's adapter) both ask [`DefinitionSentence::has_place`], so the
//! two routes cannot place a sentence differently; the K text writes the line for the rule-like
//! sentences, the configuration and the productions only.

use krs_ir::{
    ItemKind, NodeOrigin, OriginFrame, ProductionAttribute, RangedOriginKind, SourceRange,
    StableItemId,
};

use crate::{DefinitionSentence, ProductionSentence};

impl DefinitionSentence {
    /// Whether the author wrote this sentence at an item ([`crate::place`]). A sentence
    /// without an authored first frame has none, whatever its kind.
    #[must_use]
    pub fn has_place(&self) -> bool {
        if authored_range(self.origin()).is_none() {
            return false;
        }
        match self {
            Self::Production(production) => production_has_place(production),
            Self::Rule(_) => rule_has_place(self.origin()),
            Self::Configuration(configuration) => {
                configuration_item(configuration.origin()).is_some()
            }
            Self::SyntaxSort(_)
            | Self::Subsort(_)
            | Self::Precedence(_)
            | Self::Associativity(_)
            | Self::ContextAlias(_)
            | Self::Lexical(_)
            | Self::Layout(_)
            | Self::Raw(_) => true,
        }
    }
}

/// The range of `origin`'s first frame when it is authored: the file a sentence with a place
/// was written in. Every validated origin stack begins with one.
#[must_use]
pub fn authored_range(origin: &NodeOrigin) -> Option<&SourceRange> {
    match origin.origin().frames().first()? {
        OriginFrame::Ranged {
            kind: RangedOriginKind::Authored,
            range,
            ..
        } => Some(range),
        _ => None,
    }
}

/// Whether the author declared `production`: its Definition-IR frame names a constructor the
/// author wrote, and it is not a syntactic list's cons or terminator, which stand for the
/// `List{..}` family K generates from the list's whole enum rather than for the variant whose
/// name they carry. A production whose frame names no constructor or a generated one (a token or
/// bracket production KRS generates for a sort, the production of a lifted local function, a
/// `__krs` helper) is derived.
#[must_use]
pub fn production_has_place(production: &ProductionSentence) -> bool {
    let Some(id) = crate::definition::sentence_item(production.origin()) else {
        return false;
    };
    if id.item_kind() != ItemKind::Constructor
        || id.is_generated_production()
        || id.item_name().starts_with("__krs")
    {
        return false;
    }
    !production.attributes().iter().any(|attribute| {
        matches!(
            attribute,
            ProductionAttribute::ListCons { .. } | ProductionAttribute::ListTerminator { .. }
        )
    })
}

/// Whether a rule-like sentence with `origin` was written at an item: its Definition-IR frame
/// names the item, and for an equation of a function KRS lifted out of a `let` block or a
/// `k::matches!` (a generated item), the host item it was lifted out of
/// ([`local_function_host`]) is known.
#[must_use]
pub fn rule_has_place(origin: &NodeOrigin) -> bool {
    match crate::definition::sentence_item(origin) {
        None => false,
        Some(id) if id.is_generated_production() => local_function_host(origin).is_some(),
        Some(_) => true,
    }
}

/// The item of the configuration with `origin`: the item of its Definition-IR frame, or, since
/// that frame names none, of the latest earlier frame that does, the configuration struct.
#[must_use]
pub fn configuration_item(origin: &NodeOrigin) -> Option<&StableItemId> {
    crate::definition::sentence_item(origin).or_else(|| latest_item(origin))
}

/// The item of the latest frame of `origin` that names one.
#[must_use]
pub fn latest_item(origin: &NodeOrigin) -> Option<&StableItemId> {
    origin
        .origin()
        .frames()
        .iter()
        .rev()
        .find_map(|frame| match frame {
            OriginFrame::Ranged { item, .. } | OriginFrame::Transformation { item, .. } => {
                item.as_ref()
            }
            OriginFrame::Inserted { .. } => None,
        })
}

/// The item a lifted local function's equation with `origin` was lifted out of: the item of the
/// first macro invocation of its origin, the host's.
#[must_use]
pub fn local_function_host(origin: &NodeOrigin) -> Option<&StableItemId> {
    origin
        .origin()
        .frames()
        .iter()
        .find_map(|frame| match frame {
            OriginFrame::Ranged {
                kind: RangedOriginKind::MacroInvocation,
                item: Some(item),
                ..
            } => Some(item),
            _ => None,
        })
}
