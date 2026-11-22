//! Which Definition-IR sentences have a place in the author's source.
//!
//! A sentence has a place exactly when the author wrote it at an item: a rule, equation,
//! simplification, alias, desugar, context or claim, the configuration, a production the author
//! declared, a sort, a subsort, a precedence or associativity declaration, a lexical or layout
//! regex, a context alias, or `raw_k!` text. A sentence KRS derives from other syntax has none,
//! since no item of the author's is the sentence: a token or bracket production KRS generates for
//! a sort, a syntactic list's cons and terminator, the production of a function lifted out of a
//! `let` block or a `k::matches!`, and a `__krs` helper. Nor does a sentence of KRS's framework
//! package (`KRS-FRAMEWORK`'s `KItem`, `KResult` and their subsort): it is KRS's own scaffolding,
//! which the definition's author did not write.
//!
//! The emitted K's `// KRS` line (krs-compiler's `emit::annotation`) and the native definition's
//! `Source` attribute (krs-k-rust's adapter) both ask [`DefinitionSentence::has_place`], so the
//! two routes cannot place a sentence differently; the K text writes the line for the rule-like
//! sentences, the configuration and the productions only.
//!
//! A place is a file and a span. The IR names a file by its package and its package-relative
//! path ([`krs_ir::SourceFileId`]); [`file_name`] spells it `<cargo package name>/<path>`, as
//! the `// KRS` line does. The path alone would name two files of two packages alike. The span
//! is the authored item the sentence was written at ([`item_span`]), which the collector
//! records with its line and column.

use krs_ir::{
    ItemKind, NodeOrigin, OriginFrame, ProductionAttribute, RangedOriginKind, SourceFileId,
    SourceRange, StableItemId,
};

use crate::{DefinitionSentence, ProductionSentence};

impl DefinitionSentence {
    /// Whether the author wrote this sentence at an item ([`crate::place`]). A sentence
    /// without an authored first frame has none, whatever its kind.
    #[must_use]
    pub fn has_place(&self) -> bool {
        if !authored_by_definition(self.origin()) {
            return false;
        }
        match self {
            Self::Production(production) => production_has_place(production),
            Self::Rule(_) => rule_has_place(self.origin()),
            Self::Configuration(configuration) => configuration_has_place(configuration.origin()),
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

/// The span of the item a sentence with `origin` was written at, for its `Location`: the
/// authored item of its first, authored frame ([`krs_ir::OriginFrame::AuthoredItem`]) when that
/// item is in the frame's file, as `[start_line, start_column, end_line, end_column]` (one-based
/// lines and Unicode-scalar columns, the end just after the item's last character). The item is
/// the innermost the author wrote the sentence's token in: a rule's clause, row or `fn`, a
/// production's variant or struct, a function's item, a sort's or a subsort's entry, a
/// declaration macro's entry; for a function-shorthand equation, the function; for the equation
/// of a lifted local function, its host's clause or function; for a declaration in an attribute
/// (`#[k::precedence(..)]`, `result = ..`), the item the attribute is on, which no item nearer
/// encloses. `None` for a token in no item.
#[must_use]
pub fn item_span(origin: &NodeOrigin) -> Option<[u32; 4]> {
    let token = authored_range(origin)?;
    let (range, start, end) = origin.origin().authored_item()?;
    (range.file == token.file).then(|| {
        [
            start.line(),
            start.scalar_column(),
            end.line(),
            end.scalar_column(),
        ]
    })
}

/// The name of `file`: its Cargo package's name and its package-relative path,
/// `<package>/<path>` (`base-semantics/src/lib.rs`). A composition's packages have distinct
/// names (the planner refuses two of one name), so the name is the file's in that composition.
#[must_use]
pub fn file_name(file: &SourceFileId) -> String {
    format!(
        "{}/{}",
        file.package().cargo_name(),
        file.package_relative_path()
    )
}

/// Whether `origin`'s first frame is authored in a package of the definition's authors: not in
/// KRS's framework package (`cargo_source` `framework`), whose items are KRS's own.
#[must_use]
pub fn authored_by_definition(origin: &NodeOrigin) -> bool {
    authored_range(origin).is_some_and(|range| range.file.package().cargo_source() != "framework")
}

/// Whether the author declared `production`: its Definition-IR frame names a constructor the
/// author wrote, and it is not a syntactic list's cons or terminator, which stand for the
/// `List{..}` family K generates from the list's whole enum rather than for the variant whose
/// name they carry. A production whose frame names no constructor or a generated one (a token or
/// bracket production KRS generates for a sort, the production of a lifted local function, a
/// `__krs` helper) is derived.
#[must_use]
pub fn production_has_place(production: &ProductionSentence) -> bool {
    if !authored_by_definition(production.origin()) {
        return false;
    }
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
    if !authored_by_definition(origin) {
        return false;
    }
    match crate::definition::sentence_item(origin) {
        None => false,
        Some(id) if id.is_generated_production() => local_function_host(origin).is_some(),
        Some(_) => true,
    }
}

/// Whether the configuration with `origin` was written by the definition's author, at its
/// struct ([`configuration_item`]).
#[must_use]
pub fn configuration_has_place(origin: &NodeOrigin) -> bool {
    authored_by_definition(origin) && configuration_item(origin).is_some()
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
            OriginFrame::Inserted { .. } | OriginFrame::AuthoredItem { .. } => None,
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
