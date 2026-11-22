//! The authored items of one source file, which a node's [`OriginFrame::AuthoredItem`] names.
//!
//! An authored token belongs to the innermost item the author wrote it in. The items of a file
//! are its Rust items (through inline modules), with their outer attributes and doc comments,
//! which Rust's grammar makes part of the item; each enum variant, impl item and trait item, with
//! its attributes; each outer attribute on its own; and each entry of a KRS declaration macro:
//! the tokens of a `rules!`, `claims!` or `patterns!` clause, an `equations!` row, or a `sorts!`,
//! `precedence!`, `associativity!`, `lexical!` or `layout!` entry, up to and including the `;`
//! that ends it. A clause's and a row's entry is the shared parser's `source_range` of it. A
//! `raw_k!` invocation is one item: its text is one sentence, which the invocation holds whole.
//!
//! [`OriginFrame::AuthoredItem`]: krs_ir::OriginFrame::AuthoredItem

use krs_ir::{ByteRange, LineIndex, Position, SourceFileId, SourceRange};
use krs_syntax::TokenRange;
use krs_syntax::surface::{FunctionMacro, Invocation, InvocationKind, InvocationNode};
use proc_macro2::{TokenStream, TokenTree};
use syn::{Attribute, ImplItem, Item, TraitItem};

/// One authored item of a file: its byte range and the line/column of its two ends.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ItemExtent {
    pub(super) range: SourceRange,
    pub(super) start: Position,
    pub(super) end: Position,
}

/// The authored items of `syntax`, a parse of the file `file` whose lines `line_index` indexes,
/// and of the KRS declaration macros `discovered` in it. An item whose ends name no bytes of the
/// file (a span without a location) is not recorded: a token in it then has no item rather than
/// a wrong one.
pub(super) fn item_extents(
    syntax: &syn::File,
    discovered: &[Invocation<'_>],
    file: &SourceFileId,
    line_index: &LineIndex,
) -> Vec<ItemExtent> {
    let mut ranges = Vec::new();
    module_items(&syntax.items, &mut ranges);
    for invocation in discovered {
        let InvocationKind::Function { entry, tokens, .. } = &invocation.kind else {
            continue;
        };
        if declaration_macro(*entry)
            && matches!(
                invocation.node,
                InvocationNode::Item(_)
                    | InvocationNode::ImplItem(_)
                    | InvocationNode::TraitItem(_)
            )
        {
            entries(tokens.clone(), &mut ranges);
        }
    }
    let mut extents = ranges
        .into_iter()
        .filter_map(|range| extent(range, file, line_index))
        .collect::<Vec<_>>();
    extents.sort_by_key(|extent| (extent.range.start_byte, extent.range.end_byte));
    extents.dedup();
    extents
}

/// The innermost of `extents` that contains `range`: the item a token at `range` was written in.
pub(super) fn innermost<'a>(
    extents: &'a [ItemExtent],
    range: &SourceRange,
) -> Option<&'a ItemExtent> {
    extents
        .iter()
        .filter(|extent| {
            extent.range.file == range.file
                && extent.range.start_byte <= range.start_byte
                && range.end_byte <= extent.range.end_byte
        })
        .min_by_key(|extent| extent.range.end_byte - extent.range.start_byte)
}

/// The function-like macros whose body is a list of declarations, each ended by `;`.
const fn declaration_macro(entry: FunctionMacro) -> bool {
    matches!(
        entry,
        FunctionMacro::Rules
            | FunctionMacro::Claims
            | FunctionMacro::Patterns
            | FunctionMacro::Equations
            | FunctionMacro::Sorts
            | FunctionMacro::FrameworkSorts
            | FunctionMacro::Precedence
            | FunctionMacro::Associativity
            | FunctionMacro::Lexical
            | FunctionMacro::Layout
    )
}

fn module_items(items: &[Item], ranges: &mut Vec<TokenRange>) {
    for item in items {
        ranges.extend(TokenRange::for_tokens(item).ok());
        attributes(item_attributes(item), ranges);
        match item {
            Item::Enum(item) => {
                for variant in &item.variants {
                    ranges.extend(TokenRange::for_tokens(variant).ok());
                    attributes(&variant.attrs, ranges);
                }
            }
            Item::Impl(item) => {
                for member in &item.items {
                    ranges.extend(TokenRange::for_tokens(member).ok());
                    attributes(impl_item_attributes(member), ranges);
                }
            }
            Item::Trait(item) => {
                for member in &item.items {
                    ranges.extend(TokenRange::for_tokens(member).ok());
                    attributes(trait_item_attributes(member), ranges);
                }
            }
            Item::Mod(module) => {
                if let Some((_, nested)) = &module.content {
                    module_items(nested, ranges);
                }
            }
            _ => {}
        }
    }
}

fn attributes(attributes: &[Attribute], ranges: &mut Vec<TokenRange>) {
    for attribute in attributes {
        ranges.extend(TokenRange::for_tokens(attribute).ok());
    }
}

/// Each `;`-ended run of `body`'s top-level tokens, the `;` included; a last run without one
/// ends at its last token. A group is one token, so a `;` inside braces ends nothing.
fn entries(body: TokenStream, ranges: &mut Vec<TokenRange>) {
    let mut first = None;
    let mut last = None;
    for tree in body {
        let (open, close) = match &tree {
            TokenTree::Group(group) => (group.span_open(), group.span_close()),
            tree => (tree.span(), tree.span()),
        };
        first.get_or_insert(open);
        last = Some(close);
        if matches!(&tree, TokenTree::Punct(punct) if punct.as_char() == ';')
            && let Some(start) = first.take()
        {
            ranges.push(TokenRange::new(start, close));
        }
    }
    if let (Some(start), Some(end)) = (first, last) {
        ranges.push(TokenRange::new(start, end));
    }
}

fn extent(range: TokenRange, file: &SourceFileId, line_index: &LineIndex) -> Option<ItemExtent> {
    let start = Position::from_proc_macro2(range.start()).ok()?;
    let end = Position::from_proc_macro2(range.end()).ok()?;
    let start_byte = line_index.position_to_byte(start).ok()?;
    let end_byte = line_index.position_to_byte(end).ok()?;
    let range =
        SourceRange::from_byte_range(file.clone(), ByteRange::new(start_byte, end_byte).ok()?)
            .ok()?;
    Some(ItemExtent { range, start, end })
}

const fn item_attributes(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(item) => item.attrs.as_slice(),
        Item::Enum(item) => item.attrs.as_slice(),
        Item::ExternCrate(item) => item.attrs.as_slice(),
        Item::Fn(item) => item.attrs.as_slice(),
        Item::ForeignMod(item) => item.attrs.as_slice(),
        Item::Impl(item) => item.attrs.as_slice(),
        Item::Macro(item) => item.attrs.as_slice(),
        Item::Mod(item) => item.attrs.as_slice(),
        Item::Static(item) => item.attrs.as_slice(),
        Item::Struct(item) => item.attrs.as_slice(),
        Item::Trait(item) => item.attrs.as_slice(),
        Item::TraitAlias(item) => item.attrs.as_slice(),
        Item::Type(item) => item.attrs.as_slice(),
        Item::Union(item) => item.attrs.as_slice(),
        Item::Use(item) => item.attrs.as_slice(),
        _ => &[],
    }
}

const fn impl_item_attributes(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(item) => item.attrs.as_slice(),
        ImplItem::Fn(item) => item.attrs.as_slice(),
        ImplItem::Type(item) => item.attrs.as_slice(),
        ImplItem::Macro(item) => item.attrs.as_slice(),
        _ => &[],
    }
}

const fn trait_item_attributes(item: &TraitItem) -> &[Attribute] {
    match item {
        TraitItem::Const(item) => item.attrs.as_slice(),
        TraitItem::Fn(item) => item.attrs.as_slice(),
        TraitItem::Type(item) => item.attrs.as_slice(),
        TraitItem::Macro(item) => item.attrs.as_slice(),
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use krs_ir::{LineIndex, PackageId, Sha256Digest, SourceFileId, SourceRange};

    use super::{innermost, item_extents};
    use crate::facade::FacadeAliases;

    const SOURCE: &str = "use crate as k;

k::sorts! {
    Nat;
    impl Val for Nat;
}

/// The numbers.
#[k::constructors(sort = Nat, result = KResult)]
pub enum NatSyntax {
    #[k::syntax(\"z\")]
    Z(),
    #[k::precedence(right (S))]
    S { n: Nat },
}

k::rules! {
    for Machine;

    /// Count down.
    count_down: {
        k: [Run(S(n))],
    } => {
        k: [Run(n)],
    };
    stop: Run(Z()) => Done;
}

k::associativity! {
    left: additive;
    right: seq;
}

impl Machine {
    #[k::init]
    pub fn init(pgm: State) -> Self {
        Self { k: k::k![pgm] }
    }
}
";

    /// The item each token is in, as `(line, column, line, column)` and its text.
    fn item_of(token: &str, occurrence: usize) -> ((u32, u32, u32, u32), String) {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let syntax = syn::parse_file(SOURCE).unwrap();
        let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
        let file = SourceFileId::new(
            PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
            "src/lib.rs",
            Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        let extents = item_extents(&syntax, &discovered, &file, &LineIndex::new(SOURCE));
        let start = SOURCE.match_indices(token).nth(occurrence).unwrap().0;
        let range = SourceRange::new(
            file,
            u32::try_from(start).unwrap(),
            u32::try_from(start + token.len()).unwrap(),
        )
        .unwrap();
        let item = innermost(&extents, &range).unwrap();
        (
            (
                item.start.line(),
                item.start.scalar_column(),
                item.end.line(),
                item.end.scalar_column(),
            ),
            SOURCE[item.range.start_byte as usize..item.range.end_byte as usize].to_owned(),
        )
    }

    /// A token's item is the innermost authored item holding it: a declaration macro's entry
    /// (its `;` included, a clause's doc comment too), an enum variant with its attributes, a
    /// KRS attribute that declares on its own, an impl item, or an item with its doc comment.
    #[test]
    fn a_token_s_item_is_the_innermost_authored_item_holding_it() {
        assert_eq!(item_of("Nat", 0), ((4, 5, 4, 9), "Nat;".to_owned()));
        assert_eq!(
            item_of("Nat", 1),
            ((5, 5, 5, 22), "impl Val for Nat;".to_owned())
        );
        let (span, text) = item_of("count_down", 0);
        assert_eq!(span, (20, 5, 25, 7));
        assert!(
            text.starts_with("/// Count down.\n    count_down: {"),
            "{text}"
        );
        assert!(text.ends_with("};"), "{text}");
        assert_eq!(
            item_of("stop", 0),
            ((26, 5, 26, 28), "stop: Run(Z()) => Done;".to_owned())
        );
        assert_eq!(
            item_of("Z", 0),
            ((11, 5, 12, 8), "#[k::syntax(\"z\")]\n    Z()".to_owned())
        );
        assert_eq!(
            item_of("right (S)", 0),
            ((13, 5, 13, 32), "#[k::precedence(right (S))]".to_owned())
        );
        assert_eq!(
            item_of("left: additive", 0),
            ((30, 5, 30, 20), "left: additive;".to_owned())
        );
        let (span, text) = item_of("init", 1);
        assert_eq!(span, (35, 5, 38, 6));
        assert!(text.starts_with("#[k::init]\n    pub fn init"), "{text}");
        let (span, text) = item_of("NatSyntax", 0);
        assert_eq!(span, (8, 1, 15, 2));
        assert!(
            text.starts_with("/// The numbers.\n#[k::constructors"),
            "{text}"
        );
    }
}
