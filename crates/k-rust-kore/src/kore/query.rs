//! Questions about a KORE definition that a script asks in one call: its sentences by kind,
//! module and attribute; its symbols by attribute or hook; its axioms by attribute or label; its
//! claims; its cells; and its collection sorts. And one question about a pattern alone: the heads
//! it applies ([`applied_symbols`]). And one about a sentence alone: the K source span its
//! `Source` and `Location` attributes state ([`source_location`]).
//!
//! Every answer reads only the definition's written text: a declaration, its sorts and its
//! attributes as KORE writes them. Nothing is inferred from how a frontend names things, and
//! where the text does not state a fact, the answer does not contain it. Each answer has a JSON
//! form ([`located_node`] and the `*_node` functions) whose sentences are the
//! [`super::definition_json`] form.

use crate::json_tree::Node;
use crate::names::KoreAttribute;

use super::ast::{Attributes, Definition, Pattern, Sentence, Sort};
use super::definition_json::sentence_node;
use super::json::sort_node;
use super::parser::SentenceLines;

/// A sentence of a definition, with the module that holds it and its index there.
#[derive(Clone, Copy, Debug)]
pub struct Located<'a> {
    pub module: &'a str,
    /// The module's position among the definition's modules.
    pub module_position: usize,
    pub index: usize,
    pub sentence: &'a Sentence,
}

/// The kinds of sentence, as [`super::definition_json`] tags them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SentenceKind {
    Import,
    Sort,
    Symbol,
    Alias,
    Axiom,
    Claim,
}

impl SentenceKind {
    #[must_use]
    pub fn of(sentence: &Sentence) -> Self {
        match sentence {
            Sentence::Import { .. } => Self::Import,
            Sentence::SortDeclaration { .. } => Self::Sort,
            Sentence::SymbolDeclaration { .. } => Self::Symbol,
            Sentence::AliasDeclaration { .. } => Self::Alias,
            Sentence::Axiom { .. } => Self::Axiom,
            Sentence::Claim { .. } => Self::Claim,
        }
    }

    /// The kind a [`super::definition_json`] tag names.
    #[must_use]
    pub fn from_tag(tag: &str) -> Option<Self> {
        Some(match tag {
            "Import" => Self::Import,
            "Sort" => Self::Sort,
            "Symbol" => Self::Symbol,
            "Alias" => Self::Alias,
            "Axiom" => Self::Axiom,
            "Claim" => Self::Claim,
            _ => return None,
        })
    }
}

/// Which sentences [`sentences`] answers: each given condition must hold.
#[derive(Clone, Copy, Debug, Default)]
pub struct Filter<'a> {
    pub kind: Option<SentenceKind>,
    pub module: Option<&'a str>,
    /// The sentence has an attribute of this KORE name (`hook`, `label`, `cell`, ...).
    pub attribute: Option<&'a str>,
    /// The sentence's `hook` attribute is this string.
    pub hook: Option<&'a str>,
    /// The sentence's `label` attribute is this string.
    pub label: Option<&'a str>,
    /// The sentence's `label` attribute is this string qualified by the name of one of the
    /// definition's modules, `<M>.<label>`, as kompile writes a rule's label (the declaring
    /// module's name, a dot, the label the rule gives). The part after `<M>.` must be exactly
    /// this string: `t13` selects no `M.t13-rest`, and `b` selects no `M.a.b` unless `M.a` is a
    /// module's name. A label written with no module qualifier is not selected (the `label`
    /// condition selects it), so the two conditions select disjoint sentences.
    pub label_unqualified: Option<&'a str>,
    /// A symbol declaration this name names ([`SymbolNameFilter`]); no sentence of another kind.
    pub name: Option<SymbolNameFilter<'a>>,
}

/// The names [`Filter::name`] selects a symbol declaration by: the declaration is selected when
/// `name` is
///
/// - its KORE symbol name (`LblticketClaim`), or
/// - the string of its `symbol'Kywd'` attribute ([`KoreAttribute::Symbol`], K's `symbol`
///   attribute, which kompile writes `symbol'Kywd'{}("ticketClaim")` holding the K label), or
/// - the K label its KORE symbol name decodes to under `decode_label`.
///
/// K's identifier encoding is the frontend's business, not KORE's, so the caller supplies the
/// decoder (`k_rust::kast::identifier::decode_label`); it answers `None` for a name that decodes
/// to no label. Without one, the first two forms alone select.
#[derive(Clone, Copy, Debug)]
pub struct SymbolNameFilter<'a> {
    pub name: &'a str,
    pub decode_label: Option<fn(&str) -> Option<String>>,
}

impl SymbolNameFilter<'_> {
    /// Whether `sentence` is a symbol declaration this filter's name names.
    #[must_use]
    pub fn admits(&self, sentence: &Sentence) -> bool {
        let Sentence::SymbolDeclaration {
            symbol, attributes, ..
        } = sentence
        else {
            return false;
        };
        symbol.name == self.name
            || attribute_string(attributes, KoreAttribute::Symbol.as_str()) == Some(self.name)
            || self
                .decode_label
                .is_some_and(|decode| decode(&symbol.name).as_deref() == Some(self.name))
    }
}

/// The sentences of `definition` that `filter` admits, in module and sentence order.
#[must_use]
pub fn sentences<'a>(definition: &'a Definition, filter: Filter<'_>) -> Vec<Located<'a>> {
    let module_names = filter.label_unqualified.map(|_| {
        definition
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect::<std::collections::HashSet<_>>()
    });
    definition
        .modules
        .iter()
        .enumerate()
        .filter(|(_, module)| filter.module.is_none_or(|name| module.name == name))
        .flat_map(|(module_position, module)| {
            module
                .sentences
                .iter()
                .enumerate()
                .map(move |(index, sentence)| Located {
                    module: &module.name,
                    module_position,
                    index,
                    sentence,
                })
        })
        .filter(|located| {
            let attributes = sentence_attributes(located.sentence);
            filter
                .kind
                .is_none_or(|kind| SentenceKind::of(located.sentence) == kind)
                && filter
                    .attribute
                    .is_none_or(|key| attribute(attributes, key).is_some())
                && filter
                    .hook
                    .is_none_or(|hook| attribute_string(attributes, "hook") == Some(hook))
                && filter
                    .label
                    .is_none_or(|label| attribute_string(attributes, "label") == Some(label))
                && filter.label_unqualified.is_none_or(|label| {
                    attribute_string(attributes, "label")
                        .and_then(|written| written.strip_suffix(label))
                        .and_then(|qualifier| qualifier.strip_suffix('.'))
                        .is_some_and(|module| {
                            module_names
                                .as_ref()
                                .is_some_and(|names| names.contains(module))
                        })
                })
                && filter.name.is_none_or(|name| name.admits(located.sentence))
        })
        .collect()
}

/// Where a sentence was written in the K source it was compiled from, as its `Source` and
/// `Location` attributes state ([`source_location`]): the span of the production or rule, its
/// four numbers exactly as the attribute writes them (lines and columns numbered from 1). Whether
/// the end column names the span's last character or the one after it is the writer's, and is
/// not read here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceLocation<'a> {
    /// The file the `Source` attribute names, where it is written well formed.
    pub source: Option<&'a str>,
    pub start_line: u32,
    pub start_column: u32,
    pub end_line: u32,
    pub end_column: u32,
}

/// The K source span `attributes` state: the `Location` attribute
/// ([`KoreAttribute::Location`]) written `Location(<startLine>,<startColumn>,<endLine>,<endColumn>)`
/// with four unsigned decimal numbers, and the `Source` attribute ([`KoreAttribute::Source`])
/// written `Source(<path>)`, the forms kompile writes them in. `None` when the `Location`
/// attribute is absent or written otherwise; a `Source` attribute absent or written otherwise
/// leaves [`SourceLocation::source`] `None`.
#[must_use]
pub fn source_location(attributes: &Attributes) -> Option<SourceLocation<'_>> {
    let span = attribute_string(attributes, KoreAttribute::Location.as_str())?
        .strip_prefix("Location(")?
        .strip_suffix(')')?;
    let mut numbers = span.split(',').map(|number| {
        if number.is_empty() || !number.bytes().all(|byte| byte.is_ascii_digit()) {
            return None;
        }
        number.parse::<u32>().ok()
    });
    let mut next = || numbers.next().flatten();
    let (start_line, start_column, end_line, end_column) = (next()?, next()?, next()?, next()?);
    if numbers.next().is_some() {
        return None;
    }
    let source = attribute_string(attributes, KoreAttribute::Source.as_str())
        .and_then(|source| source.strip_prefix("Source(")?.strip_suffix(')'));
    Some(SourceLocation {
        source,
        start_line,
        start_column,
        end_line,
        end_column,
    })
}

/// The JSON of a [`SourceLocation`]: `{"source", "startLine", "startColumn", "endLine",
/// "endColumn"}`, `source` `null` where it is not written.
#[must_use]
pub fn source_location_node(location: &SourceLocation<'_>) -> Node {
    Node::Object(vec![
        (
            "source".to_owned(),
            location
                .source
                .map_or(Node::Null, |source| Node::String(source.to_owned())),
        ),
        (
            "startLine".to_owned(),
            Node::Number(location.start_line.to_string()),
        ),
        (
            "startColumn".to_owned(),
            Node::Number(location.start_column.to_string()),
        ),
        (
            "endLine".to_owned(),
            Node::Number(location.end_line.to_string()),
        ),
        (
            "endColumn".to_owned(),
            Node::Number(location.end_column.to_string()),
        ),
    ])
}

/// The attributes of `sentence`.
#[must_use]
pub fn sentence_attributes(sentence: &Sentence) -> &Attributes {
    match sentence {
        Sentence::Import { attributes, .. }
        | Sentence::SortDeclaration { attributes, .. }
        | Sentence::SymbolDeclaration { attributes, .. }
        | Sentence::AliasDeclaration { attributes, .. }
        | Sentence::Axiom { attributes, .. }
        | Sentence::Claim { attributes, .. } => attributes,
    }
}

/// The attributes of `sentence`, to change.
pub fn sentence_attributes_mut(sentence: &mut Sentence) -> &mut Attributes {
    match sentence {
        Sentence::Import { attributes, .. }
        | Sentence::SortDeclaration { attributes, .. }
        | Sentence::SymbolDeclaration { attributes, .. }
        | Sentence::AliasDeclaration { attributes, .. }
        | Sentence::Axiom { attributes, .. }
        | Sentence::Claim { attributes, .. } => attributes,
    }
}

/// The patterns `sentence` writes, in order: an alias's left and right sides, or an axiom's or
/// claim's pattern, then its attributes.
#[must_use]
pub fn sentence_patterns(sentence: &Sentence) -> Vec<&Pattern> {
    match sentence {
        Sentence::Import { attributes, .. }
        | Sentence::SortDeclaration { attributes, .. }
        | Sentence::SymbolDeclaration { attributes, .. } => attributes.0.iter().collect(),
        Sentence::AliasDeclaration {
            left,
            right,
            attributes,
            ..
        } => {
            let mut patterns = vec![left.as_ref(), right.as_ref()];
            patterns.extend(attributes.0.iter());
            patterns
        }
        Sentence::Axiom {
            pattern,
            attributes,
            ..
        }
        | Sentence::Claim {
            pattern,
            attributes,
            ..
        } => {
            let mut patterns = vec![pattern.as_ref()];
            patterns.extend(attributes.0.iter());
            patterns
        }
    }
}

/// [`sentence_patterns`], to change.
pub fn sentence_patterns_mut(sentence: &mut Sentence) -> Vec<&mut Pattern> {
    match sentence {
        Sentence::Import { attributes, .. }
        | Sentence::SortDeclaration { attributes, .. }
        | Sentence::SymbolDeclaration { attributes, .. } => attributes.0.iter_mut().collect(),
        Sentence::AliasDeclaration {
            left,
            right,
            attributes,
            ..
        } => {
            let mut patterns = vec![left.as_mut(), right.as_mut()];
            patterns.extend(attributes.0.iter_mut());
            patterns
        }
        Sentence::Axiom {
            pattern,
            attributes,
            ..
        }
        | Sentence::Claim {
            pattern,
            attributes,
            ..
        } => {
            let mut patterns = vec![pattern.as_mut()];
            patterns.extend(attributes.0.iter_mut());
            patterns
        }
    }
}

/// The first attribute of `attributes` that is an application of the KORE name `key`.
#[must_use]
pub fn attribute<'a>(attributes: &'a Attributes, key: &str) -> Option<&'a Pattern> {
    attributes.0.iter().find(
        |pattern| matches!(pattern, Pattern::Application { symbol, .. } if symbol.name == key),
    )
}

/// The string the attribute `key` holds, where it is written with one string argument
/// (`hook{}("INT.add")`, `label{}("IMP.plus")`), and the string is UTF-8.
#[must_use]
pub fn attribute_string<'a>(attributes: &'a Attributes, key: &str) -> Option<&'a str> {
    match attribute(attributes, key)? {
        Pattern::Application { arguments, .. } => match arguments.as_slice() {
            [Pattern::String(value)] => value.as_utf8().ok(),
            _ => None,
        },
        _ => None,
    }
}

/// The distinct names of the heads `pattern` applies anywhere in it (plainly or as an associative
/// application, under binders and in the operands of every connective), sorted. A head is a
/// symbol or an alias: the pattern alone does not tell which a name declares. A domain value's
/// text and a string literal apply nothing.
#[must_use]
pub fn applied_symbols(pattern: &Pattern) -> std::collections::BTreeSet<&str> {
    let mut names = std::collections::BTreeSet::new();
    let mut pending = vec![pattern];
    // Invariant: `names` holds the heads of every node popped so far, and `pending` holds the
    // nodes not yet popped whose parents were; each node of `pattern` is popped once.
    while let Some(pattern) = pending.pop() {
        if let Pattern::Application { symbol, .. }
        | Pattern::AssociativeApplication { symbol, .. } = pattern
        {
            names.insert(symbol.name.as_str());
        }
        pending.extend(super::walk::children(pattern));
    }
    names
}

/// The symbols declared with the attribute `cell`, the attribute that declares a cell's symbol
/// in the KORE frontends write. A definition with none declares no cells, and the answer is
/// empty.
///
/// The `cellName` and `topcell` attributes are read where they are written; a frontend that does
/// not write them (krust writes `cell` alone) leaves them absent from the answer, and the
/// cell's label is then only its symbol's name.
#[must_use]
pub fn cells(definition: &Definition) -> Vec<Cell<'_>> {
    sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Symbol),
            attribute: Some("cell"),
            ..Filter::default()
        },
    )
    .into_iter()
    .map(|located| {
        let attributes = sentence_attributes(located.sentence);
        Cell {
            located,
            cell_name: attribute_string(attributes, "cellName"),
            topcell: attribute(attributes, "topcell").is_some(),
        }
    })
    .collect()
}

/// A cell's symbol declaration ([`cells`]).
#[derive(Clone, Copy, Debug)]
pub struct Cell<'a> {
    pub located: Located<'a>,
    /// The `cellName` attribute's string, where it is written.
    pub cell_name: Option<&'a str>,
    /// Whether the `topcell` attribute is written.
    pub topcell: bool,
}

/// The collection sorts of K's domains, by the hook their declarations write, with the hook of
/// each role's symbol: `domains.md` declares `Map` with `hook(MAP.Map)` (line 218) and its
/// `MAP.concat`, `MAP.unit` and `MAP.element` productions, `RangeMap` (493) with
/// `RANGEMAP.elementRng` as its element, `Set` (700) and `List` (914) likewise.
pub const COLLECTION_HOOKS: [CollectionHooks; 4] = [
    CollectionHooks {
        sort: "LIST.List",
        concat: "LIST.concat",
        unit: "LIST.unit",
        element: "LIST.element",
    },
    CollectionHooks {
        sort: "MAP.Map",
        concat: "MAP.concat",
        unit: "MAP.unit",
        element: "MAP.element",
    },
    CollectionHooks {
        sort: "RANGEMAP.RangeMap",
        concat: "RANGEMAP.concat",
        unit: "RANGEMAP.unit",
        element: "RANGEMAP.elementRng",
    },
    CollectionHooks {
        sort: "SET.Set",
        concat: "SET.concat",
        unit: "SET.unit",
        element: "SET.element",
    },
];

/// The hook of a collection sort and the hooks of its role symbols ([`COLLECTION_HOOKS`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CollectionHooks {
    pub sort: &'static str,
    pub concat: &'static str,
    pub unit: &'static str,
    pub element: &'static str,
}

/// The sorts declared with a collection hook ([`COLLECTION_HOOKS`]), each with the symbols of
/// its roles and the cell symbols it collects.
///
/// A role's symbols are read from both places a text writes them: the sort's own `element`,
/// `concat` and `unit` attributes, each naming a symbol, and the declared symbols of that result
/// sort whose `hook` is the role's. A collection's cell symbols are the symbols declared with
/// `cell` whose result sort is an argument sort of one of its element symbols: the cells a
/// `<account multiplicity="*" type="Map">` collects. A text that writes none of these facts
/// leaves the corresponding lists empty.
#[must_use]
pub fn collections<'a>(definition: &'a Definition) -> Vec<Collection<'a>> {
    let symbols = sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Symbol),
            ..Filter::default()
        },
    );
    let declaration = |name: &str| {
        symbols
            .iter()
            .copied()
            .find(|located| symbol_name(located.sentence) == Some(name))
    };
    let cell_symbols = cells(definition);
    sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Sort),
            ..Filter::default()
        },
    )
    .into_iter()
    .filter_map(|located| {
        let Sentence::SortDeclaration {
            name, attributes, ..
        } = located.sentence
        else {
            return None;
        };
        let hook = attribute_string(attributes, "hook")?;
        let hooks = COLLECTION_HOOKS.iter().find(|hooks| hooks.sort == hook)?;
        let role = |attribute_key: &str, role_hook: &str| {
            let mut found = Vec::<Located<'a>>::new();
            let mut add = |candidate: Located<'a>| {
                if !found
                    .iter()
                    .any(|known| known.module == candidate.module && known.index == candidate.index)
                {
                    found.push(candidate);
                }
            };
            if let Some(Pattern::Application { arguments, .. }) =
                attribute(attributes, attribute_key)
                && let [Pattern::Application { symbol, .. }] = arguments.as_slice()
                && let Some(declared) = declaration(&symbol.name)
            {
                add(declared);
            }
            for candidate in &symbols {
                if let Sentence::SymbolDeclaration {
                    result_sort,
                    attributes: symbol_attributes,
                    ..
                } = candidate.sentence
                    && sort_is(result_sort, name)
                    && attribute_string(symbol_attributes, "hook") == Some(role_hook)
                {
                    add(*candidate);
                }
            }
            found
        };
        let elements = role("element", hooks.element);
        let element_arguments = elements
            .iter()
            .filter_map(|element| match element.sentence {
                Sentence::SymbolDeclaration { argument_sorts, .. } => Some(argument_sorts),
                _ => None,
            })
            .flatten()
            .collect::<Vec<_>>();
        let collected = cell_symbols
            .iter()
            .copied()
            .filter(|cell| match cell.located.sentence {
                Sentence::SymbolDeclaration { result_sort, .. } => {
                    element_arguments.contains(&result_sort)
                }
                _ => false,
            })
            .collect();
        Some(Collection {
            located,
            hook,
            cell_collection: cell_collection_parts(definition, name)
                .filter(|parts| parts.hook != CellCollectionHook::List),
            concat: role("concat", hooks.concat),
            unit: role("unit", hooks.unit),
            element: elements,
            cells: collected,
        })
    })
    .collect()
}

/// The parts of kk:t405-hook-attribute [ruling.kore] (5)'s reader test of a cell collection's
/// sort, read from the written text at the sort declared as `name`, or `None` when the sort is not
/// declared with `hook{}("SET.Set")`, `hook{}("MAP.Map")` or `hook{}("LIST.List")`.
///
/// The test is stated at the two hooks `SET.Set` and `MAP.Map` ([`cell_collection_sort`] reads it
/// there alone). A `LIST.List` sort is read by the same parts with the element read as at
/// `SET.Set`: a list of cells is a cell collection of `C` when (a) a cell symbol holds the sort as
/// its one argument and (b) the symbol its `element{}()` attribute names is declared at `(C)`, `C`
/// the result sort of a cell symbol, which is what the text states of a multiplicity-`*` cell
/// whose collection is a `List` (k-tutorial 17_cell_multiplicity/README.md:82-92: the cell is the
/// only child of its parent, which holds the collection; each element is one instance).
///
/// The test reads the sort's declaration and the declaration of the collection's element. The
/// `element{}()` key states no sentence of its own (kk:t794-collection-sort-keys): the element
/// is the symbol it names where that carries a hook, else the one symbol at the sort hooked with
/// the element's hook ([`CellCollectionParts::element`]). In a valid KORE text each is the one declaration of its name: "No sort,
/// symbol, or alias may be declared more than once" (`kore-syntax.md`, "Validity", 3). A sort
/// declared more than once makes the text invalid, and has no parts here (`None`), as an
/// undeclared sort has none, so [`cell_collection_sort`] answers `false` for it; the query does
/// not refuse such a text. A symbol declared more than once is read at its first declaration.
#[must_use]
pub fn cell_collection_parts<'a>(
    definition: &'a Definition,
    name: &str,
) -> Option<CellCollectionParts<'a>> {
    let declarations = sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Sort),
            ..Filter::default()
        },
    )
    .into_iter()
    .filter_map(|located| match located.sentence {
        Sentence::SortDeclaration {
            name: declared,
            attributes,
            ..
        } if declared == name => Some(attributes),
        _ => None,
    })
    .collect::<Vec<_>>();
    let [attributes] = declarations.as_slice() else {
        return None;
    };
    let hook = match attribute_string(attributes, "hook")? {
        "SET.Set" => CellCollectionHook::Set,
        "MAP.Map" => CellCollectionHook::Map,
        "LIST.List" => CellCollectionHook::List,
        _ => return None,
    };
    let cell_symbols = cells(definition);
    let signature = |located: Located<'a>| match located.sentence {
        Sentence::SymbolDeclaration {
            argument_sorts,
            result_sort,
            ..
        } => Some((argument_sorts, result_sort)),
        _ => None,
    };
    let collection_cells = cell_symbols
        .iter()
        .copied()
        .filter(|cell| {
            signature(cell.located).is_some_and(|(arguments, _)| {
                matches!(arguments.as_slice(), [argument] if sort_is(argument, name))
            })
        })
        .collect();
    // The collection's element is a symbol at the sort hooked with the element's hook: the
    // `element{}()` key states no sentence of its own (kk:t794-collection-sort-keys). The symbol
    // the key names is the element where it carries a hook (a hook other than the role's own
    // makes the text no collection a backend loads); where it carries none, the one symbol whose
    // result sort is the sort and whose hook is the element's is; where there is none or
    // several, no symbol is, and no cell is an instance of the collection.
    let symbol_declarations = sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Symbol),
            ..Filter::default()
        },
    );
    let hook_of = |located: &Located<'a>| match located.sentence {
        Sentence::SymbolDeclaration { attributes, .. } => attribute_string(attributes, "hook"),
        _ => None,
    };
    let named = match attribute(attributes, "element") {
        Some(Pattern::Application { arguments, .. }) => match arguments.as_slice() {
            [Pattern::Application { symbol, .. }] => symbol_declarations
                .iter()
                .find(|located| symbol_name(located.sentence) == Some(symbol.name.as_str()))
                .copied(),
            _ => None,
        },
        _ => None,
    };
    let element = match named {
        Some(named) if hook_of(&named).is_some() => Some(named),
        _ => {
            let element_hook = match hook {
                CellCollectionHook::Set => "SET.element",
                CellCollectionHook::Map => "MAP.element",
                CellCollectionHook::List => "LIST.element",
            };
            let mut hooked = symbol_declarations.iter().copied().filter(|located| {
                hook_of(located) == Some(element_hook)
                    && matches!(
                        located.sentence,
                        Sentence::SymbolDeclaration { result_sort, .. } if sort_is(result_sort, name)
                    )
            });
            match (hooked.next(), hooked.next()) {
                (Some(one), None) => Some(one),
                _ => None,
            }
        }
    };
    let instances = element
        .and_then(signature)
        .map(|(element_arguments, _)| {
            cell_symbols
                .iter()
                .copied()
                .filter_map(|cell| {
                    let (cell_arguments, cell_result) = signature(cell.located)?;
                    match (hook, element_arguments.as_slice()) {
                        (CellCollectionHook::Set | CellCollectionHook::List, [instance])
                            if instance == cell_result =>
                        {
                            Some(Instance {
                                cell,
                                key_cell: None,
                            })
                        }
                        (CellCollectionHook::Map, [key, instance]) if instance == cell_result => {
                            Some(Instance {
                                cell,
                                key_cell: Some(cell_arguments.first() == Some(key)),
                            })
                        }
                        _ => None,
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    Some(CellCollectionParts {
        hook,
        collection_cells,
        element,
        instances,
    })
}

/// [`cell_collection_parts`]: what the written text holds of each part of the test.
#[derive(Clone, Debug)]
pub struct CellCollectionParts<'a> {
    /// The sort's collection hook.
    pub hook: CellCollectionHook,
    /// (a) The symbols declared with `cell{}()` whose argument sorts are exactly `(S)`, the sort
    /// itself: the collection cells. A cell of multiplicity `*` "must be the only child of its
    /// parent cell" (k-tutorial 17_cell_multiplicity/README.md:82-83), so the collection is its
    /// parent cell's one argument; a cell symbol with the sort among several arguments is none.
    pub collection_cells: Vec<Cell<'a>>,
    /// The collection's element (kk:t794-collection-sort-keys): the symbol the sort's
    /// `element{}()` attribute names where it is declared with a hook, else the one symbol at
    /// the sort hooked with the element's hook; `None` where neither is.
    pub element: Option<Located<'a>>,
    /// (b) The symbols declared with `cell{}()` whose result sort `C` is where the element is
    /// declared: at `(C)` for `SET.Set` and `LIST.List`, at `(K, C)` for `MAP.Map`.
    pub instances: Vec<Instance<'a>>,
}

/// The collection hook of a sort [`cell_collection_parts`] reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellCollectionHook {
    /// `SET.Set`.
    Set,
    /// `MAP.Map`.
    Map,
    /// `LIST.List`.
    List,
}

/// An equation of a `MAP.Map` cell collection's text that states the key of an instance
/// ([`cell_collection_key_equations`]): `f(cell(X1, ..., Xn)) = Xi`.
#[derive(Clone, Copy, Debug)]
pub struct KeyEquation<'a> {
    /// The axiom that is the equation.
    pub located: Located<'a>,
    /// The function `f`, declared `function{}()` at `(C) : K`.
    pub function: &'a str,
    /// The instance cell `cell` whose application the equation's left side reads.
    pub cell: &'a str,
    /// The position `i` of the argument the equation's right side is.
    pub position: usize,
}

/// The functions of `definition` whose one equation projects the key out of an instance of the
/// `MAP.Map` cell collection `parts` describes: each `f` declared `function{}()` with argument
/// sorts `(C)` and result sort `K`, where the collection's element is declared at `(K, C)`, whose
/// only axiom with `f` at the root of an equation's left side states, for every instance built
/// by an instance cell `cell` of the collection, `f(cell(X1, ..., Xn)) = Xi`:
///
/// - the left side is `f` applied to `cell(X1, ..., Xn)`, or to a variable `X:C` that a
///   requirement `\in(X, cell(X1, ..., Xn))` binds there (every other conjunct of the
///   requirement `\top`);
/// - `X1, ..., Xn` are pairwise distinct element variables, so the application is every value
///   the cell builds;
/// - the right side is `Xi`, alone or in a conjunction with `\top`, of sort `K`.
///
/// Such an equation is a function of the instance's `i`-th argument alone: it is the key the
/// collection binds the instance at, the binding being `Xi |-> cell(X1, ..., Xn)`. The function is
/// found by the shape of its equation and its signature, never by its name. Each function that
/// fits is answered, once; a caller decides what several, or none, mean. Empty for a sort that is
/// no `MAP.Map`'s.
#[must_use]
pub fn cell_collection_key_equations<'a>(
    definition: &'a Definition,
    parts: &CellCollectionParts<'a>,
) -> Vec<KeyEquation<'a>> {
    let Some(Sentence::SymbolDeclaration { argument_sorts, .. }) =
        parts.element.map(|element| element.sentence)
    else {
        return Vec::new();
    };
    let (CellCollectionHook::Map, [key_sort, instance_sort]) =
        (parts.hook, argument_sorts.as_slice())
    else {
        return Vec::new();
    };
    let instance_cells = parts
        .instances
        .iter()
        .filter_map(|instance| symbol_name(instance.cell.located.sentence))
        .collect::<Vec<_>>();
    let axioms = sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Axiom),
            ..Filter::default()
        },
    );
    let mut found = Vec::new();
    for function in sentences(
        definition,
        Filter {
            kind: Some(SentenceKind::Symbol),
            attribute: Some("function"),
            ..Filter::default()
        },
    ) {
        let Sentence::SymbolDeclaration {
            symbol,
            argument_sorts,
            result_sort,
            ..
        } = function.sentence
        else {
            continue;
        };
        if argument_sorts.as_slice() != [instance_sort.clone()] || result_sort != key_sort {
            continue;
        }
        let name = symbol.name.as_str();
        let equations = axioms
            .iter()
            .filter(|axiom| match axiom.sentence {
                Sentence::Axiom { pattern, .. } => {
                    equation_parts(pattern).is_some_and(|(_, left, _)| {
                        matches!(left, Pattern::Application { symbol, .. } if symbol.name == name)
                    })
                }
                _ => false,
            })
            .collect::<Vec<_>>();
        let [equation] = equations.as_slice() else {
            continue;
        };
        let Sentence::Axiom { pattern, .. } = equation.sentence else {
            continue;
        };
        if let Some((cell, position)) = key_projection(pattern, instance_sort, key_sort)
            && instance_cells.contains(&cell)
        {
            found.push(KeyEquation {
                located: **equation,
                function: name,
                cell,
                position,
            });
        }
    }
    found
}

/// The requirement, left side and right side of an equation axiom `\implies(requires,
/// \equals(left, right))` or `\equals(left, right)` (requirement `None`).
fn equation_parts(pattern: &Pattern) -> Option<(Option<&Pattern>, &Pattern, &Pattern)> {
    match pattern {
        Pattern::Implies { left, right, .. } => match right.as_ref() {
            Pattern::Equals {
                left: equated,
                right: value,
                ..
            } => Some((Some(left.as_ref()), equated.as_ref(), value.as_ref())),
            _ => None,
        },
        Pattern::Equals { left, right, .. } => Some((None, left.as_ref(), right.as_ref())),
        _ => None,
    }
}

/// Every conjunct of `pattern` under nested `\and`, in order.
fn conjuncts<'p>(pattern: &'p Pattern, out: &mut Vec<&'p Pattern>) {
    match pattern {
        Pattern::And { arguments, .. } => {
            for argument in arguments {
                conjuncts(argument, out);
            }
        }
        _ => out.push(pattern),
    }
}

/// The instance cell and argument position of [`cell_collection_key_equations`]'s shape, where
/// the equation `pattern` has it.
fn key_projection<'a>(
    pattern: &'a Pattern,
    instance_sort: &Sort,
    key_sort: &Sort,
) -> Option<(&'a str, usize)> {
    let (requires, left, right) = equation_parts(pattern)?;
    let Pattern::Application { arguments, .. } = left else {
        return None;
    };
    let [argument] = arguments.as_slice() else {
        return None;
    };
    let mut required = Vec::new();
    if let Some(requires) = requires {
        conjuncts(requires, &mut required);
    }
    let (application, rest) = match argument {
        Pattern::Variable(bound) if &bound.sort == instance_sort => {
            let position = required.iter().position(|conjunct| {
                matches!(conjunct, Pattern::In { left, .. }
                    if matches!(left.as_ref(), Pattern::Variable(found) if found == bound))
            })?;
            let Pattern::In { right, .. } = required.remove(position) else {
                return None;
            };
            (right.as_ref(), required)
        }
        application => (application, required),
    };
    if !rest
        .iter()
        .all(|conjunct| matches!(conjunct, Pattern::Top { .. }))
    {
        return None;
    }
    let Pattern::Application {
        symbol: cell,
        arguments: cell_arguments,
    } = application
    else {
        return None;
    };
    let variables = cell_arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) => Some(variable),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    if variables
        .iter()
        .enumerate()
        .any(|(index, variable)| variables[..index].contains(variable))
    {
        return None;
    }
    let mut value = Vec::new();
    conjuncts(right, &mut value);
    let mut projected = value
        .iter()
        .filter(|conjunct| !matches!(conjunct, Pattern::Top { .. }));
    let (Some(Pattern::Variable(projected)), None) = (projected.next(), projected.next()) else {
        return None;
    };
    let position = variables
        .iter()
        .position(|variable| *variable == projected)?;
    (&projected.sort == key_sort).then_some((cell.name.as_str(), position))
}

impl<'a> CellCollectionParts<'a> {
    /// Whether the sort passes the test: (a) holds, and (b) holds of some instance, whose first
    /// argument sort is the key `K` for `MAP.Map`.
    #[must_use]
    pub fn passes(&self) -> bool {
        !self.collection_cells.is_empty()
            && self
                .instances
                .iter()
                .any(|instance| instance.key_cell.unwrap_or(true))
    }

    /// The test's instance sort `C`, where the sort passes it ([`Self::passes`]): the argument
    /// sort of the element symbol for `SET.Set` and `LIST.List`, its second argument sort for `MAP.Map`, which
    /// is the result sort of every instance cell (b) reads there. `None` where the sort does not
    /// pass.
    #[must_use]
    pub fn instance_sort(&self) -> Option<&'a Sort> {
        if !self.passes() {
            return None;
        }
        match self.element?.sentence {
            Sentence::SymbolDeclaration { argument_sorts, .. } => argument_sorts.last(),
            _ => None,
        }
    }
}

/// A candidate instance cell of a collection ([`CellCollectionParts::instances`]).
#[derive(Clone, Copy, Debug)]
pub struct Instance<'a> {
    pub cell: Cell<'a>,
    /// For `MAP.Map`, whether the cell's first argument sort is the element's key sort `K`, the
    /// key cell; `None` for `SET.Set`.
    pub key_cell: Option<bool>,
}

/// Whether the sort `name` passes kk:t405-hook-attribute [ruling.kore] (2)'s test of the
/// library's Set sort: [`library_collection_sort`] at a sort declared with `hook{}("SET.Set")`.
#[must_use]
pub fn library_set_sort(definition: &Definition, name: &str) -> bool {
    library_collection_sort(definition, name).is_some_and(|sort| sort.hook == "SET.Set")
}

/// A sort that passes kk:t405-hook-attribute [ruling.kore] (2)'s test of a library collection
/// sort ([`library_collection_sort`]).
#[derive(Clone, Copy, Debug)]
pub struct LibraryCollectionSort<'a> {
    /// The sort's hook: `LIST.List`, `SET.Set` or `MAP.Map`.
    pub hook: &'a str,
    /// The declaration of the symbol the sort's `element{}()` attribute names.
    pub element: &'a Sentence,
}

/// The sort `name` and its element symbol, where it passes kk:t405-hook-attribute
/// [ruling.kore] (2)'s test of a collection sort whose element sorts are K's: it is declared
/// exactly once, without sort parameters, with `hook{}("LIST.List")`, `hook{}("SET.Set")` or
/// `hook{}("MAP.Map")`, and an `element{}()` attribute naming a symbol declared exactly once,
/// without sort parameters, at the element sorts K's text gives that collection (domains.md:205-207):
/// the one argument sort `SortKItem{}` for `LIST.List` and `SET.Set`, the two argument sorts
/// `SortKItem{}, SortKItem{}` for `MAP.Map`. A cell collection's sort passes another test,
/// [`cell_collection_sort`]'s.
#[must_use]
pub fn library_collection_sort<'a>(
    definition: &'a Definition,
    name: &str,
) -> Option<LibraryCollectionSort<'a>> {
    let all = || {
        definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
    };
    let sorts = all()
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name: declared,
                parameters,
                attributes,
                ..
            } if declared == name => Some((parameters, attributes)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(parameters, attributes)] = sorts.as_slice() else {
        return None;
    };
    if !parameters.is_empty() {
        return None;
    }
    let hook = attribute_string(attributes, "hook")?;
    let element_arity = match hook {
        "LIST.List" | "SET.Set" => 1,
        "MAP.Map" => 2,
        _ => return None,
    };
    let Some(Pattern::Application { arguments, .. }) = attribute(attributes, "element") else {
        return None;
    };
    let [
        Pattern::Application {
            symbol: element,
            arguments: element_arguments,
        },
    ] = arguments.as_slice()
    else {
        return None;
    };
    if !element.sort_parameters.is_empty() || !element_arguments.is_empty() {
        return None;
    }
    let declarations = all()
        .filter(|sentence| {
            matches!(sentence, Sentence::SymbolDeclaration { symbol, .. } if symbol.name == element.name)
        })
        .collect::<Vec<_>>();
    let [
        declaration @ Sentence::SymbolDeclaration {
            symbol: declared,
            argument_sorts,
            ..
        },
    ] = declarations.as_slice()
    else {
        return None;
    };
    let at_k_items = argument_sorts.len() == element_arity
        && argument_sorts.iter().all(|sort| {
            matches!(sort, Sort::Application { name, arguments } if name == "SortKItem" && arguments.is_empty())
        });
    (declared.sort_parameters.is_empty() && at_k_items).then_some(LibraryCollectionSort {
        hook,
        element: declaration,
    })
}

/// Whether the sort declared as `name` is a cell collection's sort by the reader's test of
/// kk:t405-hook-attribute [ruling.kore] (5), from the written text alone:
///
/// - the sort is declared with `hook{}("SET.Set")` or `hook{}("MAP.Map")` (in a valid text,
///   once: see [`cell_collection_parts`]);
/// - (a) it is the argument sort, the one argument sort, of a symbol declared with `cell{}()`,
///   the collection cell; and
/// - (b) the symbol its `element{}()` attribute names is declared at `(C)` for `SET.Set`, and at
///   `(K, C)` for `MAP.Map`, where `C` is the result sort of a symbol declared with `cell{}()`, the
///   instance, and for `MAP.Map` `K` is that symbol's first argument sort, the key cell.
///
/// A `LIST.List` sort, whose parts [`cell_collection_parts`] also reads, is not one by this test.
#[must_use]
pub fn cell_collection_sort(definition: &Definition, name: &str) -> bool {
    cell_collection_parts(definition, name)
        .is_some_and(|parts| parts.hook != CellCollectionHook::List && parts.passes())
}

/// The instance sort `C` of the cell collection whose sort is declared as `name`
/// ([`CellCollectionParts::instance_sort`]), where that sort passes kk:t405-hook-attribute
/// [ruling.kore] (5)'s reader's test, which tells a `SET.Set`, `MAP.Map` or `LIST.List` cell
/// collection's sort (t813's `List` collection among them); `None` elsewhere. Unlike
/// [`cell_collection_sort`], which asks where (5)'s convention is stated (at `SET.Set` and
/// `MAP.Map` only), it admits a `List` collection: kk:t446-cell-collection-nojunk-erratum
/// [ruling.kore] (1) reads it at all three.
#[must_use]
pub fn cell_collection_instance_sort<'a>(
    definition: &'a Definition,
    name: &str,
) -> Option<&'a Sort> {
    cell_collection_parts(definition, name)?.instance_sort()
}

fn symbol_name(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::SymbolDeclaration { symbol, .. } => Some(&symbol.name),
        _ => None,
    }
}

/// Whether `sort` is the sort the declaration `name` declares, applied to no arguments: a
/// collection sort takes none.
fn sort_is(sort: &Sort, name: &str) -> bool {
    matches!(sort, Sort::Application { name: found, arguments } if found == name && arguments.is_empty())
}

/// A collection sort ([`collections`]).
#[derive(Clone, Debug)]
pub struct Collection<'a> {
    pub located: Located<'a>,
    /// The sort's collection hook (`MAP.Map`, ...).
    pub hook: &'a str,
    pub concat: Vec<Located<'a>>,
    pub unit: Vec<Located<'a>>,
    pub element: Vec<Located<'a>>,
    /// The cell symbols the collection's elements hold.
    pub cells: Vec<Cell<'a>>,
    /// For a sort hooked `SET.Set` or `MAP.Map`, the parts of kk:t405-hook-attribute
    /// [ruling.kore] (5)'s reader test ([`cell_collection_parts`]).
    pub cell_collection: Option<CellCollectionParts<'a>>,
}

/// `{"module": ..., "index": ..., "sentence": ...}`, the sentence in [`super::definition_json`]
/// form, with the extra members `extra`.
#[must_use]
pub fn located_node(located: Located<'_>, extra: Vec<(String, Node)>) -> Node {
    let mut members = vec![
        ("module".to_owned(), Node::String(located.module.to_owned())),
        ("index".to_owned(), Node::Number(located.index.to_string())),
        ("sentence".to_owned(), sentence_node(located.sentence)),
    ];
    members.extend(extra);
    Node::Object(members)
}

/// The JSON of a [`sentences`] answer: each sentence's [`located_node`], with its `hook` and
/// `label` attribute strings where written, its K source span as `"location"`
/// ([`source_location_node`]) where its attributes state one, and with `lines`, the lines each is
/// written on in the KORE text the definition was parsed from, as
/// `"span": {"startLine", "endLine"}`.
#[must_use]
pub fn sentences_node(answer: &[Located<'_>], lines: Option<&SentenceLines>) -> Node {
    Node::Array(
        answer
            .iter()
            .map(|located| {
                let attributes = sentence_attributes(located.sentence);
                let mut extra = Vec::new();
                for key in ["hook", "label"] {
                    if let Some(value) = attribute_string(attributes, key) {
                        extra.push((key.to_owned(), Node::String(value.to_owned())));
                    }
                }
                if let Some(location) = source_location(attributes) {
                    extra.push(("location".to_owned(), source_location_node(&location)));
                }
                if let Some(span) =
                    lines.and_then(|lines| lines.get(located.module_position, located.index))
                {
                    extra.push((
                        "span".to_owned(),
                        Node::Object(vec![
                            (
                                "startLine".to_owned(),
                                Node::Number(span.start_line.to_string()),
                            ),
                            (
                                "endLine".to_owned(),
                                Node::Number(span.end_line.to_string()),
                            ),
                        ]),
                    ));
                }
                located_node(*located, extra)
            })
            .collect(),
    )
}

/// The JSON of a [`cells`] answer.
#[must_use]
pub fn cells_node(answer: &[Cell<'_>]) -> Node {
    Node::Array(
        answer
            .iter()
            .map(|cell| {
                let mut extra = vec![("topcell".to_owned(), Node::Bool(cell.topcell))];
                if let Some(name) = cell.cell_name {
                    extra.push(("cellName".to_owned(), Node::String(name.to_owned())));
                }
                located_node(cell.located, extra)
            })
            .collect(),
    )
}

/// The JSON of a [`collections`] answer: each sort's [`located_node`] with its `sort` name and
/// `hook`, and for each role, and for the collected cells, the symbols as
/// `{"module", "index", "name", "argumentSorts", "resultSort"}` (a cell also with `cellName`
/// where written).
#[must_use]
pub fn collections_node(answer: &[Collection<'_>]) -> Node {
    Node::Array(
        answer
            .iter()
            .map(|collection| {
                let symbols = |list: &[Located<'_>]| {
                    Node::Array(
                        list.iter()
                            .map(|located| symbol_node(*located, None))
                            .collect(),
                    )
                };
                let sort = match collection.located.sentence {
                    Sentence::SortDeclaration { name, .. } => name.clone(),
                    _ => String::new(),
                };
                let extra = vec![
                    ("sort".to_owned(), Node::String(sort)),
                    ("hook".to_owned(), Node::String(collection.hook.to_owned())),
                    ("concat".to_owned(), symbols(&collection.concat)),
                    ("unit".to_owned(), symbols(&collection.unit)),
                    ("element".to_owned(), symbols(&collection.element)),
                    (
                        "cellSymbols".to_owned(),
                        Node::Array(
                            collection
                                .cells
                                .iter()
                                .map(|cell| symbol_node(cell.located, cell.cell_name))
                                .collect(),
                        ),
                    ),
                    (
                        "cellCollection".to_owned(),
                        collection
                            .cell_collection
                            .as_ref()
                            .map_or(Node::Null, cell_collection_node),
                    ),
                ];
                located_node(collection.located, extra)
            })
            .collect(),
    )
}

/// `{passes, collectionCells, element, instances: [{...symbol, keyCell?}]}`.
fn cell_collection_node(parts: &CellCollectionParts<'_>) -> Node {
    let cells = |list: &[Cell<'_>]| {
        Node::Array(
            list.iter()
                .map(|cell| symbol_node(cell.located, cell.cell_name))
                .collect(),
        )
    };
    Node::Object(vec![
        ("passes".to_owned(), Node::Bool(parts.passes())),
        ("collectionCells".to_owned(), cells(&parts.collection_cells)),
        (
            "element".to_owned(),
            parts
                .element
                .map_or(Node::Null, |element| symbol_node(element, None)),
        ),
        (
            "instances".to_owned(),
            Node::Array(
                parts
                    .instances
                    .iter()
                    .map(|instance| {
                        let mut node = symbol_node(instance.cell.located, instance.cell.cell_name);
                        if let (Node::Object(members), Some(key_cell)) =
                            (&mut node, instance.key_cell)
                        {
                            members.push(("keyCell".to_owned(), Node::Bool(key_cell)));
                        }
                        node
                    })
                    .collect(),
            ),
        ),
    ])
}

/// The JSON of [`COLLECTION_HOOKS`]: `[{sort, concat, unit, element}]`, each a hook string.
#[must_use]
pub fn collection_hooks_node() -> Node {
    Node::Array(
        COLLECTION_HOOKS
            .iter()
            .map(|hooks| {
                Node::Object(
                    [
                        ("sort", hooks.sort),
                        ("concat", hooks.concat),
                        ("unit", hooks.unit),
                        ("element", hooks.element),
                    ]
                    .into_iter()
                    .map(|(key, value)| (key.to_owned(), Node::String(value.to_owned())))
                    .collect(),
                )
            })
            .collect(),
    )
}

fn symbol_node(located: Located<'_>, cell_name: Option<&str>) -> Node {
    let Sentence::SymbolDeclaration {
        symbol,
        argument_sorts,
        result_sort,
        ..
    } = located.sentence
    else {
        return Node::Null;
    };
    let mut members = vec![
        ("module".to_owned(), Node::String(located.module.to_owned())),
        ("index".to_owned(), Node::Number(located.index.to_string())),
        ("name".to_owned(), Node::String(symbol.name.clone())),
        (
            "argumentSorts".to_owned(),
            Node::Array(argument_sorts.iter().map(sort_node).collect()),
        ),
        ("resultSort".to_owned(), sort_node(result_sort)),
    ];
    if let Some(name) = cell_name {
        members.push(("cellName".to_owned(), Node::String(name.to_owned())));
    }
    Node::Object(members)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kore::parser::parse_definition;

    /// Symbols and labelled axioms with `Source`, `Location`, `label` and `symbol'Kywd'`
    /// attributes as kompile writes them, beside the same attributes absent or written otherwise.
    const WHERE: &str = include_str!("../../tests/fixtures/query-where.kore");

    fn places(definition: &Definition, filter: Filter<'_>) -> Vec<String> {
        sentences(definition, filter)
            .iter()
            .map(|located| format!("{}#{}", located.module, located.index))
            .collect()
    }

    /// A stand-in for the frontend's decoder, which this crate does not hold: the one KORE name
    /// of the fixture that encodes a label other than its own spelling.
    fn decode(name: &str) -> Option<String> {
        (name == "Lbl'Unds'plus'Unds'").then(|| "_plus_".to_owned())
    }

    fn named(name: &str) -> Filter<'_> {
        Filter {
            name: Some(SymbolNameFilter {
                name,
                decode_label: Some(decode),
            }),
            ..Filter::default()
        }
    }

    #[test]
    fn location_is_read_from_source_and_location_attributes() {
        let definition = parse_definition(WHERE).unwrap();
        let location = |module: usize, index: usize| {
            source_location(sentence_attributes(
                &definition.modules[module].sentences[index],
            ))
        };
        assert_eq!(
            location(0, 1),
            Some(SourceLocation {
                source: Some("/src/where.k"),
                start_line: 3,
                start_column: 22,
                end_line: 3,
                end_column: 48,
            })
        );
        assert_eq!(
            location(1, 1),
            Some(SourceLocation {
                source: Some("/src/where.k"),
                start_line: 9,
                start_column: 8,
                end_line: 10,
                end_column: 30,
            })
        );
        // A `Location` without a `Source`: the span, from no named file.
        assert_eq!(
            location(1, 6),
            Some(SourceLocation {
                source: None,
                start_line: 12,
                start_column: 1,
                end_line: 12,
                end_column: 9,
            })
        );
        // No `Location` attribute, and one with three numbers: no location, and no error.
        assert_eq!(location(0, 4), None);
        assert_eq!(location(1, 2), None);
        assert_eq!(location(0, 3), None);
    }

    #[test]
    fn location_refuses_every_other_writing() {
        let read = |value: &str| {
            let attributes = Attributes(vec![Pattern::Application {
                symbol: super::super::ast::Symbol {
                    name: KoreAttribute::Location.as_str().to_owned(),
                    sort_parameters: Vec::new(),
                },
                arguments: vec![Pattern::String(value.into())],
            }]);
            source_location(&attributes).map(|location| {
                (
                    location.start_line,
                    location.start_column,
                    location.end_line,
                    location.end_column,
                )
            })
        };
        assert_eq!(read("Location(1,2,3,4)"), Some((1, 2, 3, 4)));
        for malformed in [
            "(1,2,3,4)",
            "Location(1,2,3,4",
            "Location(1,2,3,4,5)",
            "Location(1,2,,4)",
            "Location(1, 2,3,4)",
            "Location(+1,2,3,4)",
            "Location(-1,2,3,4)",
            "Location(1,2,3,99999999999)",
            "Location()",
        ] {
            assert_eq!(read(malformed), None, "{malformed}");
        }
    }

    #[test]
    fn name_selects_a_symbol_by_kore_name_symbol_attribute_or_decoded_label() {
        let definition = parse_definition(WHERE).unwrap();
        // Its KORE name, and its `symbol'Kywd'` attribute's string.
        for name in ["LblticketClaim", "ticketClaim"] {
            assert_eq!(
                places(&definition, named(name)),
                ["WHERE-SYNTAX#1"],
                "{name}"
            );
        }
        // All three forms of one symbol whose label is spelled otherwise than its attribute.
        for name in ["Lbl'Unds'plus'Unds'", "plusInt", "_plus_"] {
            assert_eq!(
                places(&definition, named(name)),
                ["WHERE-SYNTAX#2"],
                "{name}"
            );
        }
        // Without the decoder the decoded label selects nothing.
        assert!(
            places(
                &definition,
                Filter {
                    name: Some(SymbolNameFilter {
                        name: "_plus_",
                        decode_label: None,
                    }),
                    ..Filter::default()
                }
            )
            .is_empty()
        );
        // A different name, a prefix of one, or the name of an axiom's label: nothing.
        for name in ["ticket", "plus", "LblticketClaimA", "t13-rest", "WHERE"] {
            assert!(places(&definition, named(name)).is_empty(), "{name}");
        }
    }

    #[test]
    fn label_unqualified_is_the_label_after_a_module_qualifier_exactly() {
        let definition = parse_definition(WHERE).unwrap();
        let unqualified = |label| {
            places(
                &definition,
                Filter {
                    label_unqualified: Some(label),
                    ..Filter::default()
                },
            )
        };
        // `ELSEWHERE` names no module of the definition, and the bare `t13-rest` is the `label`
        // condition's.
        assert_eq!(unqualified("t13-rest"), ["WHERE#1"]);
        assert_eq!(unqualified("t13"), ["WHERE#2"]);
        assert_eq!(unqualified("a.b"), ["WHERE#3"]);
        for label in ["rest", "13-rest", "b", "WHERE.t13-rest", "t13-res"] {
            assert!(unqualified(label).is_empty(), "{label}");
        }
        assert_eq!(
            places(
                &definition,
                Filter {
                    label: Some("t13-rest"),
                    ..Filter::default()
                }
            ),
            ["WHERE#5"]
        );
    }

    #[test]
    fn the_sentences_answer_carries_a_location_where_one_is_written() {
        let definition = parse_definition(WHERE).unwrap();
        let location_of = |name| {
            let answer = sentences(&definition, named(name));
            let node = sentences_node(&answer, None);
            let Node::Array(items) = &node else {
                panic!("an array");
            };
            let Node::Object(members) = &items[0] else {
                panic!("an object");
            };
            members
                .iter()
                .find(|(key, _)| key == "location")
                .map(|(_, node)| crate::json_tree::to_string(node, false))
        };
        assert_eq!(
            location_of("ticketClaim").as_deref(),
            Some(
                r#"{"source":"/src/where.k","startLine":3,"startColumn":22,"endLine":3,"endColumn":48}"#
            )
        );
        assert_eq!(location_of("Lblbare"), None);
    }
}
