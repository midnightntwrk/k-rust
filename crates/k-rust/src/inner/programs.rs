//! ```toml algorithm
//! id = "parser.programs.parse"
//! name = "user-program parsing with a cached grammar"
//! sites = ["ProgramParser::parse", "ProgramParser::parse_with_provenance",
//!     "ProgramParser::present", "ProgramParser::parse_for_presentation", "parse_program"]
//! variable = "g = grammar construction work; p = parse work"
//! counters = ["ParserGrammarBuilds", "ParserParseAttempts"]
//! produces = [{ type = "k_rust::inner::ParsedProgram", role = "parsed program" }]
//! constrains = [
//!   { id = "definition.catalog.production", site = "ProgramParser::parse", via = "the per-module ProductionCatalog that ProgramParser::from_resolved reads from ResolvedDefinition::production_catalog" },
//! ]
//!
//! [[cost]]
//! mode = "one parser and its parses"
//! bound = "O(g + sum p)"
//! ```
//!
//! ```toml algorithm
//! id = "parser.grammar.program_signature"
//! name = "collection of public program-grammar signatures"
//! sites = ["collect_public_signature", "prepared_program_sentences"]
//! variable = "M = reachable modules and imports; S = visible syntax declarations"
//! counters = []
//! no_counter = "public-signature collection has no dedicated counter"
//!
//! [[cost]]
//! mode = "one program grammar"
//! bound = "O(M x S) EquivalenceAccumulator insertions"
//! ```
//!
//! User-program parsing with a cached module-derived concrete-syntax grammar.
//!
//! A `ProgramParser` builds one grammar, then each parse uses the Earley pipeline. Public syntax
//! collection is a visited-set DFS that rebuilds its equivalence accumulator over the collected
//! sentences for each visited module, O(modules * visible sentences); parse work is measured by
//! the parser counter family.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use crate::definition::{AttributeKey, Location};
use crate::definition::{
    Attributes, Definition, EquivalenceAccumulator, ModuleId, ProductionCatalog, ProductionItem,
    ResolveError, ResolvedDefinition, Sentence, SortCatalog, SortHead, SortSynonyms,
    push_if_inequivalent,
};
use crate::kast::json as kast_json;
use crate::kast::names::PROGRAM_PARSING_POSTFIX;
use crate::kast::printer::Printer;
use crate::kast::{Label, ProductionIdentity, Sort, Term, TermParts};
use crate::names::{BuiltinSort, WellKnownSymbol};
use crate::provenance::SourceId;

use super::location::{TextPositions, locate_ambiguity_places_in_text};
use super::parser::{
    DiagnosticWork, Grammar, LayoutObservation, LexingView, ParseError,
    named_projection_productions,
};
use k_rust_backend::open_point::ParameterReading;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProgramError {
    Definition(ResolveError),
    MissingModule(String),
    Grammar {
        module: String,
        error: Box<ParseError>,
    },
    Parse(ProgramParseError),
    /// [`ProgramParser::for_ground_values`] was given a module whose program grammar sees
    /// `K-TOP-SORT`, through `via`: the widest of the builtin modules `K`, `K-TERM`,
    /// `KSEQ-SYMBOLIC`, `KSEQ` and `K-SORT-LATTICE` among the modules whose syntax that grammar
    /// collects (`module` itself included), or `K-TOP-SORT` when it is the module itself or is
    /// imported directly.
    ///
    /// `K-TOP-SORT`'s `syntax {Sort} KItem ::= Sort` gives every user list sort a path to
    /// `KItem`, so each element of a user list reaches `KItem` both as itself and as its
    /// one-element list, and every value containing one would be an ambiguity.
    KSequenceModuleVisible {
        module: String,
        via: String,
    },
}

impl fmt::Display for ProgramError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Definition(error) => error.fmt(formatter),
            Self::MissingModule(module) => {
                write!(formatter, "program syntax module {module:?} was not found")
            }
            Self::Grammar { module, error } => {
                write!(
                    formatter,
                    "could not build program grammar for module {module:?}: {error}"
                )
            }
            Self::Parse(error) => error.fmt(formatter),
            Self::KSequenceModuleVisible { module, via } => write!(
                formatter,
                "module {module:?} sees K-TOP-SORT through {via:?}, whose `KItem ::= S` makes \
                 every user-list element ambiguous; pass a module that does not import {via:?} \
                 (for a cell value, a module importing the syntax and main modules); a module \
                 that sees no user list already parses sequences through `from_resolved`"
            ),
        }
    }
}

impl std::error::Error for ProgramError {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramParseError {
    pub module: String,
    pub start_sort: Sort,
    pub error: Box<ParseError>,
    /// The failed item reading when a configuration value subsequently failed at K.
    pub item_attempt: Option<Box<ProgramParseError>>,
    /// The readings of registry rows the failure rests on ([`ParsedProgram::readings`]); no
    /// message names them, as the failure is an ordinary one under them.
    pub readings: Vec<ParameterReading>,
}

impl fmt::Display for ProgramParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(item_attempt) = &self.item_attempt {
            write!(
                formatter,
                "could not parse configuration value declared K: item attempt: {item_attempt}; K attempt: "
            )?;
        }
        // A halt of lexing is no failure to parse: krust takes no reading of the token.
        if matches!(*self.error, ParseError::LexingHalt(_)) {
            return write!(
                formatter,
                "program as {} with module {:?}: {}",
                self.start_sort, self.module, self.error
            );
        }
        write!(
            formatter,
            "could not parse program as {} with module {:?}: {}",
            self.start_sort, self.module, self.error
        )
    }
}

impl std::error::Error for ProgramParseError {}

/// A program or configuration value as the program parser produced it: sort inference has
/// instantiated parametric productions, so labels carry inferred sort arguments, and macro
/// applications are as parsed.
/// Macro expansion discards the parser's parametric instances and infers each application's
/// instance from the current value at its supplied position, which the expanded value carries
/// into sort injection.
///
/// It is neither user-facing KAST nor an executable input: [`ProgramParser::present`] produces
/// the first and [`MacroExpansionDefinition::expand_program`] the second. The typed term is
/// reachable only through [`Self::typed_term`], which is for inspection, so a printer or a
/// converter cannot receive it by accident:
///
/// ```compile_fail,E0308
/// # use k_rust::{inner::ProgramParser, kast::{Sort, printer::Printer}};
/// # fn show(parser: &ProgramParser) -> Result<String, Box<dyn std::error::Error>> {
/// let parsed = parser.parse(&Sort::new("Pgm"), "p")?;
/// Ok(Printer::new().print_term(&parsed)) // 7c31c79d, b7fd8629
/// # }
/// ```
///
/// User-facing KAST prints the presentation of the parse:
///
/// ```
/// # use k_rust::{inner::ProgramParser, kast::{Sort, printer::Printer}};
/// # fn show(parser: &ProgramParser) -> Result<String, Box<dyn std::error::Error>> {
/// let presented = parser.parse_for_presentation(&Sort::new("Pgm"), "p")?;
/// assert_eq!(presented.to_kast_text(), Printer::new().print_term(presented.term()));
/// Ok(presented.to_kast_text())
/// # }
/// ```
///
/// [`MacroExpansionDefinition::expand_program`]:
///     crate::kompile::MacroExpansionDefinition::expand_program
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use]
pub struct ParsedProgram(Term, Vec<ParameterReading>);

impl ParsedProgram {
    /// A program term built without the parser, at the parser's stage.
    pub fn from_term(term: Term) -> Self {
        Self(term, Vec::new())
    }

    /// The readings of registry rows the parse rests on, each the row's decided default: at
    /// `literal-equal-prec-regex`, `literal-first` where a token of the program is a literal
    /// token production's literal that a regex at the same written precedence matches at its
    /// whole length (`kk:t434-literal-equal-prec-regex`). Empty for a term built without the
    /// parser.
    #[must_use]
    pub fn readings(&self) -> &[ParameterReading] {
        &self.1
    }

    /// The typed parser term, for inspection only.
    ///
    /// It is neither a presentation nor an executable input; see [`ParsedProgram`].
    #[must_use]
    pub fn typed_term(&self) -> &Term {
        &self.0
    }

    /// The typed parser term with the readings its parse rests on ([`Self::readings`]), handed
    /// to macro expansion by [`crate::kompile::MacroExpansionDefinition::expand_program`]. The
    /// term is the text's term only under those readings, so whatever takes the term takes them
    /// with it: no accessor gives the term by value without them.
    pub(crate) fn into_parts(self) -> (Term, Vec<ParameterReading>) {
        (self.0, self.1)
    }
}

/// One nonterminal argument position of a K production.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductionField {
    /// Zero-based argument index matching `KApply.args[index]`.
    pub index: usize,
    /// Declared nonterminal field name (`name: Sort`), when written.
    pub name: Option<String>,
    /// Declared nonterminal sort.
    pub sort: Sort,
}

/// Typed metadata for one production referenced by parsed term occurrences.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductionMetadata {
    /// 128-bit content-addressed production identity (`ProductionIdentity::to_hex()`).
    pub id: ProductionIdentity,
    /// Result sort of the production.
    pub sort: Sort,
    /// Declared sort parameters of the production.
    pub parameters: Vec<Sort>,
    /// KLabel of the production, if any (token or subsort productions may have `None`).
    pub label: Option<Label>,
    /// Whether the production carries the `[token]` attribute.
    pub token: bool,
    /// Nonterminal argument positions in declaration order.
    pub fields: Vec<ProductionField>,
}

/// One AST node occurrence in iterative preorder matching `kast.term`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TermOccurrence {
    /// Zero-based preorder index of this node in the presented KAST tree.
    pub index: usize,
    /// Preorder index of the parent node (`None` for the root).
    pub parent: Option<usize>,
    /// Child slot index within the parent (`args[i]` for `Apply`, `items[i]` for `Sequence`,
    /// `0`/`1` for `Rewrite` (`lhs`/`rhs`) and `As` (`pattern`/`alias`); `None` for the root).
    pub child_index: Option<usize>,
    /// Half-open UTF-8 byte start offset in the parsed program text, if known.
    pub start: Option<usize>,
    /// Half-open UTF-8 byte end offset in the parsed program text, if known.
    pub end: Option<usize>,
    /// Declaring production identity, if known (key into [`ParseProvenance::productions`]).
    pub production: Option<ProductionIdentity>,
}

/// Preorder provenance side-table for a parsed or presented KAST term.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseProvenance {
    /// One entry per node of the term in iterative preorder (matching `KRUST-PROVENANCE`).
    pub occurrences: Vec<TermOccurrence>,
    /// Typed metadata for every production referenced by [`Self::occurrences`].
    pub productions: BTreeMap<ProductionIdentity, ProductionMetadata>,
}

/// A program as user-facing KAST shows it: the parsed term with every inferred production sort
/// argument removed from its labels, and macro applications as parsed.
///
/// Only [`ProgramParser::present`] produces one, from the parser's own catalog.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PresentedProgram(Term);

impl PresentedProgram {
    /// The presented term.
    #[must_use]
    pub fn term(&self) -> &Term {
        &self.0
    }

    /// The presented term as textual KAST.
    #[must_use]
    pub fn to_kast_text(&self) -> String {
        Printer::new().print_term(&self.0)
    }

    /// The presented term as compact KAST JSON.
    pub fn to_kast_json(&self) -> Result<String, kast_json::Error> {
        kast_json::to_string(&self.0)
    }

    /// The presented term as indented KAST JSON.
    pub fn to_kast_json_pretty(&self) -> Result<String, kast_json::Error> {
        kast_json::to_string_pretty(&self.0)
    }
}

/// The builtin module whose `syntax {Sort} KItem ::= Sort` gives every sort, user lists
/// included, a path to `KItem`.
const K_TOP_SORT_MODULE: &str = "K-TOP-SORT";

/// The builtin modules that import [`K_TOP_SORT_MODULE`], from the widest: a grammar that sees `K`
/// also sees the others, so the first present names the import that brings it.
const K_TOP_SORT_IMPORTERS: [&str; 5] = ["K", "K-TERM", "KSEQ-SYMBOLIC", "KSEQ", "K-SORT-LATTICE"];

/// Which syntax a [`ProgramParser`]'s grammar holds beyond the program syntax of its module.
#[derive(Clone, Copy, Debug)]
enum ProgramSyntax {
    /// The program syntax alone ([`ProgramParser::from_resolved`]).
    Program,
    /// The program syntax plus the K sequence constructors ([`ProgramParser::for_ground_values`]).
    GroundValues,
}

/// A reusable parser for the concrete program syntax visible from one module.
///
/// Its constructors build one of two grammars over the module:
/// - [`Self::new`] and [`Self::from_resolved`] build the module's program grammar: the syntax
///   visible from the module (its own productions, those of its direct imports and of the public
///   imports below them, with the program variants of imported modules substituted), its
///   named-projection productions, and `KItem ::= S` for each user-defined sort `S` that is not
///   a list (kernel sorts such as `K`, `KItem` and `KList` get none); nothing else. A list sort gets no path to `KItem`
///   because each of its elements is also a one-element list, so the path would read every
///   element twice. This grammar has K sequence syntax (`.K`, `~>`) only when the module
///   declares it; it is the grammar of `$PGM` and of every K-declared `-c` value.
/// - [`Self::for_ground_values`] builds the same grammar plus exactly `K ::= KItem`, `.K`,
///   `K ~> K` and an avoided K bracket: the way to parse a ground K value, such as a cell's
///   content. At any start sort, sequence syntax is also read inside every K-sorted argument.
///   Its limits, each detailed on the constructor: the K bracket only groups text the
///   definition's own syntax does not read, and an item written with the definition's own
///   `avoid` `( .. )` production is an ambiguity at K; a production ending in K reads the outer
///   sequence; at K a `~>` is the sequence, and a definition's own `~>` production is read only
///   inside its own sort; the added terminals beat an equal-length user regex token, so a token
///   spelled `~>` or `.K` cannot be written; an item that a production made of nullable lists
///   also derives, and nested nullable lists, are ambiguity errors, so pass the narrowest
///   module whose syntax covers the value, and a module importing both the syntax and the main
///   module when program tokens and layout live only in the former; a list-sorted value is
///   parsed only as a whole cell at its sort (unless the definition declares `KItem ::= L`
///   itself, which makes elements ambiguous); function symbols in a ground value are not
///   evaluated; a module whose program grammar sees `K-TOP-SORT` (`KSEQ`, `KSEQ-SYMBOLIC`, `K`,
///   `K-TERM`, `K-SORT-LATTICE`) is refused.
///
/// Importing `KSEQ` into a program module is not a substitute for the second grammar: `KSEQ`
/// imports `K-TOP-SORT`, whose `syntax {Sort} KItem ::= Sort` gives list sorts the path to
/// `KItem` the program grammar leaves out, so every element of a user list becomes ambiguous
/// with its one-element list, in `$PGM`, `-c` values and `kast` alike. For the same reason
/// [`Self::for_ground_values`] refuses a module whose program grammar sees `K-TOP-SORT`.
#[derive(Clone, Debug)]
pub struct ProgramParser {
    module: String,
    grammar: Grammar,
    /// The identities of the parametric productions of the catalog the grammar was built from:
    /// a label a parse builds from one of them carries sort arguments that inference supplied.
    parametric_productions: BTreeSet<ProductionIdentity>,
    /// The labels of the grammar's productions: the symbols program text written for them builds
    /// ([`Self::has_label`]).
    labels: BTreeSet<String>,
    /// Typed production metadata indexed by content-addressed identity, for provenance extraction.
    productions: BTreeMap<ProductionIdentity, ProductionMetadata>,
    /// What locating a parse needs; `None` when no sort of the grammar declares `[locations]`.
    locations: Option<Locations>,
}

impl ProgramParser {
    /// A parser for the program grammar of `module`, resolving `definition` first; see
    /// [`Self::from_resolved`].
    pub fn new(definition: &Definition, module: &str) -> Result<Self, ProgramError> {
        let resolved = ResolvedDefinition::resolve(definition).map_err(ProgramError::Definition)?;
        Self::from_resolved(&resolved, module)
    }

    /// A parser for the program grammar of `module`: the syntax visible from it (its own
    /// productions, those of its direct imports and of the public imports below them, with the
    /// program variants of imported modules substituted), its named-projection productions, and
    /// `KItem ::= S` for each user-defined sort that is not a list; nothing else.
    ///
    /// A user list sort gets no `KItem` path, because each element is also a one-element list.
    /// The grammar has K sequence syntax only when the module declares it; parse a ground K
    /// value with [`Self::for_ground_values`].
    pub fn from_resolved(
        definition: &ResolvedDefinition,
        module: &str,
    ) -> Result<Self, ProgramError> {
        let module_id = definition
            .module_id(module)
            .ok_or_else(|| ProgramError::MissingModule(module.to_owned()))?;
        Self::build(definition, module, module_id, ProgramSyntax::Program)
    }

    /// A parser for ground K values (a cell's content) over the program syntax visible from
    /// `module`.
    ///
    /// A K cell holds a sequence of items: `.K` and `~>` are the concrete syntax of its two
    /// constructors and `K ::= KItem` places one item as a one-element sequence. The grammar is
    /// therefore the one [`Self::from_resolved`] builds for `module`, plus exactly
    /// `K ::= KItem`, `K ::= ".K"` (`#EmptyK`), the left-associative `K ::= K "~>" K`
    /// (`#KSequence`), and a K bracket `( .. )` that is `avoid`. Parse a cell's content at the
    /// cell's sort, expand it with
    /// [`MacroExpansionDefinition::expand_program`](crate::kompile::MacroExpansionDefinition::expand_program),
    /// place it with [`SortInjector::inject`](crate::kompile::SortInjector::inject) at that sort
    /// (a lone item at `K` becomes `kseq(item, dotk)`), and convert it with
    /// [`term_to_kore_from_resolved_with_token_module`](crate::kompile::term_to_kore_from_resolved_with_token_module).
    /// At another start sort it parses as [`Self::from_resolved`] does, apart from the added
    /// terminals and the sequence syntax inside any K-sorted argument: with
    /// `syntax KItem ::= "push" K`, `push (x ~> y)` and `push .K` parse at KItem too.
    ///
    /// What it reads, each stated by a test in `tests/all/inner_programs.rs`:
    /// - The K bracket groups only text the definition's own syntax does not read: with
    ///   `Wrapped ::= "(" Op ")"`, `(op 1)` is `wrapped(op 1)` while `(op 1 ~> op 2)` is the
    ///   two-item sequence.
    /// - An item written with a definition's own `avoid` production of the form `( .. )` is an
    ///   ambiguity error at K whenever its inside also parses at K (both readings are avoided),
    ///   at any nesting; parse such a value at the item's sort. A `prefer` one wins.
    /// - A production ending in K is read with the outer sequence: for
    ///   `syntax KItem ::= "push" K`, `push x ~> y` is `push(x) ~> y`, and `push (x ~> y)`
    ///   writes the other reading; for `then` over K, `a ~> b then c` is `a ~> then(b, c)` and
    ///   `a then b ~> c` is `then(a, b) ~> c`.
    /// - At K a `~>` is the sequence wherever a sequence may stand. A definition's own `~>`
    ///   production (`Exp ::= Exp "~>" Exp`) is read only inside its own sort, for instance
    ///   through its own bracket (`(a ~> b) ~> c` is `arrow(a, b) ~> c`), and a chain mixing
    ///   both at K (`a ~> b ~> c`) is an ambiguity error.
    /// - The added terminals `.K`, `~>`, `(` and `)` take precedence over an equal-length user
    ///   regex token at every start sort, so such a token cannot be written in a ground value:
    ///   with `Field ::= r"\\.[A-Za-z]+" [token]`, `x.K` is a parse error at K and at KItem,
    ///   never another term, while `x.Kx ~> y` parses (longest match).
    /// - Program syntax writes an empty user list as the empty string, so an item that a
    ///   production made only of nullable lists also derives, and nested nullable lists, are
    ///   ambiguity errors. Pass the narrowest module whose syntax covers the value.
    /// - A list-sorted value is not an item: the program grammar has no `KItem ::= L` for a
    ///   user list `L`, because an element is also a one-element list, so a list value cannot
    ///   be a sequence element; parse a cell of a list sort at that sort. A definition that
    ///   declares `KItem ::= L` itself makes each element ambiguous with its one-element list,
    ///   here as through [`Self::from_resolved`].
    /// - A ground value is lowered as written: a K-sorted function application is a sound item
    ///   or tail but is not evaluated, so it compares structurally unequal to a cell's
    ///   evaluated content.
    /// - When program tokens and layout live in a syntax module and internal syntax in the main
    ///   module, neither parses a value that mixes them: pass a module importing both.
    ///
    /// Over a definition with a user list (`Exps`) and a constructor list (`Instrs`), a value
    /// mixing their items is one sequence:
    ///
    /// ```
    /// # use k_rust::{definition::ResolvedDefinition, inner::ProgramParser, kast::Sort};
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// let source = r#"
    ///     module MAIN
    ///       syntax Id ::= r"[a-z][a-z0-9]*" [token]
    ///       syntax Exp ::= Id | Id "(" Exps ")" [symbol(call)]
    ///       syntax Exps ::= List{Exp, ","} [symbol(exps)]
    ///       syntax Instr ::= "trap" [symbol(trap)]
    ///       syntax Instrs ::= ".Instrs" [symbol(instrsEmpty)] | Instr ";" Instrs [symbol(instrsCons)]
    ///     endmodule
    /// "#;
    /// let parsed = k_rust::outer::parse("main.k", source)?;
    /// let definition =
    ///     k_rust::outer::lower(&parsed, "MAIN").map_err(|errors| format!("{errors:?}"))?;
    /// let resolved = ResolvedDefinition::resolve(&definition)?;
    /// let parser = ProgramParser::for_ground_values(&resolved, "MAIN")?;
    /// let value = parser.parse_for_presentation(&Sort::new("K"), "f(x, y) ~> trap ~> .Instrs")?;
    /// assert_eq!(
    ///     value.to_kast_text(),
    ///     concat!(
    ///         r#"call(#token("f","Id"),exps(#token("x","Id"),exps(#token("y","Id"),"#,
    ///         r#"`.List{"exps"}`(.KList))))~>trap(.KList)~>instrsEmpty(.KList)"#,
    ///     ),
    /// );
    /// // The program grammar alone has no sequence syntax.
    /// assert!(ProgramParser::from_resolved(&resolved, "MAIN")?
    ///     .parse(&Sort::new("K"), "f(x, y) ~> trap")
    ///     .is_err());
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`ProgramError::MissingModule`] when `module` does not exist, and
    /// [`ProgramError::KSequenceModuleVisible`] when the program grammar of `module` sees
    /// `K-TOP-SORT` (through `KSEQ`, `KSEQ-SYMBOLIC`, `K`, `K-TERM` or `K-SORT-LATTICE`, or
    /// directly): its `{Sort} KItem ::= Sort` would make every user-list element ambiguous with
    /// its one-element list. What the grammar sees is what [`Self::from_resolved`] collects: the
    /// module, its direct imports (private ones included), the public imports below them, each
    /// import replaced by its `-PROGRAM-PARSING` companion where one exists.
    pub fn for_ground_values(
        definition: &ResolvedDefinition,
        module: &str,
    ) -> Result<Self, ProgramError> {
        let module_id = definition
            .module_id(module)
            .ok_or_else(|| ProgramError::MissingModule(module.to_owned()))?;
        let mut syntax_modules = BTreeSet::new();
        walk_program_syntax_modules(definition, module_id, &mut |collected, _| {
            syntax_modules.insert(definition.module(collected).name.as_str());
        });
        let sees = |name: &str| syntax_modules.contains(name);
        if sees(K_TOP_SORT_MODULE) {
            let via = K_TOP_SORT_IMPORTERS
                .into_iter()
                .find(|name| sees(name))
                .unwrap_or(K_TOP_SORT_MODULE);
            return Err(ProgramError::KSequenceModuleVisible {
                module: module.to_owned(),
                via: via.to_owned(),
            });
        }
        Self::build(definition, module, module_id, ProgramSyntax::GroundValues)
    }

    fn build(
        definition: &ResolvedDefinition,
        module: &str,
        module_id: ModuleId,
        syntax: ProgramSyntax,
    ) -> Result<Self, ProgramError> {
        let grammar_error = |error| ProgramError::Grammar {
            module: module.to_owned(),
            error: Box::new(error),
        };
        let sentences = prepared_program_sentences(definition, module_id);
        let source_catalog = definition.production_catalog(module_id);
        let mut grammar = Grammar::from_program_sentences(
            &sentences,
            &source_catalog,
            SortSynonyms::of_module(definition, module_id)
                .denotations()
                .clone(),
        )
        .map_err(grammar_error)?;
        let (view, unruled) = program_lexeme_view(definition, module_id);
        grammar.judge_halts_in(view, unruled);
        match syntax {
            ProgramSyntax::Program => {}
            ProgramSyntax::GroundValues => {
                super::config::add_ground_k_sequence_syntax(&mut grammar).map_err(grammar_error)?;
            }
        }
        let parametric_productions = source_catalog
            .productions()
            .filter(|(_, production)| {
                matches!(
                    production,
                    Sentence::Production { parameters, .. } if !parameters.is_empty()
                )
            })
            .map(|(id, _)| source_catalog.identity(id))
            .collect();
        let labels = sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::Production {
                    label: Some(label), ..
                } => Some(label.name.clone()),
                _ => None,
            })
            .collect();
        let productions = source_catalog
            .productions()
            .filter_map(|(id, sentence)| {
                let Sentence::Production {
                    label,
                    parameters,
                    sort,
                    items,
                    attributes,
                } = sentence
                else {
                    return None;
                };
                let identity = source_catalog.identity(id);
                let fields = items
                    .iter()
                    .filter_map(|item| match item {
                        ProductionItem::NonTerminal { sort, name } => Some((sort, name)),
                        ProductionItem::Terminal(_) | ProductionItem::RegexTerminal { .. } => None,
                    })
                    .enumerate()
                    .map(|(index, (sort, name))| ProductionField {
                        index,
                        name: name.clone(),
                        sort: sort.clone(),
                    })
                    .collect();
                Some((
                    identity,
                    ProductionMetadata {
                        id: identity,
                        sort: sort.clone(),
                        parameters: parameters.clone(),
                        label: label.clone(),
                        token: attributes.has(AttributeKey::Token),
                        fields,
                    },
                ))
            })
            .collect();
        let locations = Locations::of(&sentences, &source_catalog);
        Ok(Self {
            module: module.to_owned(),
            grammar,
            parametric_productions,
            labels,
            productions,
            locations,
        })
    }

    pub fn module(&self) -> &str {
        &self.module
    }

    /// Whether a production of this parser's grammar has the label `name` (a K label name,
    /// `SetItem`): whether program text written for it reads as a term applying it. A user
    /// list's terminator is counted: the parser puts it in where a list's elements end, and
    /// reads no text at a `List`'s position as it, though no program writes its terminal
    /// (`.Ints`). A bracket's label is listed too, though no term applies it, since the parser
    /// erases a bracket.
    pub fn has_label(&self, name: &str) -> bool {
        self.labels.contains(name)
    }

    /// The sort a start spelling denotes in this parser's module's full view.
    pub fn start_sort<'s>(&'s self, spelling: &'s Sort) -> &'s Sort {
        self.grammar.start_sort(spelling)
    }

    /// Parse a program read from no file (standard input, or text given as an argument), without
    /// claiming that it belongs to a known logical source: [`Self::parse_file`] with the file name
    /// [`UNNAMED_PROGRAM`].
    ///
    /// Production and sort metadata remain available, but source spans are omitted.
    /// Use [`Self::parse_with_provenance`] when the caller owns a [`SourceId`].
    pub fn parse(
        &self,
        start_sort: &Sort,
        source: &str,
    ) -> Result<ParsedProgram, ProgramParseError> {
        self.parse_file(start_sort, source, UNNAMED_PROGRAM)
    }

    /// Parse a program read from the file `file`, the name the `#location` wrappers of its
    /// `[locations]` sorts carry.
    pub fn parse_file(
        &self,
        start_sort: &Sort,
        source: &str,
        file: &str,
    ) -> Result<ParsedProgram, ProgramParseError> {
        self.parse_within(start_sort, source, file, DiagnosticWork::from_environment())
    }

    /// This parser, with every ambiguity it reports listing its readings ([`Self::parse_readings`]).
    #[must_use]
    pub fn listing_readings(mut self) -> Self {
        self.grammar.list_readings();
        self
    }

    /// Every reading of `source` at `start_sort`: the one a parse ([`Self::parse`]) returns, or,
    /// for a parser made with [`Self::listing_readings`], where the text is ambiguous and its
    /// readings number at most [`LISTED_READINGS`](super::LISTED_READINGS), each of them as a
    /// parse would return it were it the only one, in term order. A reader that holds the term a
    /// text was printed from asks with it whether that term is among the readings; a program,
    /// which must read one way, is parsed with [`Self::parse`].
    ///
    /// # Errors
    ///
    /// The error of [`Self::parse`], an ambiguity whose readings are not listed included.
    pub fn parse_readings(
        &self,
        start_sort: &Sort,
        source: &str,
    ) -> Result<Vec<ParsedProgram>, ProgramParseError> {
        match self.parse(start_sort, source) {
            Ok(program) => Ok(vec![program]),
            Err(error) => match &*error.error {
                ParseError::Ambiguous { readings, .. } if !readings.is_empty() => Ok(readings
                    .iter()
                    .map(|reading| {
                        ParsedProgram(
                            without_source_spans(self.locate(
                                start_sort,
                                source,
                                UNNAMED_PROGRAM,
                                reading.clone(),
                            )),
                            error.readings.clone(),
                        )
                    })
                    .collect()),
                _ => Err(error),
            },
        }
    }

    /// `parse_file`, with the diagnostic of a failure limited to `diagnostic_work`.
    fn parse_within(
        &self,
        start_sort: &Sort,
        source: &str,
        file: &str,
        diagnostic_work: DiagnosticWork,
    ) -> Result<ParsedProgram, ProgramParseError> {
        let (parsed, readings) =
            self.grammar
                .parse_recording_with_diagnostic_work(start_sort, source, diagnostic_work);
        self.parsed(start_sort, source, file, parsed, readings, true)
    }

    /// A parse's result as a program: the term located in `file` (its source spans removed
    /// unless `spans`), or the failure, each with the readings the parse rests on.
    fn parsed(
        &self,
        start_sort: &Sort,
        source: &str,
        file: &str,
        parsed: Result<Term, ParseError>,
        readings: Vec<ParameterReading>,
        without_spans: bool,
    ) -> Result<ParsedProgram, ProgramParseError> {
        match parsed {
            Ok(term) => {
                let term = self.locate(start_sort, source, file, term);
                let term = if without_spans {
                    without_source_spans(term)
                } else {
                    term
                };
                Ok(ParsedProgram(term, readings))
            }
            Err(error) => {
                let mut error = self.parse_error(start_sort, source, error);
                error.readings = readings;
                Err(error)
            }
        }
    }

    /// `term`, parsed from `source` at `start_sort`, with its `[locations]` sorts located in
    /// `file`.
    fn locate(&self, start_sort: &Sort, source: &str, file: &str, term: Term) -> Term {
        match &self.locations {
            Some(locations) => locations.locate(
                term,
                self.grammar.start_sort(start_sort),
                &ProgramText { source, file },
            ),
            None => term,
        }
    }

    /// The failure to parse `source` as `start_sort`: each subterm an ambiguity report names is
    /// located by line and column in `source`, the text the user wrote.
    fn parse_error(
        &self,
        start_sort: &Sort,
        source: &str,
        mut error: ParseError,
    ) -> ProgramParseError {
        locate_ambiguity_places_in_text(&mut error, source);
        ProgramParseError {
            module: self.module.clone(),
            start_sort: start_sort.clone(),
            error: Box::new(error),
            item_attempt: None,
            readings: Vec::new(),
        }
    }

    /// Parse a K-declared configuration binding, preferring an existing item reading.
    /// Only absence of a reading permits trying the grammar's existing K entry;
    /// ambiguity, inference and validation failures retain their original diagnostics.
    ///
    /// An item attempt whose diagnostic stopped at its work limit (`DiagnosticWork`) has not
    /// decided whether the input has a reading that breaks a relation, which is not an absence of
    /// a reading. Where the K entry then accepts the input, the item attempt is decided again
    /// without the limit, so that whether the binding is accepted never depends on it.
    pub fn parse_configuration_k_value(
        &self,
        source: &str,
    ) -> Result<ParsedProgram, ProgramParseError> {
        self.parse_configuration_k_value_within(source, DiagnosticWork::from_environment())
    }

    fn parse_configuration_k_value_within(
        &self,
        source: &str,
        diagnostic_work: DiagnosticWork,
    ) -> Result<ParsedProgram, ProgramParseError> {
        let item = Sort::new("KItem");
        let file = UNNAMED_PROGRAM;
        match self.parse_within(&item, source, file, diagnostic_work) {
            Ok(program) => Ok(program),
            Err(item_attempt) if matches!(*item_attempt.error, ParseError::NoParse { .. }) => {
                let program = self
                    .parse_within(&Sort::new("K"), source, file, diagnostic_work)
                    .map_err(|mut error| {
                        error.item_attempt = Some(Box::new(item_attempt.clone()));
                        error
                    })?;
                if !matches!(
                    *item_attempt.error,
                    ParseError::NoParse {
                        work_limit: Some(_),
                        ..
                    }
                ) {
                    return Ok(program);
                }
                match self.parse_within(&item, source, file, DiagnosticWork::Unlimited) {
                    Err(item_attempt)
                        if matches!(*item_attempt.error, ParseError::NoParse { .. }) =>
                    {
                        Ok(program)
                    }
                    Err(error) => Err(error),
                    Ok(_) => unreachable!("an input the item grammar rejected is rejected again"),
                }
            }
            Err(error) => Err(error),
        }
    }

    /// Parse a program whose byte zero belongs to `source_id`, read from no file (see
    /// [`Self::parse`]).
    pub fn parse_with_provenance(
        &self,
        start_sort: &Sort,
        source: &str,
        source_id: SourceId,
    ) -> Result<ParsedProgram, ProgramParseError> {
        let (parsed, readings) = self
            .grammar
            .parse_recording_with_provenance(start_sort, source, source_id, 0);
        self.parsed(start_sort, source, UNNAMED_PROGRAM, parsed, readings, false)
    }

    /// Present a parse as user-facing KAST: remove from its labels the sort arguments that
    /// inference supplied for this parser's parametric productions.
    pub fn present(&self, program: ParsedProgram) -> PresentedProgram {
        PresentedProgram(strip_inferred_parameters(
            program.0,
            &self.parametric_productions,
        ))
    }

    /// Parse a program for user-facing KAST; see [`Self::present`].
    pub fn parse_for_presentation(
        &self,
        start_sort: &Sort,
        source: &str,
    ) -> Result<PresentedProgram, ProgramParseError> {
        self.parse(start_sort, source)
            .map(|program| self.present(program))
    }

    /// Purely observational left-to-right scanner walk recording every winning `#Layout` match
    /// (and any tied layout patterns at equal longest match) for `source`.
    ///
    /// Does not mutate parser state or affect parsing.
    #[must_use]
    pub fn observe_layout(&self, source: &str) -> LayoutObservation {
        self.grammar.observe_layout(source)
    }

    /// Extract iterative preorder occurrence spans and referenced typed production metadata from
    /// an annotated `term` (such as `self.present(self.parse_with_provenance(...)?) .term()`).
    ///
    /// [`ParseProvenance::productions`] contains metadata for every referenced production identity
    /// declared in this parser's grammar catalog.
    #[must_use]
    pub fn extract_provenance(&self, term: &Term) -> ParseProvenance {
        let mut occurrences = Vec::new();
        let mut productions = BTreeMap::new();
        let mut stack: Vec<(&Term, Option<usize>, Option<usize>)> = vec![(term, None, None)];
        while let Some((mut node, parent, child_index)) = stack.pop() {
            let mut span = None;
            let mut production = None;
            while let Term::Annotated {
                term: inner,
                metadata,
            } = node
            {
                if span.is_none() {
                    span = metadata.span;
                }
                if production.is_none() {
                    production = metadata.production;
                }
                node = inner;
            }
            let index = occurrences.len();
            if let Some(identity) = production
                && let Some(meta) = self.productions.get(&identity)
            {
                productions.entry(identity).or_insert_with(|| meta.clone());
            }
            occurrences.push(TermOccurrence {
                index,
                parent,
                child_index,
                start: span.map(|s| s.start),
                end: span.map(|s| s.end),
                production,
            });
            match node {
                Term::Apply { arguments, .. } => {
                    for (slot, argument) in arguments.iter().enumerate().rev() {
                        stack.push((argument, Some(index), Some(slot)));
                    }
                }
                Term::Sequence(items) => {
                    for (slot, item) in items.iter().enumerate().rev() {
                        stack.push((item, Some(index), Some(slot)));
                    }
                }
                Term::Rewrite { left, right } => {
                    stack.push((right, Some(index), Some(1)));
                    stack.push((left, Some(index), Some(0)));
                }
                Term::As { pattern, alias } => {
                    stack.push((alias, Some(index), Some(1)));
                    stack.push((pattern, Some(index), Some(0)));
                }
                Term::Token { .. }
                | Term::Variable { .. }
                | Term::InjectedLabel(_)
                | Term::Annotated { .. } => {}
            }
        }
        ParseProvenance {
            occurrences,
            productions,
        }
    }
}

#[cfg(feature = "cli")]
pub(crate) fn program_start_sort(
    definition: &ResolvedDefinition,
    module: ModuleId,
    spelling: &Sort,
) -> Sort {
    SortSynonyms::of_module(definition, module)
        .denotations()
        .denote(spelling)
        .clone()
}

/// The view a halt of `module`'s program parse is judged in ([`Grammar::lexing_walk`]), and the
/// sorts whose regex lexemes that view may not hold, on which no halt rests.
///
/// A main syntax module whose imports reach `ID-SYNTAX`, through public imports below a direct
/// one, has `ID-SYNTAX-PROGRAM-PARSING` in its program parser's view, and with it `Id`'s regex
/// at `prec(1)` and K's `#LowerId` and `#UpperId` at `prec(2)` (`kk:t438-id-syntax-program-view`,
/// settled for `Id`): they compete, and the view names that entry as its basis. What reaches
/// `ID-SYNTAX` only through a private direct import is not ruled, nor is the view of a module
/// reaching `KVAR-SYNTAX`: krust's program grammar holds `ID-SYNTAX-PROGRAM-PARSING` and
/// `KVAR-SYNTAX-PROGRAM-PARSING` there all the same, and keeps lexing with them as before, but no
/// halt rests on the lexemes they bring (`Id`, `KVar`, `#LowerId`, `#UpperId`), unless a ruled
/// reach of `ID-SYNTAX` puts the ones it brings in view.
pub(crate) fn program_lexeme_view(
    definition: &ResolvedDefinition,
    module: ModuleId,
) -> (LexingView, BTreeSet<Sort>) {
    let reaches = |from: ModuleId, target: &str| {
        let mut pending = vec![from];
        let mut seen = BTreeSet::new();
        // Invariant: `seen` holds the modules whose public imports were pushed.
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            if definition.module(current).name == target {
                return true;
            }
            pending.extend(
                definition
                    .direct_imports(current)
                    .into_iter()
                    .filter(|import| import.public)
                    .map(|import| import.module),
            );
        }
        false
    };
    let (mut id_public, mut id_private, mut kvar) = (false, false, false);
    for import in definition.direct_imports(module) {
        let id = reaches(import.module, "ID-SYNTAX");
        if import.public {
            id_public |= id;
        } else {
            id_private |= id;
        }
        kvar |= reaches(import.module, "KVAR-SYNTAX");
    }
    let mut unruled = BTreeSet::new();
    if id_private && !id_public {
        unruled.insert(Sort::new("Id"));
    }
    if kvar {
        unruled.insert(Sort::new("KVar"));
    }
    if (id_private || kvar) && !id_public {
        unruled.extend([Sort::new("#LowerId"), Sort::new("#UpperId")]);
    }
    let view = if id_public {
        LexingView::ProgramWithIdSyntax
    } else {
        LexingView::Program
    };
    (view, unruled)
}

/// Build the program grammar sentence set shared by the in-process parser and generated parsers.
///
/// Keeping this boundary in one place prevents standalone parser generation from drifting from
/// the import substitution, named projection, and KItem subsort rules used by [`ProgramParser`].
pub(crate) fn prepared_program_sentences(
    definition: &ResolvedDefinition,
    module: ModuleId,
) -> Vec<Sentence> {
    prepared_program_sentences_with(definition, module, false)
}

/// Build the standalone Bison grammar after removing sentences declared by `not-lr1` modules.
///
/// K applies this module filter before it concretizes parametric productions. In particular,
/// excluding `ML-SYNTAX` prevents its generic logical productions from being instantiated at
/// every user sort and turning a two-sort program grammar into a large IELR automaton.
#[cfg(any(feature = "cli", test))]
pub(crate) fn prepared_bison_program_sentences(
    definition: &ResolvedDefinition,
    module: ModuleId,
) -> Vec<Sentence> {
    prepared_program_sentences_with(definition, module, true)
}

fn prepared_program_sentences_with(
    definition: &ResolvedDefinition,
    module: ModuleId,
    exclude_not_lr1: bool,
) -> Vec<Sentence> {
    let mut sentences = program_sentences(definition, module, exclude_not_lr1);
    sentences.extend(named_projection_productions(&sentences));
    with_kitem_subsorts(sentences)
}

/// The definition against which a parsed program is converted: every module gains the
/// named-field projection productions of its own productions, as the parsing grammars declare
/// them (`named_projection_productions`), so that the projection applied by a program has a
/// production, a signature and a KORE symbol before the kompile pass adds its rules. The
/// compiled definition already carries the same productions from `generate_sort_projections`.
pub fn definition_with_named_projections(definition: &Definition) -> Definition {
    let mut output = definition.clone();
    for module in &mut output.modules {
        let generated =
            named_projection_productions(module.local_sentences.iter().map(Arc::as_ref));
        module
            .local_sentences
            .extend(generated.into_iter().map(Arc::new));
    }
    output
}

/// The file name a program's locations carry when it was read from no file: from standard input,
/// or given as text on a command line or to a library call. No file is named `-` on a command
/// line that takes a program path, where `-` already means standard input.
pub const UNNAMED_PROGRAM: &str = "-";

/// The file name a program read from `path` carries in its locations: the path as it was given,
/// each of its bytes that is not part of a UTF-8 sequence read as the code point of its value, so
/// that a path names one sequence of characters whatever bytes it holds.
pub fn program_file_name(path: &std::path::Path) -> String {
    let mut name = String::new();
    for chunk in path.as_os_str().as_encoded_bytes().utf8_chunks() {
        name.push_str(chunk.valid());
        name.extend(chunk.invalid().iter().copied().map(char::from));
    }
    name
}

/// The label of `syntax {Sort} Sort ::= #location(Sort, String, Int, Int, Int, Int)`, module
/// `K-LOCATIONS` of `kast.md`: a term, the file of its text, and the first line and column of that
/// text and the line and column just after it.
pub(crate) const LOCATION_LABEL: &str = "#location";

/// A program's text and the file name its locations carry.
struct ProgramText<'a> {
    source: &'a str,
    file: &'a str,
}

/// How a parse is located.
///
/// A sort that declares `[locations]` asks that each term of that sort a program's text denotes
/// carry where that text is: such a term `t` is the term `#location{S}(t, file, l1, c1, l2, c2)`,
/// lines and columns as in diagnostics (`location::advance`), the end the position after the
/// text's last character. A term is of sort `S` in two ways, so it is located at `S` when either
/// is `S`:
///
/// - its own sort, the result sort of the production that built it, or a token's sort;
/// - the sort of its position, the argument of its parent production or the start sort, which a
///   term of a subsort fills through that subsort: `1` at an `Exp` position of `Exp ::= Int` is
///   an expression, located as one even when `Int` asks for nothing.
///
/// A term located at its position's sort `S` but of another sort `A` is placed under the wrapper
/// by its injection, `#location{S}(inj{A, S}(t), ...)`: the instance of `#location` is the sort
/// the term is located at, and the injection states it where the instance is inferred again from
/// the argument's sort (macro expansion erases a parse's instances), which would otherwise give
/// the least instance, `A`. When both sorts ask and differ, the term is located at its own sort
/// inside its location at its position's sort, `#location{S}(inj{A, S}(#location{A}(t, ...)), ...)`. A
/// subsort chain between the two sorts has no text of its own, so its intermediate sorts locate
/// nothing, and the result does not depend on which chain a parse went through. A term whose text
/// is empty, such as a list's terminator, is located at the empty span where it stands.
#[derive(Clone, Debug)]
struct Locations {
    sorts: BTreeSet<SortHead>,
    /// The productions of the parser's catalog, by the identity a parse records.
    productions: BTreeMap<ProductionIdentity, ProductionShape>,
}

/// A production's parameters, result sort and argument sorts (its nonterminals, in order).
#[derive(Clone, Debug)]
struct ProductionShape {
    parameters: Vec<Sort>,
    result: Sort,
    arguments: Vec<Sort>,
}

impl ProductionShape {
    /// `sort` with each of this production's parameters replaced by its sort in `instance`.
    fn instance(&self, sort: &Sort, instance: &[Sort]) -> Sort {
        if let Some(index) = self
            .parameters
            .iter()
            .position(|parameter| parameter == sort)
        {
            return instance[index].clone();
        }
        Sort::with_parameters(
            sort.name.clone(),
            sort.parameters
                .iter()
                .map(|sort| self.instance(sort, instance))
                .collect(),
        )
    }
}

impl Locations {
    /// The locations of the grammar of `sentences`, whose parses record identities of `catalog`;
    /// `None` when no sort declares `[locations]`.
    fn of(sentences: &[Sentence], catalog: &ProductionCatalog<'_>) -> Option<Self> {
        let sort_catalog = SortCatalog::from_visible(sentences.iter());
        let sorts = sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::SyntaxSort { sort, .. } | Sentence::Production { sort, .. } => {
                    Some(SortHead::from(sort))
                }
                _ => None,
            })
            .filter(|sort| {
                sort_catalog
                    .attributes_for(sort)
                    .is_some_and(|attributes| attributes.value(AttributeKey::Locations).is_some())
            })
            .collect::<BTreeSet<_>>();
        if sorts.is_empty() {
            return None;
        }
        let productions = catalog
            .productions()
            .filter_map(|(id, production)| match production {
                Sentence::Production {
                    parameters,
                    sort,
                    items,
                    ..
                } => Some((
                    catalog.identity(id),
                    ProductionShape {
                        parameters: parameters.clone(),
                        result: sort.clone(),
                        arguments: items
                            .iter()
                            .filter_map(|item| match item {
                                ProductionItem::NonTerminal { sort, .. } => Some(sort.clone()),
                                ProductionItem::RegexTerminal { .. }
                                | ProductionItem::Terminal(_) => None,
                            })
                            .collect(),
                    },
                )),
                _ => None,
            })
            .collect();
        Some(Self { sorts, productions })
    }

    fn located(&self, sort: &Sort) -> bool {
        self.sorts.contains(&SortHead::from(sort))
    }

    /// `term`, a parse of `text` at `start`, located.
    fn locate(&self, term: Term, start: &Sort, text: &ProgramText<'_>) -> Term {
        let mut offsets = Vec::new();
        span_offsets(&term, &mut offsets);
        let positions = TextPositions::new(text.source, offsets);
        self.locate_at(term, Some(start), text.file, &positions)
    }

    /// `term`, at a position of sort `position` when that is known, located.
    fn locate_at(
        &self,
        term: Term,
        position: Option<&Sort>,
        file: &str,
        positions: &TextPositions,
    ) -> Term {
        let metadata = term.metadata().cloned();
        let shape = metadata
            .as_ref()
            .and_then(|metadata| metadata.production)
            .and_then(|production| self.productions.get(&production));
        let locate =
            |term, position: Option<&Sort>| self.locate_at(term, position, file, positions);
        let (term, own) = match term.into_unannotated().into_parts() {
            TermParts::Apply { label, arguments } => {
                let shape = shape.filter(|shape| {
                    shape.arguments.len() == arguments.len()
                        && shape.parameters.len() == label.parameters.len()
                });
                let arguments = arguments
                    .into_iter()
                    .enumerate()
                    .map(|(index, argument)| {
                        let position = shape.map(|shape| {
                            shape.instance(&shape.arguments[index], &label.parameters)
                        });
                        locate(argument, position.as_ref())
                    })
                    .collect();
                let own = shape.map(|shape| shape.instance(&shape.result, &label.parameters));
                (Term::Apply { label, arguments }, own)
            }
            TermParts::Token { token, sort } => {
                let own = Some(sort.clone());
                (Term::Token { token, sort }, own)
            }
            TermParts::Rewrite { left, right } => (
                Term::Rewrite {
                    left: Box::new(locate(*left, None)),
                    right: Box::new(locate(*right, None)),
                },
                None,
            ),
            TermParts::As { pattern, alias } => (
                Term::As {
                    pattern: Box::new(locate(*pattern, None)),
                    alias: Box::new(locate(*alias, None)),
                },
                None,
            ),
            TermParts::Sequence(items) => (
                Term::Sequence(items.into_iter().map(|item| locate(item, None)).collect()),
                None,
            ),
            leaf @ (TermParts::InjectedLabel(_) | TermParts::Variable { .. }) => {
                (Term::from(leaf), None)
            }
            TermParts::Annotated { .. } => unreachable!("into_unannotated strips metadata"),
        };
        let Some(metadata) = metadata else {
            return term;
        };
        let location = metadata
            .span
            .and_then(|span| positions.location(span.start, span.end));
        let mut term = term.with_metadata(metadata);
        let Some(location) = location else {
            return term;
        };
        if let Some(own) = own.as_ref().filter(|own| self.located(own)) {
            term = location_term(own, term, file, location);
        }
        if let Some(position) =
            position.filter(|position| self.located(position) && own.as_ref() != Some(*position))
        {
            if let Some(own) = &own {
                term = Term::Apply {
                    label: Label::with_parameters(
                        WellKnownSymbol::Inj.as_str(),
                        vec![own.clone(), position.clone()],
                    ),
                    arguments: vec![term],
                };
            }
            term = location_term(position, term, file, location);
        }
        term
    }
}

/// Every span boundary in `term`.
fn span_offsets(term: &Term, offsets: &mut Vec<usize>) {
    if let Some(span) = term.metadata().and_then(|metadata| metadata.span) {
        offsets.extend([span.start, span.end]);
    }
    match term.unannotated() {
        Term::Apply { arguments, .. } => {
            for argument in arguments {
                span_offsets(argument, offsets);
            }
        }
        Term::Rewrite { left, right } => {
            span_offsets(left, offsets);
            span_offsets(right, offsets);
        }
        Term::As { pattern, alias } => {
            span_offsets(pattern, offsets);
            span_offsets(alias, offsets);
        }
        Term::Sequence(items) => {
            for item in items {
                span_offsets(item, offsets);
            }
        }
        Term::InjectedLabel(_)
        | Term::Variable { .. }
        | Term::Token { .. }
        | Term::Annotated { .. } => {}
    }
}

/// `#location{sort}(term, file, ...)` with the lines and columns of `location`; `term` is of sort
/// `sort`.
fn location_term(sort: &Sort, term: Term, file: &str, location: Location) -> Term {
    let int = |value: u32| Term::Token {
        token: value.to_string(),
        sort: Sort::builtin(BuiltinSort::Int),
    };
    Term::Apply {
        label: Label {
            name: LOCATION_LABEL.to_owned(),
            parameters: vec![sort.clone()],
        },
        arguments: vec![
            term,
            Term::Token {
                token: crate::kast::string::quote(file),
                sort: Sort::builtin(BuiltinSort::String),
            },
            int(location.start_line),
            int(location.start_column),
            int(location.end_line),
            int(location.end_column),
        ],
    }
}

fn without_source_spans(term: Term) -> Term {
    crate::stack::guarded(|| match term.into_parts() {
        TermParts::Annotated { term, mut metadata } => {
            metadata.span = None;
            without_source_spans(*term).with_metadata(metadata)
        }
        TermParts::Rewrite { left, right } => Term::Rewrite {
            left: Box::new(without_source_spans(*left)),
            right: Box::new(without_source_spans(*right)),
        },
        TermParts::As { pattern, alias } => Term::As {
            pattern: Box::new(without_source_spans(*pattern)),
            alias: Box::new(without_source_spans(*alias)),
        },
        TermParts::Sequence(items) => {
            Term::Sequence(items.into_iter().map(without_source_spans).collect())
        }
        TermParts::Apply { label, arguments } => Term::Apply {
            label,
            arguments: arguments.into_iter().map(without_source_spans).collect(),
        },
        term @ (TermParts::InjectedLabel(_)
        | TermParts::Variable { .. }
        | TermParts::Token { .. }) => Term::from(term),
    })
}

/// Parse one program using the concrete syntax visible from `module`.
pub fn parse_program(
    definition: &Definition,
    module: &str,
    start_sort: &Sort,
    source: &str,
    source_id: SourceId,
) -> Result<ParsedProgram, ProgramError> {
    let parser = ProgramParser::new(definition, module)?;
    parser
        .parse_with_provenance(start_sort, source, source_id)
        .map_err(ProgramError::Parse)
}

fn program_sentences(
    definition: &ResolvedDefinition,
    module: ModuleId,
    exclude_not_lr1: bool,
) -> Vec<Sentence> {
    let mut sentences = Vec::new();
    walk_program_syntax_modules(definition, module, &mut |collected, scope| {
        if exclude_not_lr1
            && definition
                .module(collected)
                .attributes
                .value(AttributeKey::NotLr1)
                .is_some()
        {
            return;
        }
        match scope {
            SyntaxScope::Public => {
                append_unique_syntax(&mut sentences, definition.public_sentences(collected));
            }
            SyntaxScope::Local => append_unique_syntax(
                &mut sentences,
                definition
                    .module(collected)
                    .local_sentences
                    .iter()
                    .map(std::sync::Arc::as_ref),
            ),
        }
    });
    sentences
}

/// Which of a module's sentences the program grammar collects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SyntaxScope {
    /// Its public sentences: a module reached through an import.
    Public,
    /// Its local sentences: the program module itself.
    Local,
}

/// Call `visit` with every module whose syntax the program grammar of `module` collects, in
/// collection order: each direct import (private ones included) and, below it, only public
/// imports, every import replaced by its `-PROGRAM-PARSING` companion where one exists (unless
/// `module` is itself a companion), and last `module` itself. A module may be visited once with
/// and once without substitution below it.
fn walk_program_syntax_modules(
    definition: &ResolvedDefinition,
    module: ModuleId,
    visit: &mut impl FnMut(ModuleId, SyntaxScope),
) {
    let substitute_imports = !definition
        .module(module)
        .name
        .ends_with(PROGRAM_PARSING_POSTFIX);

    let mut visited = BTreeSet::new();
    for import in definition.direct_imports(module) {
        let (imported, substituted) = if substitute_imports {
            program_import(definition, import.module)
        } else {
            (import.module, false)
        };
        collect_public_signature(
            definition,
            imported,
            substitute_imports && !substituted,
            &mut visited,
            visit,
        );
    }
    visit(module, SyntaxScope::Local);
}

/// `PROGRAM-LISTS` extends a program grammar with `KItem ::= S` for every
/// non-parser, non-list sort in the syntax-module signature. These productions
/// participate in both parsing and sort inference and lower transparently.
fn with_kitem_subsorts(mut sentences: Vec<Sentence>) -> Vec<Sentence> {
    let sorts = {
        let catalog = SortCatalog::from_visible(sentences.iter());
        catalog
            .all_sorts()
            .iter()
            .filter(|sort| {
                sort.role().has_implicit_kitem_subsort() && !catalog.list_sorts().contains(sort)
            })
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut generated = Attributes::default();
    generated.mark(AttributeKey::GeneratedRuleSyntax);
    for sort in sorts {
        sentences.push(Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("KItem"),
            items: vec![ProductionItem::NonTerminal { sort, name: None }],
            attributes: generated.clone(),
        });
    }
    sentences
}

/// Visit, below an import of the program module, each module whose public signature the program
/// grammar collects ([`walk_program_syntax_modules`]).
fn collect_public_signature(
    definition: &ResolvedDefinition,
    module: ModuleId,
    substitute_imports: bool,
    visited: &mut BTreeSet<(ModuleId, bool)>,
    visit: &mut impl FnMut(ModuleId, SyntaxScope),
) {
    // Invariant: `visited` contains expanded `(module, substitution)` states; recursion follows
    // one public import and visits each state once, after its imports.
    if !visited.insert((module, substitute_imports)) {
        return;
    }
    for import in definition
        .direct_imports(module)
        .into_iter()
        .filter(|import| import.public)
    {
        let (imported, substituted) = if substitute_imports {
            program_import(definition, import.module)
        } else {
            (import.module, false)
        };
        collect_public_signature(
            definition,
            imported,
            substitute_imports && !substituted,
            visited,
            visit,
        );
    }
    visit(module, SyntaxScope::Public);
}

fn program_import(definition: &ResolvedDefinition, module: ModuleId) -> (ModuleId, bool) {
    let imported_name = &definition.module(module).name;
    let companion_name = format!("{imported_name}{PROGRAM_PARSING_POSTFIX}");
    definition
        .module_id(&companion_name)
        .map_or((module, false), |companion| (companion, true))
}

/// Append the syntax declarations of `incoming` not equivalent to one already collected.
///
/// A program grammar is the syntax its module sees, and only syntax declarations define it
/// ([`Sentence::is_syntax`]): every step that builds the grammar from the collected set reads
/// productions, sort declarations, synonyms, lexical identifiers and priority and associativity
/// declarations, and skips every other sentence. Rules, claims, contexts and configuration
/// declarations are therefore never collected, so a parser's preparation neither copies nor
/// compares their terms, whatever their size or depth.
fn append_unique_syntax<'a>(
    sentences: &mut Vec<Sentence>,
    incoming: impl IntoIterator<Item = &'a Sentence>,
) {
    let mut seen = EquivalenceAccumulator::from_sentences(sentences.iter());
    let accepted = incoming
        .into_iter()
        .filter(|sentence| sentence.is_syntax())
        .filter(|sentence| push_if_inequivalent(&mut seen, sentence))
        .cloned()
        .collect::<Vec<_>>();
    sentences.extend(accepted);
}

/// Remove, from every label of `term` built by one of `parametric_productions`, the sort
/// arguments that sort inference supplied.
///
/// A user-facing KAST term describes the parse of the user's text. That text wrote no sort
/// argument for a parametric production: inference instantiated the production's parameters to
/// type the term, so the arguments are facts of the typed term, not of the text. Labels of
/// non-parametric productions, labels without production metadata, and every other node are kept.
fn strip_inferred_parameters(
    term: Term,
    parametric_productions: &BTreeSet<ProductionIdentity>,
) -> Term {
    crate::stack::guarded(|| {
        let metadata = term.metadata().cloned();
        let inferred_production_parameters = metadata
            .as_ref()
            .and_then(|metadata| metadata.production)
            .is_some_and(|production| parametric_productions.contains(&production));
        let rebuilt = match term.into_unannotated().into_parts() {
            TermParts::Apply {
                mut label,
                arguments,
            } => {
                if inferred_production_parameters {
                    label.parameters.clear();
                }
                Term::Apply {
                    label,
                    arguments: arguments
                        .into_iter()
                        .map(|argument| strip_inferred_parameters(argument, parametric_productions))
                        .collect(),
                }
            }
            TermParts::InjectedLabel(mut label) => {
                if inferred_production_parameters {
                    label.parameters.clear();
                }
                Term::InjectedLabel(label)
            }
            TermParts::Rewrite { left, right } => Term::Rewrite {
                left: Box::new(strip_inferred_parameters(*left, parametric_productions)),
                right: Box::new(strip_inferred_parameters(*right, parametric_productions)),
            },
            TermParts::As { pattern, alias } => Term::As {
                pattern: Box::new(strip_inferred_parameters(*pattern, parametric_productions)),
                alias: Box::new(strip_inferred_parameters(*alias, parametric_productions)),
            },
            TermParts::Sequence(items) => Term::Sequence(
                items
                    .into_iter()
                    .map(|item| strip_inferred_parameters(item, parametric_productions))
                    .collect(),
            ),
            leaf @ (TermParts::Variable { .. } | TermParts::Token { .. }) => Term::from(leaf),
            TermParts::Annotated { .. } => unreachable!("into_unannotated strips metadata"),
        };
        match metadata {
            Some(metadata) => rebuilt.with_metadata(metadata),
            None => rebuilt,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parser(source: &str) -> ProgramParser {
        let parsed = crate::outer::parse("configuration-binding.k", source).unwrap();
        let definition = crate::outer::lower(&parsed, "MAIN").unwrap();
        ProgramParser::new(&definition, "MAIN").unwrap()
    }

    /// `source`'s module `MAIN` with the K prelude, as `kast` loads it.
    fn parser_with_prelude(source: &str) -> ProgramParser {
        let prelude = crate::builtin::embedded("prelude.md").expect("embedded prelude");
        let mut resolver = |_: &str, required: &str| {
            crate::builtin::embedded(required)
                .ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = crate::outer::load_with_options(
            crate::outer::ResolvedSource::new("main.k", source.to_owned()),
            "MAIN",
            &mut resolver,
            &crate::outer::LoadOptions {
                implicit_sources: vec![prelude],
                ..crate::outer::LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("MAIN loads: {error}"));
        ProgramParser::from_resolved(loaded.resolved(), "MAIN").unwrap()
    }

    /// A user list's terminator is a label program text writes, though not by its terminal
    /// `.Ints`: the parser reads it where a list's elements end, and as no text at all.
    #[test]
    fn a_user_list_terminator_is_a_label_program_text_writes() {
        let parser = parser_with_prelude(
            r#"
module MAIN
  imports INT-SYNTAX
  syntax Ints ::= List{Int, ","} [symbol(intsCons), terminator-symbol(intsNil)]
  syntax Data ::= nest(Ints) [symbol(nest)] | "nil" [symbol(nil)]
endmodule
"#,
        );
        assert!(parser.has_label("intsCons"));
        assert!(parser.has_label("nest"));
        assert!(parser.has_label("nil"));
        assert!(parser.has_label("intsNil"));
    }

    /// `A ::= A "λλ" A` is a prediction that no later token lets advance, but `A` matches the
    /// empty text (through the zero-width `Num`), so popping it reads the completions of `A`
    /// over no text, which builds nodes and registers them for the same-span cycle check. The
    /// cycle `D ::= D` found here is reported through those nodes, with the empty `D` it
    /// repeats, whether or not the recognition skips predictions no token can advance.
    #[test]
    fn a_skipped_prediction_does_not_change_the_cycle_reported() {
        let parser = parser_with_prelude(
            r#"
module MAIN
  syntax Num ::= r"[0-9]*" [token]
  syntax A ::= A "λλ" A [symbol(p2)] | B B [symbol(p1)]
      > C
  syntax B ::= B "⇒" B [symbol(p5)] | B "]" B [symbol(p4), left] | A | B ")" B [symbol(p6)]
      > Num | D B D "⇒" [symbol(p3)]
  syntax C ::= "(" C ")" [bracket] | "(" C ")" [bracket] | "-" ")" A [symbol(p7), prefer] | Num | "(" C ")" [symbol(p8)]
  syntax D ::= "" [symbol(p9)] | Num
      > D [symbol(p10)]
  syntax left p10
endmodule
"#,
        );
        let Err(error) = parser.parse(&Sort::new("A"), "42 ) 99 1 ⇒") else {
            panic!("the input has infinitely many parses");
        };
        assert!(
            error.to_string().ends_with(
                "derive D from itself without consuming input:\n    \
                 syntax D ::= D [symbol(p10)]\nwhere D matches the empty string."
            ),
            "{error}"
        );
    }

    #[test]
    fn configuration_k_binding_prefers_an_item_reading() {
        let parser = parser(
            r#"
module MAIN
  syntax KItem ::= "same" [symbol(item)]
  syntax K ::= "same" [symbol(whole)]
endmodule
"#,
        );
        assert_eq!(
            parser.parse_configuration_k_value("same").unwrap(),
            parser.parse(&Sort::new("KItem"), "same").unwrap(),
        );
    }

    #[test]
    fn configuration_k_binding_falls_back_only_after_no_item_reading() {
        let parser = parser(
            r#"
module MAIN
  syntax KItem ::= "item" [symbol(item)]
  syntax K ::= "whole" [symbol(whole)]
endmodule
"#,
        );
        assert_eq!(
            parser.parse_configuration_k_value("whole").unwrap(),
            parser.parse(&Sort::new("K"), "whole").unwrap(),
        );
        let error = parser.parse_configuration_k_value("missing").unwrap_err();
        assert_eq!(error.start_sort, Sort::new("K"));
        assert_eq!(
            error.item_attempt.as_ref().unwrap().start_sort,
            Sort::new("KItem")
        );
        assert!(error.to_string().contains("declared K"));
        assert!(error.to_string().contains("item attempt:"));
        assert!(error.to_string().contains("K attempt:"));
    }

    #[test]
    fn configuration_k_binding_retains_item_only_modules_and_missing_item_entry() {
        let item_only = parser(
            r#"
module MAIN
  syntax KItem ::= "item" [symbol(item)]
endmodule
"#,
        );
        assert_eq!(
            item_only.parse_configuration_k_value("item").unwrap(),
            item_only.parse(&Sort::new("KItem"), "item").unwrap()
        );
        let k_only = parser(
            r#"
module MAIN
  syntax K ::= "whole" [symbol(whole)]
endmodule
"#,
        );
        assert_eq!(
            k_only.parse_configuration_k_value("whole").unwrap(),
            k_only.parse(&Sort::new("K"), "whole").unwrap()
        );
    }

    #[test]
    fn a_program_ambiguity_locates_its_subterms_by_line_and_column() {
        let parser = parser(
            r#"
module MAIN
  syntax Exp ::= "x" [symbol(first)] | "x" [symbol(second)]
  syntax Pgm ::= "f" "(" Exp "," Exp ")" [symbol(f)]
endmodule
"#,
        );
        // Each `x` reads two ways independently, so the report names the two `x` as its
        // subterms, located in the program text from line 1, column 1.
        let error = parser.parse(&Sort::new("Pgm"), "f(x,\n  x)").unwrap_err();
        let ParseError::Ambiguous { places, .. } = &*error.error else {
            panic!("expected an ambiguity, got {error}");
        };
        let starts = places
            .iter()
            .map(|place| {
                place
                    .location
                    .map(|location| (location.start_line, location.start_column))
            })
            .collect::<Vec<_>>();
        assert_eq!(starts, [Some((1, 3)), Some((2, 3))]);
        let message = error.to_string();
        assert!(
            message.contains("Subterm 1 at 1:3:") && message.contains("Subterm 2 at 2:3:"),
            "{message}"
        );
    }

    #[test]
    fn configuration_k_binding_retains_ambiguous_item_diagnostic() {
        let parser = parser(
            r#"
module MAIN
  syntax KItem ::= "same" [symbol(first)] | "same" [symbol(second)]
  syntax K ::= "same" [symbol(whole)]
endmodule
"#,
        );
        let item_error = parser.parse(&Sort::new("KItem"), "same").unwrap_err();
        assert!(matches!(*item_error.error, ParseError::Ambiguous { .. }));
        assert_eq!(parser.parse_configuration_k_value("same"), Err(item_error));
    }

    /// Whether a `K` binding is accepted does not depend on the diagnostic's work limit: an item
    /// attempt abandoned at the limit has not decided that the input has no item reading, so
    /// where the `K` entry accepts, the item attempt is decided without the limit. Here every
    /// item reading of `a + ... + a - a - b` nests the non-associative `-` in itself, and the
    /// `K` entry reads the last `-` as its own: the item attempt's relation error is reported,
    /// within the limit or past it. (The sums below the `-` make the item attempt's diagnostic
    /// cubic, so that it reaches a limit proportional to its first attempt.)
    #[test]
    fn configuration_k_binding_does_not_depend_on_the_diagnostic_work_limit() {
        let parser = parser(
            r#"
module MAIN
  syntax KItem ::= "a" [symbol(a)] | "b" [symbol(b)]
                 | KItem "+" KItem [left, symbol(plus)]
                 > KItem "-" KItem [non-assoc, symbol(minus)]
  syntax K ::= KItem "-" "b" [symbol(whole)]
endmodule
"#,
        );
        let source = vec!["a"; 20].join(" + ") + " - a - b";
        let unlimited = parser
            .parse_configuration_k_value_within(&source, DiagnosticWork::Unlimited)
            .unwrap_err();
        assert!(
            matches!(*unlimited.error, ParseError::Associativity { .. }),
            "{unlimited}"
        );
        let limited = parser
            .parse_within(
                &Sort::new("KItem"),
                &source,
                UNNAMED_PROGRAM,
                DiagnosticWork::Limited { floor: 0 },
            )
            .unwrap_err();
        assert!(
            matches!(
                *limited.error,
                ParseError::NoParse {
                    work_limit: Some(_),
                    ..
                }
            ),
            "the item attempt must reach its limit: {limited}"
        );
        assert!(
            parser
                .parse_within(
                    &Sort::new("K"),
                    &source,
                    UNNAMED_PROGRAM,
                    DiagnosticWork::Limited { floor: 0 }
                )
                .is_ok()
        );
        assert_eq!(
            parser
                .parse_configuration_k_value_within(&source, DiagnosticWork::Limited { floor: 0 }),
            Err(unlimited)
        );
    }

    /// A definition whose two modules, the program module and one it imports, each hold a rule,
    /// a claim, a context, a context alias and a configuration declaration whose first term is
    /// `depth` levels deep.
    fn with_semantic_sentences(depth: usize) -> Definition {
        let parsed = crate::outer::parse(
            "semantic-sentences.k",
            r#"
module LIB
  syntax Nat ::= "z" [symbol(z)] | s(Nat) [symbol(s)]
endmodule

module MAIN
  imports LIB
  syntax KItem ::= "go" [symbol(go)]
endmodule
"#,
        )
        .unwrap();
        let mut definition = crate::outer::lower(&parsed, "MAIN").unwrap();
        let deep = || {
            (0..depth).fold(Term::apply("z", Vec::new()), |term, _| {
                Term::apply("s", vec![term])
            })
        };
        let side = || Term::variable("C");
        for module in &mut definition.modules {
            if module.name != "LIB" && module.name != "MAIN" {
                continue;
            }
            module.local_sentences.extend(
                [
                    Sentence::Rule {
                        body: deep(),
                        requires: side(),
                        ensures: side(),
                        attributes: Attributes::default(),
                    },
                    Sentence::Claim {
                        body: deep(),
                        requires: side(),
                        ensures: side(),
                        attributes: Attributes::default(),
                    },
                    Sentence::Context {
                        body: deep(),
                        requires: side(),
                        attributes: Attributes::default(),
                    },
                    Sentence::ContextAlias {
                        body: deep(),
                        requires: side(),
                        attributes: Attributes::default(),
                    },
                    Sentence::Configuration {
                        body: deep(),
                        ensures: side(),
                        attributes: Attributes::default(),
                    },
                ]
                .map(Arc::new),
            );
        }
        definition
    }

    /// A program grammar is the syntax its module sees: the sentence sets prepared for the
    /// in-process parser and for a generated Bison parser hold syntax declarations only, not the
    /// rules, claims, contexts and configuration declarations of the program module or of the
    /// modules it imports.
    #[test]
    fn program_grammar_sentences_are_syntax_declarations_only() {
        let definition = with_semantic_sentences(3);
        let resolved = ResolvedDefinition::resolve(&definition).unwrap();
        let module = resolved.module_id("MAIN").unwrap();
        for sentences in [
            prepared_program_sentences(&resolved, module),
            prepared_bison_program_sentences(&resolved, module),
        ] {
            assert!(
                sentences.iter().any(|sentence| matches!(
                    sentence,
                    Sentence::Production { label: Some(label), .. } if label.name == "s"
                )),
                "the imported syntax is part of the grammar"
            );
            let semantic = sentences
                .iter()
                .filter(|sentence| !sentence.is_syntax())
                .collect::<Vec<_>>();
            assert!(semantic.is_empty(), "{semantic:#?}");
        }
    }

    /// Preparing a program parser reads no semantic sentence, so the depth of a rule's terms
    /// does not bound it: a parser is built, and parses, beside rules 100,000 levels deep on a
    /// thread of 2 MiB of stack.
    #[test]
    fn a_program_parser_is_built_beside_semantic_sentences_of_any_depth() {
        let definition = with_semantic_sentences(100_000);
        std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                let resolved = ResolvedDefinition::resolve(&definition).unwrap();
                let parser = ProgramParser::from_resolved(&resolved, "MAIN").unwrap();
                let program = parser.parse(&Sort::new("KItem"), "go").unwrap();
                assert!(matches!(
                    program.typed_term().unannotated(),
                    Term::Apply { label, arguments } if label.name == "go" && arguments.is_empty()
                ));
            })
            .expect("the worker should spawn")
            .join()
            .expect("the worker should finish");
    }

    #[test]
    fn bison_preparation_excludes_not_lr1_module_sentences_before_concretization() {
        let parsed = crate::outer::parse(
            "not-lr1.k",
            r#"
module GENERIC-LOGIC [not-lr1]
  syntax {S} S ::= S "blocked" S [symbol(blocked)]
endmodule

module PROGRAM
  imports GENERIC-LOGIC
  syntax Pgm ::= "ok" [symbol(ok)]
endmodule
"#,
        )
        .unwrap();
        let definition = crate::outer::lower(&parsed, "PROGRAM").unwrap();
        let resolved = ResolvedDefinition::resolve(&definition).unwrap();
        let module = resolved.module_id("PROGRAM").unwrap();
        let contains_blocked = |sentences: &[Sentence]| {
            sentences.iter().any(|sentence| {
                matches!(sentence, Sentence::Production { items, .. }
                    if items.iter().any(|item| matches!(item, ProductionItem::Terminal(value) if value == "blocked")))
            })
        };

        assert!(contains_blocked(&prepared_program_sentences(
            &resolved, module
        )));
        assert!(!contains_blocked(&prepared_bison_program_sentences(
            &resolved, module
        )));
    }

    #[test]
    fn provenance_and_layout_cover_nested_delimiters_nelist_whitespace_comments_and_ties() {
        let parse_def = |src: &str, module: &str| {
            let parsed = crate::outer::parse("test.k", src).unwrap();
            let definition = crate::outer::lower(&parsed, module).unwrap();
            let resolved = ResolvedDefinition::resolve(&definition).unwrap();
            ProgramParser::from_resolved(&resolved, module).unwrap()
        };

        // 1. Nested closing braces + named fields + empty-separator NeList singleton spans.
        let parser = parse_def(
            r#"
module BLOCKS
  syntax Id ::= r"[a-z]+" [token]
  syntax Stmt ::= Id
                | "{" body:Stmts "}" [symbol(block)]
  syntax Stmts ::= NeList{Stmt, ""} [symbol(stmts)]
endmodule
"#,
            "BLOCKS",
        );
        let source = "{ { x } }";
        let plain = parser
            .parse_for_presentation(&Sort::new("Stmt"), source)
            .unwrap();
        let with_prov = parser.present(
            parser
                .parse_with_provenance(&Sort::new("Stmt"), source, SourceId(0))
                .unwrap(),
        );
        assert_eq!(plain.to_kast_text(), with_prov.to_kast_text());
        assert_eq!(
            plain.to_kast_json().unwrap(),
            with_prov.to_kast_json().unwrap()
        );
        let prov = parser.extract_provenance(with_prov.term());
        // Outer `{ { x } }` is [0, 9), inner `{ x }` is [2, 7), `x` is [4, 5).
        assert_eq!((prov.occurrences[0].start, prov.occurrences[0].end), (Some(0), Some(9)));
        let outer_prod = prov
            .productions
            .get(&prov.occurrences[0].production.unwrap())
            .unwrap();
        assert_eq!(outer_prod.label.as_ref().unwrap().name, "block");
        assert_eq!(outer_prod.fields.len(), 1);
        assert_eq!(outer_prod.fields[0].name.as_deref(), Some("body"));
        assert_eq!(outer_prod.fields[0].sort, Sort::new("Stmts"));
        // Every node in `{ { x } }`, including the NeList singleton cons + terminator, has a span.
        assert!(
            prov.occurrences
                .iter()
                .all(|occ| occ.start.is_some() && occ.end.is_some()),
            "every node should carry a span: {:#?}",
            prov.occurrences
        );
        assert!(
            prov.occurrences
                .iter()
                .any(|occ| occ.start == Some(2) && occ.end == Some(7)),
            "inner block span [2, 7) missing: {:#?}",
            prov.occurrences
        );
        assert!(
            prov.occurrences
                .iter()
                .any(|occ| occ.start == Some(4) && occ.end == Some(5)),
            "token `x` span [4, 5) missing: {:#?}",
            prov.occurrences
        );

        // 2. Equal-width whitespace vs block comment vs line comment layout observations.
        let pair_parser = parse_def(
            r#"
module PAIR
  syntax Id ::= r"[a-z]+" [token]
  syntax Pair ::= Id Id [symbol(pair)]
endmodule
"#,
            "PAIR",
        );
        let ws = pair_parser.observe_layout("a    b");
        let block = pair_parser.observe_layout("a/**/b");
        let line = pair_parser.observe_layout("a//x\nb");
        assert!(ws.complete && ws.observed_extent == 6 && ws.input_length == 6);
        assert!(block.complete && block.observed_extent == 6 && block.input_length == 6);
        assert!(line.complete && line.observed_extent == 6 && line.input_length == 6);
        assert_ne!(ws.spans, block.spans);
        assert_ne!(ws.spans, line.spans);
        assert_ne!(block.spans, line.spans);
        // Built-in kinds distinguish whitespace, block comments, and line comments without heuristics.
        use crate::inner::BuiltinLayoutKind;
        assert_eq!(
            ws.spans
                .iter()
                .map(|s| (s.start, s.end, ws.patterns[s.patterns[0]].builtin_kind))
                .collect::<Vec<_>>(),
            vec![
                (1, 2, Some(BuiltinLayoutKind::Whitespace)),
                (2, 3, Some(BuiltinLayoutKind::Whitespace)),
                (3, 4, Some(BuiltinLayoutKind::Whitespace)),
                (4, 5, Some(BuiltinLayoutKind::Whitespace)),
            ]
        );
        assert_eq!(
            block
                .spans
                .iter()
                .map(|s| (s.start, s.end, block.patterns[s.patterns[0]].builtin_kind))
                .collect::<Vec<_>>(),
            vec![(1, 5, Some(BuiltinLayoutKind::BlockComment))]
        );
        assert_eq!(
            line.spans
                .iter()
                .map(|s| (s.start, s.end, line.patterns[s.patterns[0]].builtin_kind))
                .collect::<Vec<_>>(),
            vec![
                (1, 4, Some(BuiltinLayoutKind::LineComment)),
                (4, 5, Some(BuiltinLayoutKind::Whitespace)),
            ]
        );

        // 3. Tied custom `#Layout` identities.
        let tied_parser = parse_def(
            r#"
module TIED-LAYOUT
  syntax #Layout ::= r"[ ]+"
                   | r"[ \t]+"
  syntax Id ::= r"[a-z]+" [token]
  syntax Pair ::= Id Id [symbol(pair)]
endmodule
"#,
            "TIED-LAYOUT",
        );
        let tied = tied_parser.observe_layout("a   b");
        assert!(tied.complete);
        assert_eq!(tied.patterns.len(), 2);
        assert!(tied.patterns.iter().all(|p| p.builtin_kind.is_none() && p.production.is_some()));
        assert_eq!(tied.spans.len(), 1);
        assert_eq!((tied.spans[0].start, tied.spans[0].end), (1, 4));
        assert!(tied.spans[0].tied);
        assert_eq!(tied.spans[0].patterns, vec![0, 1]);

        // 4. Layout edge cases: empty input, multi-byte UTF-8, disabled `#Layout`, and incomplete scan.
        let empty = pair_parser.observe_layout("");
        assert!(empty.complete && empty.observed_extent == 0 && empty.input_length == 0);
        assert!(empty.spans.is_empty());

        // Multi-byte UTF-8 inside a comment (`é` = 2 bytes, `变` = 3 bytes -> `/*é变*/` = 9 bytes).
        let utf8 = pair_parser.observe_layout("a/*é变*/b");
        assert!(utf8.complete && utf8.observed_extent == "a/*é变*/b".len());
        assert_eq!(utf8.spans.len(), 1);
        assert_eq!((utf8.spans[0].start, utf8.spans[0].end), (1, 10));

        // Unrecognized byte stops the scan honestly with complete = false and exact observed_extent.
        let incomplete = pair_parser.observe_layout("a ! b");
        assert!(!incomplete.complete);
        assert_eq!(incomplete.observed_extent, 2);
        assert_eq!(incomplete.input_length, 5);
        assert_eq!(incomplete.spans.len(), 1);
        assert_eq!((incomplete.spans[0].start, incomplete.spans[0].end), (1, 2));

        // Disabled `#Layout` (`syntax #Layout` with no productions).
        let no_layout_parser = parse_def(
            r#"
module NO-LAYOUT
  syntax #Layout
  syntax Id ::= r"[a-z]+" [token]
endmodule
"#,
            "NO-LAYOUT",
        );
        let disabled = no_layout_parser.observe_layout("abc");
        assert!(disabled.complete && disabled.patterns.is_empty() && disabled.spans.is_empty());
        let disabled_fail = no_layout_parser.observe_layout("a b");
        assert!(!disabled_fail.complete && disabled_fail.observed_extent == 1);

        // 5. `[locations]` sorts preserve text/KAST invariance between parse and parse_with_provenance.
        let loc_parser = parse_def(
            r#"
module LOC-TEST
  syntax Id ::= r"[a-z]+" [token]
  syntax Stmt [locations]
  syntax Stmt ::= Id
                | "{" Stmt "}" [symbol(wrap)]
endmodule
"#,
            "LOC-TEST",
        );
        let loc_src = " { x } ";
        let loc_plain = loc_parser
            .parse_for_presentation(&Sort::new("Stmt"), loc_src)
            .unwrap();
        let loc_prov = loc_parser.present(
            loc_parser
                .parse_with_provenance(&Sort::new("Stmt"), loc_src, SourceId(0))
                .unwrap(),
        );
        assert_eq!(loc_plain.to_kast_text(), loc_prov.to_kast_text());
        assert_eq!(
            loc_plain.to_kast_json().unwrap(),
            loc_prov.to_kast_json().unwrap()
        );
        let extracted = loc_parser.extract_provenance(loc_prov.term());
        // Synthetic `#location` wrapper has `span: None`, while the wrapped `wrap` node carries `[1, 6)`.
        assert_eq!(extracted.occurrences[0].start, None);
        assert!(
            extracted
                .occurrences
                .iter()
                .any(|occ| occ.start == Some(1) && occ.end == Some(6)),
            "{:#?}",
            extracted.occurrences
        );
    }
}
