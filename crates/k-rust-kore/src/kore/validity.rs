//! Whether a KORE text is valid: the conditions of `kore-syntax.md`, "Validity", on the
//! definition and on its patterns, read from the written text alone.
//!
//! A text that breaks one is not a valid KORE definition, and is refused naming the catalogue
//! entry that rules the condition: kk:t414-duplicate-declaration, kk:t415-import-order,
//! kk:t416-undeclared-in-scope, kk:t417-undeclared-use, kk:t418-variable-binding,
//! kk:t419-alias-sentence, kk:t412-ill-sorted-application, kk:t492-raw-non-ascii-literal and
//! kk:t807-string-literal-control-character (below), and kk:t691-assoc-chain (an associative
//! application with no operand, which the reader
//! parses as the grammar admits it, is no pattern: [`Condition::AssociativeNoOperand`]). Each
//! condition is one the entry
//! argues has no meaning, or one under which the text has a definite theory but is no valid
//! definition all the same ([`Condition::definite`]). Every module is checked, each in its own
//! scope: its declarations and those of the modules it imports, transitively, which an import
//! names among the earlier modules. Nothing here is a convention of a backend: the attributes of
//! a sentence and the `hasDomainValues` of a domain value's sort are not conditions of validity,
//! and two free variables of one name and different sorts are two variables (only a binder's
//! variable must agree with its free occurrences in the binder's body, pattern 5).
//!
//! One condition is the string literal grammar's, not the Validity section's: a literal anywhere
//! in the text, an attribute's as much as a pattern's, writes a character outside printable ASCII
//! only as an escape (`kore-syntax.md`:17-29). The reader reads such a character written as
//! itself as its code point and records it, and the text is reported here: a character at or
//! above U+0080 as [`Condition::RawCharacterInLiteral`] (entry kk:t492-raw-non-ascii-literal), and
//! a C0 control character or DEL as [`Condition::ControlCharacterInLiteral`] (entry
//! kk:t807-string-literal-control-character). The condition is
//! one of KORE text wherever it is read, not of definitions alone: a pattern read from KORE text
//! on its own (a start, a target or a predicate a consumer reads from a file, stdin or a string)
//! breaks it too, since a valid pattern conforms to the grammar of `<pattern>`
//! (`kore-syntax.md`:323), and [`pattern_from_text`] refuses it there
//! ([`pattern_text_violation`]). A pattern read from KORE JSON or binary KORE has no spelling of
//! its literals, so it never breaks it.
//!
//! Two forms are read as the k-rust backend reads them, which the syntax document leaves open:
//! a string literal pattern has the sort `SortString{}`, and `\left-assoc{}(f(a1, ..., an))`
//! and `\right-assoc{}` are the folds of the binary `f` they denote, each application of which
//! must satisfy the conditions.
//!
//! A pattern that is no sentence of the text, such as a start configuration built elsewhere, is
//! read against the declarations one module sees by [`read_pattern`], under the same pattern
//! conditions.
//!
//! Every walk over a pattern keeps its own stack, so a pattern of any depth is checked on the
//! caller's stack.

use std::collections::{BTreeMap, BTreeSet};

use crate::json_tree::Node;

use super::ast::{
    Associativity, Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol, Variable,
    VariableKind,
};

/// The condition a violation breaks, as kk:t414 to kk:t419, kk:t412, kk:t492, kk:t807 and kk:t691
/// rule them.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Condition {
    /// A module name declared more than once (definition 5).
    DuplicateModule,
    /// A sort, symbol or alias name declared twice in one category by declarations that differ
    /// in what they declare (definition 3): no meaning.
    DifferingDuplicate,
    /// A sort, symbol or alias name declared twice in one category by the same declaration
    /// (definition 3): the same number of sort parameters, the same argument and result sorts,
    /// and for an alias the same two sides, up to the names of the sort parameters and the
    /// alias's variables, whatever their attributes. The text would have a definite theory.
    IdenticalDuplicate,
    /// A name declared as a sort and as a symbol or alias (definition 3). Sorts and symbols are
    /// separate sets of a signature, and a sort is written only where a sort stands, so the name
    /// names one sort and one symbol: the text would have a definite theory.
    NameSharedAcrossCategories,
    /// A name declared as a symbol and as an alias (definition 3). Both are written in the one
    /// `<symbol-or-alias>` form and applied by the one application production, so an
    /// application of the name applies neither declaration in particular: no meaning.
    NameSharedBySymbolAndAlias,
    /// A sentence's sort variable list naming one variable twice (definition 1b).
    RepeatedSortVariable,
    /// A symbol or alias whose sort parameters are not distinct sort variables (definition 2a).
    DeclarationParameters,
    /// A sort variable a sentence uses that its sort variable list does not declare (definition
    /// 1a).
    UnlistedSortVariable,
    /// A binder's variable whose sort differs from a free occurrence of it in the binder's body
    /// (pattern 5).
    BinderSort,
    /// An import of a module the definition does not declare (definition 6a).
    ImportUndefined,
    /// An import of the importing module itself or of a later one (definition 6a).
    ImportNotEarlier,
    /// An import after a non-import sentence of its module (definition 6b).
    ImportAfterDeclaration,
    /// A symbol or alias declaration's argument or result sort that is no sort declared in scope
    /// at its number of parameters (definition 2b, and :320's scope).
    DeclarationSortNotInScope,
    /// A sort a pattern uses that no declaration in scope names (pattern 3).
    UndeclaredSort,
    /// A symbol or alias a pattern applies that no declaration in scope names (pattern 3).
    UndeclaredHead,
    /// A sort occurring in a pattern with another number of arguments than its declaration's
    /// parameters (pattern 2).
    SortArity,
    /// A symbol or alias applied to another number of sort arguments than its declaration's
    /// parameters (pattern 1a).
    SortArgumentCount,
    /// A symbol or alias applied to another number of arguments than its declaration's argument
    /// sorts (pattern 1b).
    ArgumentCount,
    /// An argument of a symbol or alias whose sort is not the declaration's argument sort, its
    /// sort parameters instantiated (pattern 1b).
    ArgumentSort,
    /// An operand of a matching-logic connective whose sort is not the one the connective
    /// specifies (pattern 4).
    OperandSort,
    /// An alias whose left side's arguments are not distinct variables (definition 4a).
    AliasLeftVariables,
    /// An alias whose left side's head, arguments or their sorts disagree with its declaration
    /// (definition 4b).
    AliasLeftSignature,
    /// An alias whose right side's sort is not its declared result sort (definition 4c).
    AliasResultSort,
    /// An alias whose right side has a free variable its left side does not declare (definition
    /// 4d).
    AliasFreeVariable,
    /// A string literal, in a pattern or an attribute, that writes a character at or above U+0080
    /// as itself rather than as an escape. The string literal grammar admits as itself only
    /// U+0020 to U+007E other than `"` and `\` (`kore-syntax.md`:17-29), so the text is no KORE
    /// text, though the reader reads the character as its code point
    /// ([`super::ast::KoreString::raw_written`]). That reading is the only one the character
    /// has, and the same code point written as an escape is valid, so the text would have a
    /// definite theory.
    RawCharacterInLiteral,
    /// A string literal, in a pattern or an attribute, that writes a C0 control character
    /// (U+0000 to U+001F, tab, line feed and carriage return among them) or DEL (U+007F) as
    /// itself rather than as an escape. Each is outside U+0020 to U+007E, so the literal is no
    /// `<string-literal>` and the text no KORE text, as for [`Self::RawCharacterInLiteral`]; a raw
    /// line break does not end the literal, which ends at its closing quote. The character's one
    /// reading is its code point, which `\xhh` writes validly, so the text would have a definite
    /// theory.
    ControlCharacterInLiteral,
    /// A `\left-assoc` or `\right-assoc` application with no operand. The grammar admits it
    /// (`kore-syntax.md`:168-169, 212-213), but the construct is notation for the fold of a
    /// binary head over its operands (:211-219), and the fold of none has nothing to stand for:
    /// the syntax gives it no unit, and with no operand there is no sort for it to take. So it is
    /// no pattern, and a text holding one is no valid KORE text (kk:t691-assoc-chain (1)(f)).
    AssociativeNoOperand,
}

/// The catalogue entry that rules [`Condition::RawCharacterInLiteral`], whose text is
/// `kore-syntax.md`:17-29 (and :323 for a pattern's text) and whose decision is that such a text
/// is invalid. It ranks first in [`ENTRY_RANK`]: the condition is one of the string literal
/// grammar, which a text fails before any condition of the Validity section is read.
const RAW_CHARACTER_ENTRY: &str = "kk:t492-raw-non-ascii-literal";

/// The catalogue entry that rules [`Condition::ControlCharacterInLiteral`]: the same production
/// as [`RAW_CHARACTER_ENTRY`]'s, at a character below the printable range, so the same text and
/// the same decision. It ranks second in [`ENTRY_RANK`], after kk:t492 and before every condition
/// of the Validity section: a text holding a raw character of each class fails the production at
/// both, and the refusal names kk:t492, the entry this one rests on (kk:t807 ruling (5)).
const CONTROL_CHARACTER_ENTRY: &str = "kk:t807-string-literal-control-character";

/// The statement a pattern read on its own from KORE text is checked against beside the string
/// literal grammar ([`pattern_from_text`]): a valid pattern conforms to the grammar of
/// `<pattern>`, whose string literals are those of `kore-syntax.md`:17-29. It is part of the
/// citation of a string literal violation found in such a pattern ([`Condition::citation_at`]).
const PATTERN_GRAMMAR_CITATION: &str =
    "kore-syntax.md:323, a valid pattern conforms to the grammar of <pattern>";

/// Where a violation was found, which decides the statements it is cited to
/// ([`Condition::citation_at`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Site {
    /// In a definition's text: a sentence, a module, or the definition's own attributes.
    Definition,
    /// In a pattern read on its own, outside any sentence ([`read_pattern`],
    /// [`pattern_text_violation`]). Such a pattern is valid only if it conforms to the grammar of
    /// `<pattern>` (`kore-syntax.md`:323), so a condition of that grammar it breaks is cited to
    /// that statement as well.
    Pattern,
}

/// The catalogue entry that rules [`Condition::AssociativeNoOperand`]: an associative application
/// with no operand is no pattern (kk:t691-assoc-chain (1)(f)).
const ASSOCIATIVE_NO_OPERAND_ENTRY: &str = "kk:t691-assoc-chain";

/// The entries in the order a text's first violation is chosen by (the family's ruling).
/// kk:t691-assoc-chain is outside the family, whose ruling does not rank it; it comes last, so
/// that it decides the first violation only of a text that breaks no condition the family rules.
const ENTRY_RANK: [&str; 10] = [
    RAW_CHARACTER_ENTRY,
    CONTROL_CHARACTER_ENTRY,
    "kk:t414-duplicate-declaration",
    "kk:t418-variable-binding",
    "kk:t415-import-order",
    "kk:t416-undeclared-in-scope",
    "kk:t417-undeclared-use",
    "kk:t412-ill-sorted-application",
    "kk:t419-alias-sentence",
    ASSOCIATIVE_NO_OPERAND_ENTRY,
];

impl Condition {
    /// The condition of `kore-syntax.md`, "Validity", that this one is.
    #[must_use]
    pub fn citation(self) -> &'static str {
        match self {
            Self::DuplicateModule => "kore-syntax.md Validity, definition 5",
            Self::DifferingDuplicate
            | Self::IdenticalDuplicate
            | Self::NameSharedAcrossCategories
            | Self::NameSharedBySymbolAndAlias => "kore-syntax.md Validity, definition 3",
            Self::RepeatedSortVariable => "kore-syntax.md Validity, definition 1b",
            Self::DeclarationParameters => "kore-syntax.md Validity, definition 2a",
            Self::UnlistedSortVariable => "kore-syntax.md Validity, definition 1a",
            Self::BinderSort => "kore-syntax.md Validity, pattern 5",
            Self::ImportUndefined | Self::ImportNotEarlier => {
                "kore-syntax.md Validity, definition 6a"
            }
            Self::ImportAfterDeclaration => "kore-syntax.md Validity, definition 6b",
            Self::DeclarationSortNotInScope => "kore-syntax.md Validity, definition 2b",
            Self::UndeclaredSort | Self::UndeclaredHead => "kore-syntax.md Validity, pattern 3",
            Self::SortArity => "kore-syntax.md Validity, pattern 2",
            Self::SortArgumentCount => "kore-syntax.md Validity, pattern 1a",
            Self::ArgumentCount | Self::ArgumentSort => "kore-syntax.md Validity, pattern 1b",
            Self::OperandSort => "kore-syntax.md Validity, pattern 4",
            Self::AliasLeftVariables => "kore-syntax.md Validity, definition 4a",
            Self::AliasLeftSignature => "kore-syntax.md Validity, definition 4b",
            Self::AliasResultSort => "kore-syntax.md Validity, definition 4c",
            Self::AliasFreeVariable => "kore-syntax.md Validity, definition 4d",
            Self::AssociativeNoOperand => {
                "kore-syntax.md:211-219, \\left-assoc and \\right-assoc as syntactic sugar"
            }
            Self::RawCharacterInLiteral | Self::ControlCharacterInLiteral => {
                "kore-syntax.md:17-29, String literals"
            }
        }
    }

    /// The statements a text breaking this condition at `site` is cited to: [`Self::citation`],
    /// and, for a condition of the grammar of `<pattern>` found in a pattern read on its own
    /// ([`Site::Pattern`]), the statement that such a pattern conforms to that grammar
    /// (`kore-syntax.md`:323). The Validity section's conditions are cited alike wherever they
    /// are found.
    #[must_use]
    pub fn citation_at(self, site: Site) -> String {
        match (self, site) {
            (Self::RawCharacterInLiteral | Self::ControlCharacterInLiteral, Site::Pattern) => {
                format!("{}; {PATTERN_GRAMMAR_CITATION}", self.citation())
            }
            _ => self.citation().to_owned(),
        }
    }

    /// The full id of the catalogue entry that rules a text breaking this condition.
    #[must_use]
    pub fn entry(self) -> &'static str {
        match self {
            Self::DuplicateModule
            | Self::DifferingDuplicate
            | Self::IdenticalDuplicate
            | Self::NameSharedAcrossCategories
            | Self::NameSharedBySymbolAndAlias
            | Self::RepeatedSortVariable
            | Self::DeclarationParameters => "kk:t414-duplicate-declaration",
            Self::UnlistedSortVariable | Self::BinderSort => "kk:t418-variable-binding",
            Self::ImportUndefined | Self::ImportNotEarlier | Self::ImportAfterDeclaration => {
                "kk:t415-import-order"
            }
            Self::DeclarationSortNotInScope => "kk:t416-undeclared-in-scope",
            Self::UndeclaredSort | Self::UndeclaredHead => "kk:t417-undeclared-use",
            Self::SortArity
            | Self::SortArgumentCount
            | Self::ArgumentCount
            | Self::ArgumentSort
            | Self::OperandSort => "kk:t412-ill-sorted-application",
            Self::AliasLeftVariables
            | Self::AliasLeftSignature
            | Self::AliasResultSort
            | Self::AliasFreeVariable => "kk:t419-alias-sentence",
            Self::AssociativeNoOperand => ASSOCIATIVE_NO_OPERAND_ENTRY,
            Self::RawCharacterInLiteral => RAW_CHARACTER_ENTRY,
            Self::ControlCharacterInLiteral => CONTROL_CHARACTER_ENTRY,
        }
    }

    /// Whether a text breaking only this condition has a definite theory, though it is no valid
    /// definition (the entry's ruling); otherwise the entry argues that it has no meaning.
    #[must_use]
    pub fn definite(self) -> bool {
        matches!(
            self,
            Self::IdenticalDuplicate
                | Self::NameSharedAcrossCategories
                | Self::RepeatedSortVariable
                | Self::BinderSort
                | Self::ImportNotEarlier
                | Self::ImportAfterDeclaration
                | Self::RawCharacterInLiteral
                | Self::ControlCharacterInLiteral
        )
    }

    /// The condition a string literal breaks by writing `character`, outside printable ASCII, as
    /// itself: a C0 control character or DEL breaks [`Self::ControlCharacterInLiteral`], and a
    /// character at or above U+0080 [`Self::RawCharacterInLiteral`].
    fn of_raw(character: char) -> Self {
        if character <= '\u{1f}' || character == '\u{7f}' {
            Self::ControlCharacterInLiteral
        } else {
            Self::RawCharacterInLiteral
        }
    }

    /// The position of this condition's entry in the order a first violation is chosen by.
    fn rank(self) -> usize {
        ENTRY_RANK
            .iter()
            .position(|entry| *entry == self.entry())
            .expect("every entry is ranked")
    }
}

/// A place where the text breaks a condition of validity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Violation {
    pub condition: Condition,
    /// The module's name and its position among the definition's modules; an empty name, which
    /// no module has, and position 0 for a violation in the definition's own attributes.
    pub module: String,
    pub module_position: usize,
    /// The sentence's position among its module's sentences, or `None` for a violation of the
    /// module itself (a module name declared twice) or of a pattern read alone against the
    /// module ([`read_pattern`]).
    pub sentence: Option<usize>,
    /// What is wrong, naming the symbol, sort or connective.
    pub message: String,
    /// The position of the offending pattern node in a pre-order walk of the sentence's
    /// pattern(s), for ordering violations of one sentence; 0 for the sentence itself. For a
    /// pattern read alone ([`read_pattern`], [`pattern_text_violation`]), the node's pre-order
    /// position in it, from 1 at the root.
    pub node: usize,
    /// Where the violation was found: in the definition's text, or in a pattern read alone.
    pub site: Site,
}

impl Violation {
    /// The statements the violation is cited to, chosen by where it was found
    /// ([`Condition::citation_at`]).
    #[must_use]
    pub fn citation(&self) -> String {
        self.condition.citation_at(self.site)
    }
}

/// Every violation of `definition`, in the order its first is chosen by: by the rank of the
/// condition's entry (the string literal entries kk:t492-raw-non-ascii-literal >
/// kk:t807-string-literal-control-character, then kk:t414 > t418 > t415 > t416 > t417 > t412 >
/// t419), then the conditions without a meaning before those
/// with a definite theory, then the order of the text (module, sentence, the pre-order position
/// of the pattern node).
#[must_use]
pub fn violations(definition: &Definition) -> Vec<Violation> {
    let mut found = Vec::new();
    raw_characters(definition, &mut found);
    duplicate_names(definition, &mut found);
    let declared = Declarations::of(definition);
    let scopes = import_scopes(definition, &mut found);
    for (position, (module, scope)) in definition.modules.iter().zip(&scopes).enumerate() {
        let scope_view = Scope {
            declared: &declared,
            modules: scope,
        };
        for (index, sentence) in module.sentences.iter().enumerate() {
            let mut checker = SentenceChecker {
                scope: &scope_view,
                module,
                position,
                index: Some(index),
                found: &mut found,
            };
            checker.sentence(sentence);
        }
    }
    found.sort_by_key(choice_key);
    found
}

/// The key a first violation is chosen by: the rank of the condition's entry, the conditions
/// without a meaning before those with a definite theory, then the order of the text.
fn choice_key(violation: &Violation) -> (usize, bool, usize, usize, usize) {
    (
        violation.condition.rank(),
        violation.condition.definite(),
        violation.module_position,
        violation.sentence.map_or(0, |index| index + 1),
        violation.node,
    )
}

/// Each module's scope, by position: the module itself and, transitively, the earlier modules
/// its imports name (definition 6a). Reports each import that names no module, the module itself
/// or a later one, and each import after a declaration of its module (6b).
fn import_scopes(definition: &Definition, found: &mut Vec<Violation>) -> Vec<BTreeSet<usize>> {
    let mut scopes: Vec<BTreeSet<usize>> = Vec::with_capacity(definition.modules.len());
    let positions = definition
        .modules
        .iter()
        .enumerate()
        .map(|(position, module)| (module.name.as_str(), position))
        .collect::<BTreeMap<_, _>>();
    for (position, module) in definition.modules.iter().enumerate() {
        let mut scope = BTreeSet::from([position]);
        let mut declared_yet = false;
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Import {
                module: imported, ..
            } = sentence
            else {
                declared_yet = true;
                continue;
            };
            if declared_yet {
                found.push(violation(
                    Condition::ImportAfterDeclaration,
                    module,
                    position,
                    Some(index),
                    0,
                    format!("import {imported} follows a declaration of the module"),
                ));
            }
            match positions.get(imported.as_str()) {
                Some(&earlier) if earlier < position => scope.extend(scopes[earlier].iter()),
                Some(_) => found.push(violation(
                    Condition::ImportNotEarlier,
                    module,
                    position,
                    Some(index),
                    0,
                    format!("import {imported} names the module itself or a later one"),
                )),
                None => found.push(violation(
                    Condition::ImportUndefined,
                    module,
                    position,
                    Some(index),
                    0,
                    format!("import {imported} names no module of the definition"),
                )),
            }
        }
        scopes.push(scope);
    }
    scopes
}

/// One pattern read against the signature a module of a definition sees ([`read_pattern`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternReading {
    /// The pattern's sort, where it can be known: `None` where its root's sort cannot be (an
    /// undeclared head at the root, an ill-formed sort). A sort is reported beside a violation
    /// below the root as well (an argument of another sort leaves the root's result sort known),
    /// so a pattern reads only where `violation` is `None`, whatever `sort` is.
    pub sort: Option<Sort>,
    /// The pattern's first violation in the order of [`violations`], or `None` where it reads.
    /// Its `sentence` is `None`: the pattern is no sentence of the text.
    pub violation: Option<Violation>,
}

/// Why a pattern cannot be read against a module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReadPatternError {
    /// The definition declares no module of the name.
    UnknownModule(String),
    /// The definition declares several modules of the name (definition 5): which one's scope the
    /// pattern would be read in is not determined.
    AmbiguousModule(String),
}

impl std::fmt::Display for ReadPatternError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnknownModule(name) => {
                write!(formatter, "the definition declares no module {name}")
            }
            Self::AmbiguousModule(name) => write!(
                formatter,
                "the definition declares the module {name} more than once, so its scope is not determined"
            ),
        }
    }
}

impl std::error::Error for ReadPatternError {}

/// `pattern` read against the declarations the module `module` of `definition` sees (its own and
/// those of the earlier modules it imports, transitively): the conditions of `kore-syntax.md`,
/// "Validity", on patterns (1 to 5), which a sentence's pattern must meet, the pattern read as one
/// with no sort variables in scope, as an `axiom{}` declares none, and, for a pattern read from
/// KORE text, the string literal grammar's ([`Condition::RawCharacterInLiteral`] and
/// [`Condition::ControlCharacterInLiteral`], which rank first, as in [`violations`]). Only the
/// pattern is checked:
/// whether the definition itself is valid is [`first_violation`]'s question, which a caller that
/// relies on its declarations asks first (a name declared twice is read at its first declaration
/// here, as [`violations`] reads it).
///
/// # Errors
///
/// Where `definition` declares no module named `module`, or several.
pub fn read_pattern(
    definition: &Definition,
    module: &str,
    pattern: &Pattern,
) -> Result<PatternReading, ReadPatternError> {
    let mut named = definition
        .modules
        .iter()
        .enumerate()
        .filter(|(_, candidate)| candidate.name == module);
    let Some((position, target)) = named.next() else {
        return Err(ReadPatternError::UnknownModule(module.to_owned()));
    };
    if named.next().is_some() {
        return Err(ReadPatternError::AmbiguousModule(module.to_owned()));
    }
    let declared = Declarations::of(definition);
    // The import violations are the text's, not the pattern's: `first_violation` reports them.
    let scopes = import_scopes(definition, &mut Vec::new());
    let scope = Scope {
        declared: &declared,
        modules: &scopes[position],
    };
    let mut found = Vec::new();
    for (condition, character, node) in first_raw_characters(std::iter::once(pattern)) {
        found.push(violation(
            condition,
            target,
            position,
            None,
            node,
            raw_character_message(character),
        ));
    }
    let sort = SentenceChecker {
        scope: &scope,
        module: target,
        position,
        index: None,
        found: &mut found,
    }
    .pattern(pattern, &[]);
    found.sort_by_key(choice_key);
    Ok(PatternReading {
        sort,
        // Every violation here is the pattern's, which is read alone, outside any sentence.
        violation: found.into_iter().next().map(|violation| Violation {
            site: Site::Pattern,
            ..violation
        }),
    })
}

impl PatternReading {
    /// Whether the pattern's sort is known and is `expected`, compared structurally (name and
    /// arguments). A sort that cannot be known matches nothing. This says nothing of whether the
    /// pattern reads, which is `violation`'s question.
    #[must_use]
    pub fn sort_matches(&self, expected: &Sort) -> bool {
        self.sort.as_ref() == Some(expected)
    }
}

/// A sort as KORE JSON v1 writes one (a pattern's `sort` member, and [`pattern_reading_node`]'s
/// `sort`): `{"tag": "SortApp", "name", "args"}` or `{"tag": "SortVar", "name"}`.
///
/// # Errors
///
/// Where `input` is no JSON, or no sort of that form.
pub fn read_sort_json(input: &str) -> Result<Sort, super::json::Error> {
    super::json::build_sort(crate::json_tree::parse(input)?)
}

/// The JSON of a reading: `sort`, the KORE JSON v1 sort (as a pattern's `sort` member writes one)
/// or `null`; `violation`, its [`violation_node`] (without `sentence`) or `null`; and
/// `sortMatches`, [`PatternReading::sort_matches`] of `expected`, or `null` where no sort is
/// expected. A mismatch is no violation: `violation` is a condition of validity alone.
#[must_use]
pub fn pattern_reading_node(reading: &PatternReading, expected: Option<&Sort>) -> Node {
    Node::Object(vec![
        (
            "sortMatches".to_owned(),
            expected.map_or(Node::Null, |expected| {
                Node::Bool(reading.sort_matches(expected))
            }),
        ),
        (
            "sort".to_owned(),
            reading
                .sort
                .as_ref()
                .map_or(Node::Null, super::json::sort_node),
        ),
        (
            "violation".to_owned(),
            reading
                .violation
                .as_ref()
                .map_or(Node::Null, violation_node),
        ),
    ])
}

/// The first violation of `definition` in the order of [`violations`], or `None` when the text
/// is valid.
#[must_use]
pub fn first_violation(definition: &Definition) -> Option<Violation> {
    violations(definition).into_iter().next()
}

/// The JSON of a violation: `condition`, `citation`, `entry`, `definite` (whether the text has a
/// definite theory), `module`, `modulePosition`, `sentence` (where it is one sentence's), and
/// `message`.
#[must_use]
pub fn violation_node(violation: &Violation) -> Node {
    let mut members = vec![
        (
            "condition".to_owned(),
            Node::String(format!("{:?}", violation.condition)),
        ),
        ("citation".to_owned(), Node::String(violation.citation())),
    ];
    members.push((
        "entry".to_owned(),
        Node::String(violation.condition.entry().to_owned()),
    ));
    members.push((
        "definite".to_owned(),
        Node::Bool(violation.condition.definite()),
    ));
    members.push(("module".to_owned(), Node::String(violation.module.clone())));
    members.push((
        "modulePosition".to_owned(),
        Node::Number(violation.module_position.to_string()),
    ));
    if let Some(index) = violation.sentence {
        members.push(("sentence".to_owned(), Node::Number(index.to_string())));
    }
    members.push((
        "message".to_owned(),
        Node::String(violation.message.clone()),
    ));
    Node::Object(members)
}

fn violation(
    condition: Condition,
    module: &Module,
    position: usize,
    sentence: Option<usize>,
    node: usize,
    message: String,
) -> Violation {
    Violation {
        condition,
        module: module.name.clone(),
        module_position: position,
        sentence,
        message,
        node,
        site: Site::Definition,
    }
}

/// Each string literal of the text that writes a character outside printable ASCII as itself
/// ([`Condition::RawCharacterInLiteral`] at or above U+0080,
/// [`Condition::ControlCharacterInLiteral`] for a C0 control or DEL): for each condition, the
/// first of the definition's attributes, of each module's attributes, and of each sentence (its
/// patterns, then its attributes), each reported at the place that holds it. Both are reported
/// where a place breaks both, so the rank of their entries chooses the text's first.
fn raw_characters(definition: &Definition, found: &mut Vec<Violation>) {
    let report = |found: &mut Vec<Violation>,
                  module: &str,
                  position: usize,
                  sentence: Option<usize>,
                  raw: Vec<(Condition, char, usize)>| {
        for (condition, character, _) in raw {
            found.push(Violation {
                condition,
                module: module.to_owned(),
                module_position: position,
                sentence,
                message: raw_character_message(character),
                node: 0,
                site: Site::Definition,
            });
        }
    };
    report(
        found,
        "",
        0,
        None,
        first_raw_characters(&definition.attributes.0),
    );
    for (position, module) in definition.modules.iter().enumerate() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let (patterns, attributes): (Vec<&Pattern>, &Attributes) = match sentence {
                Sentence::Import { attributes, .. }
                | Sentence::SortDeclaration { attributes, .. }
                | Sentence::SymbolDeclaration { attributes, .. } => (Vec::new(), attributes),
                Sentence::AliasDeclaration {
                    left,
                    right,
                    attributes,
                    ..
                } => (vec![&**left, &**right], attributes),
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                }
                | Sentence::Claim {
                    pattern,
                    attributes,
                    ..
                } => (vec![&**pattern], attributes),
            };
            report(
                found,
                &module.name,
                position,
                Some(index),
                first_raw_characters(patterns.into_iter().chain(&attributes.0)),
            );
        }
        report(
            found,
            &module.name,
            position,
            None,
            first_raw_characters(&module.attributes.0),
        );
    }
}

fn raw_character_message(character: char) -> String {
    format!(
        "a string literal writes U+{:04X} as itself; write it as an escape",
        u32::from(character)
    )
}

/// For each string literal condition ([`Condition::of_raw`]), the first character outside
/// printable ASCII of its class that a string literal of `patterns` writes as itself, in the order
/// of the text, with the pre-order position of the literal's node among the nodes of `patterns`
/// (counted as [`children`] orders them, from 1); in the order they were met, at most one per
/// condition.
fn first_raw_characters<'a>(
    patterns: impl IntoIterator<Item = &'a Pattern>,
) -> Vec<(Condition, char, usize)> {
    let mut work: Vec<&Pattern> = patterns.into_iter().collect();
    work.reverse();
    let mut counter = 0;
    let mut found: Vec<(Condition, char, usize)> = Vec::new();
    while let Some(pattern) = work.pop() {
        counter += 1;
        if let Pattern::String(value) | Pattern::DomainValue { value, .. } = pattern {
            for (_, character) in value.raw_written() {
                let condition = Condition::of_raw(*character);
                if found.iter().all(|(met, _, _)| *met != condition) {
                    found.push((condition, *character, counter));
                }
            }
            if found.len() == 2 {
                break;
            }
        }
        work.extend(children(pattern).into_iter().rev());
    }
    found
}

/// The violation of KORE text that `pattern`, read on its own from KORE text, commits, where it
/// commits one: a string literal that writes a character outside printable ASCII as itself, at the
/// first such literal in the order of the text, a character at or above U+0080
/// ([`Condition::RawCharacterInLiteral`]) chosen over a control character
/// ([`Condition::ControlCharacterInLiteral`]) by the rank of their entries, as in [`violations`].
/// `node` is the literal's pre-order position in `pattern`, from 1 at the root; `module` is empty
/// and `sentence` `None`, as the pattern is read against no module and is no sentence. The string
/// literal grammar is the only condition of KORE text a pattern can break once it parses; the
/// conditions on its sorts and heads need a signature ([`read_pattern`]). A pattern read from KORE
/// JSON or binary KORE, or built, records no spelling and has none.
#[must_use]
pub fn pattern_text_violation(pattern: &Pattern) -> Option<Violation> {
    first_raw_characters(std::iter::once(pattern))
        .into_iter()
        .min_by_key(|(condition, _, _)| condition.rank())
        .map(|(condition, character, node)| Violation {
            condition,
            module: String::new(),
            module_position: 0,
            sentence: None,
            message: raw_character_message(character),
            node,
            site: Site::Pattern,
        })
}

/// Why KORE text read as one pattern is refused ([`pattern_from_text`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PatternTextError {
    /// The text is no pattern by the grammar the reader reads.
    Parse(super::parser::ParseError),
    /// The text parses, but breaks a condition of KORE text ([`pattern_text_violation`]).
    Invalid(Violation),
}

impl std::fmt::Display for PatternTextError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parse(error) => write!(formatter, "{error}"),
            Self::Invalid(violation) => write!(
                formatter,
                "invalid KORE ({}): pattern node {}: {} ({})",
                violation.condition.entry(),
                violation.node,
                violation.message,
                violation.citation()
            ),
        }
    }
}

impl std::error::Error for PatternTextError {}

/// The pattern the KORE text `input` writes, read as a consumer of a pattern written in KORE text
/// reads one: parsed by the reader, which is total on every literal it can read, and refused
/// where the text breaks a condition of KORE text ([`pattern_text_violation`]).
///
/// # Errors
///
/// Where `input` does not parse as a pattern, or breaks such a condition.
pub fn pattern_from_text(input: &str) -> Result<Pattern, PatternTextError> {
    let pattern = super::parser::parse_pattern(input).map_err(PatternTextError::Parse)?;
    match pattern_text_violation(&pattern) {
        Some(violation) => Err(PatternTextError::Invalid(violation)),
        None => Ok(pattern),
    }
}

/// Names declared more than once in the definition, and module names declared more than once.
/// The later declaration is the violation: in one category (sort, symbol, alias) identical to the
/// first or differing from it, or in another category.
fn duplicate_names(definition: &Definition, found: &mut Vec<Violation>) {
    let mut modules = BTreeSet::new();
    // Per name, the first declaration in each category, in the order they were met.
    let mut names: BTreeMap<&str, Vec<(&str, &str, &Sentence)>> = BTreeMap::new();
    for (position, module) in definition.modules.iter().enumerate() {
        if !modules.insert(module.name.as_str()) {
            found.push(violation(
                Condition::DuplicateModule,
                module,
                position,
                None,
                0,
                format!("module {} is declared more than once", module.name),
            ));
        }
        for (index, sentence) in module.sentences.iter().enumerate() {
            let (name, category) = match sentence {
                Sentence::SortDeclaration { name, .. } => (name.as_str(), "sort"),
                Sentence::SymbolDeclaration { symbol, .. } => (symbol.name.as_str(), "symbol"),
                Sentence::AliasDeclaration { alias, .. } => (alias.name.as_str(), "alias"),
                Sentence::Import { .. } | Sentence::Axiom { .. } | Sentence::Claim { .. } => {
                    continue;
                }
            };
            let earlier = names.entry(name).or_default();
            let head = |category: &str| category != "sort";
            let same = earlier
                .iter()
                .find(|(_, other, _)| *other == category)
                .copied();
            let applied_alike = earlier
                .iter()
                .find(|(_, other, _)| head(other) && head(category))
                .copied();
            let Some((first_module, first_category, first)) =
                same.or(applied_alike).or_else(|| earlier.first().copied())
            else {
                earlier.push((module.name.as_str(), category, sentence));
                continue;
            };
            if same.is_none() {
                earlier.push((module.name.as_str(), category, sentence));
            }
            let (condition, what) = if first_category == category {
                if declaration_form(first) == declaration_form(sentence) {
                    (
                        Condition::IdenticalDuplicate,
                        format!("{category} {name} is declared twice, identically"),
                    )
                } else {
                    (
                        Condition::DifferingDuplicate,
                        format!("{category} {name} is declared twice, differently"),
                    )
                }
            } else if head(first_category) && head(category) {
                (
                    Condition::NameSharedBySymbolAndAlias,
                    format!("{name} is declared as a {category}, and as a {first_category}"),
                )
            } else {
                (
                    Condition::NameSharedAcrossCategories,
                    format!("{name} is declared as a {category}, and as a {first_category}"),
                )
            };
            found.push(violation(
                condition,
                module,
                position,
                Some(index),
                0,
                format!("{what} (first in module {first_module})"),
            ));
        }
    }
}

/// What a declaration declares, for telling two declarations of one name the same or not
/// (kk:t414-duplicate-declaration (3)): its category, the number of its sort parameters, its
/// argument and result sorts, and for an alias its two sides. Its sort parameters are renamed by
/// their position, which is an injective renaming of the variables the declaration binds, so two
/// declarations that differ only in those names are the same; their order is kept, so
/// `f{S, T}(S) : T` and `f{T, S}(S) : T` differ. An alias's two sides are then alpha-renamed
/// together, its left side's variables binding in its right and each inner binder scoped to its
/// body ([`ScopedNames`]). Attributes and whether the
/// declaration is hooked are no part of the signature it gives, so they are left out.
fn declaration_form(sentence: &Sentence) -> Sentence {
    // A name no sort variable can be written as, so no renamed parameter meets a written one.
    let renamed = |position: usize| format!("sort parameter {position}");
    let parameter_map = |parameters: &[Sort]| -> BTreeMap<String, String> {
        parameters
            .iter()
            .enumerate()
            .filter_map(|(position, parameter)| match parameter {
                Sort::Variable(name) => Some((name.clone(), renamed(position))),
                Sort::Application { .. } => None,
            })
            .collect()
    };
    fn rename(sort: &mut Sort, map: &BTreeMap<String, String>) {
        match sort {
            Sort::Variable(name) => {
                if let Some(new) = map.get(name.as_str()) {
                    name.clone_from(new);
                }
            }
            Sort::Application { arguments, .. } => {
                for argument in arguments {
                    rename(argument, map);
                }
            }
        }
    }
    let mut form = sentence.clone();
    match &mut form {
        Sentence::SortDeclaration {
            hooked,
            parameters,
            attributes,
            ..
        } => {
            *hooked = false;
            attributes.0.clear();
            for (position, parameter) in parameters.iter_mut().enumerate() {
                *parameter = renamed(position);
            }
        }
        Sentence::SymbolDeclaration {
            hooked,
            symbol,
            argument_sorts,
            result_sort,
            attributes,
        } => {
            *hooked = false;
            attributes.0.clear();
            let map = parameter_map(&symbol.sort_parameters);
            for sort in symbol
                .sort_parameters
                .iter_mut()
                .chain(argument_sorts.iter_mut())
                .chain(std::iter::once(result_sort))
            {
                rename(sort, &map);
            }
        }
        Sentence::AliasDeclaration {
            alias,
            argument_sorts,
            result_sort,
            left,
            right,
            attributes,
        } => {
            attributes.0.clear();
            let map = parameter_map(&alias.sort_parameters);
            for sort in alias
                .sort_parameters
                .iter_mut()
                .chain(argument_sorts.iter_mut())
                .chain(std::iter::once(result_sort))
            {
                rename(sort, &map);
            }
            for side in [left.as_mut(), right.as_mut()] {
                super::canonical::visit_pattern_sorts(side, &mut |sort| rename(sort, &map));
            }
        }
        Sentence::Import { .. } | Sentence::Axiom { .. } | Sentence::Claim { .. } => {}
    }
    if let Sentence::AliasDeclaration { left, right, .. } = &mut form {
        let mut names = ScopedNames::default();
        for side in [left.as_mut(), right.as_mut()] {
            super::canonical::normalize_commuting_exists(side);
            names.rename(side);
        }
    }
    form
}

/// An alpha-renaming of an alias's two sides that respects scope. A variable free in a side is
/// renamed by its first occurrence, one name shared by both sides, so the left side's variables
/// bind in the right. A binder gives the variable it binds a fresh name for its body only, so an
/// inner binder that reuses a name shadows it there and nowhere else: `\and(X, \exists X . X)`
/// and `\and(Y, \exists X . X)` are renamings of each other. Variables are told apart by kind,
/// name and sort. The new names are ones no variable can be written as, so none meets an old one.
#[derive(Default)]
struct ScopedNames {
    given: BTreeMap<(VariableKind, String, Sort), String>,
    next: usize,
}

impl ScopedNames {
    fn fresh(&mut self) -> String {
        let name = format!("variable {}", self.next);
        self.next += 1;
        name
    }

    fn key(variable: &Variable) -> (VariableKind, String, Sort) {
        (variable.kind, variable.name.clone(), variable.sort.clone())
    }

    fn rename(&mut self, pattern: &mut Pattern) {
        match pattern {
            Pattern::Variable(variable) => {
                let key = Self::key(variable);
                let name = match self.given.get(&key) {
                    Some(name) => name.clone(),
                    None => {
                        let name = self.fresh();
                        self.given.insert(key, name.clone());
                        name
                    }
                };
                variable.name = name;
            }
            Pattern::Application { arguments, .. }
            | Pattern::And { arguments, .. }
            | Pattern::Or { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. } => {
                for argument in arguments {
                    self.rename(argument);
                }
            }
            Pattern::Not { argument, .. }
            | Pattern::Next { argument, .. }
            | Pattern::Ceil { argument, .. }
            | Pattern::Floor { argument, .. } => self.rename(argument),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Rewrites { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. } => {
                self.rename(left);
                self.rename(right);
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                let key = Self::key(variable);
                let name = self.fresh();
                let outer = self.given.insert(key.clone(), name.clone());
                self.rename(body);
                match outer {
                    Some(outer) => self.given.insert(key, outer),
                    None => self.given.remove(&key),
                };
                variable.name = name;
            }
            Pattern::String(_)
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::DomainValue { .. } => {}
        }
    }
}

/// A sort's or a head's declaration: the module that declares it, its parameters, and, for a
/// head, its argument and result sorts.
struct Head<'a> {
    module: usize,
    parameters: Vec<&'a str>,
    arguments: &'a [Sort],
    result: &'a Sort,
}

/// The declarations of the definition by name, each with the module that declares it. A name
/// declared twice keeps its first declaration ([`duplicate_names`] reports the second).
struct Declarations<'a> {
    sorts: BTreeMap<&'a str, (usize, usize)>,
    heads: BTreeMap<&'a str, Head<'a>>,
}

impl<'a> Declarations<'a> {
    fn of(definition: &'a Definition) -> Self {
        let mut sorts = BTreeMap::new();
        let mut heads = BTreeMap::new();
        for (position, module) in definition.modules.iter().enumerate() {
            for sentence in &module.sentences {
                match sentence {
                    Sentence::SortDeclaration {
                        name, parameters, ..
                    } => {
                        sorts
                            .entry(name.as_str())
                            .or_insert((position, parameters.len()));
                    }
                    Sentence::SymbolDeclaration {
                        symbol,
                        argument_sorts,
                        result_sort,
                        ..
                    }
                    | Sentence::AliasDeclaration {
                        alias: symbol,
                        argument_sorts,
                        result_sort,
                        ..
                    } => {
                        heads.entry(symbol.name.as_str()).or_insert(Head {
                            module: position,
                            parameters: sort_variable_names(&symbol.sort_parameters),
                            arguments: argument_sorts,
                            result: result_sort,
                        });
                    }
                    Sentence::Import { .. } | Sentence::Axiom { .. } | Sentence::Claim { .. } => {}
                }
            }
        }
        Self { sorts, heads }
    }
}

/// The names of the sort variables among `sorts`.
fn sort_variable_names(sorts: &[Sort]) -> Vec<&str> {
    sorts
        .iter()
        .filter_map(|sort| match sort {
            Sort::Variable(name) => Some(name.as_str()),
            Sort::Application { .. } => None,
        })
        .collect()
}

/// The declarations a module sees: its own and those of the modules it imports.
struct Scope<'a> {
    declared: &'a Declarations<'a>,
    modules: &'a BTreeSet<usize>,
}

impl<'a> Scope<'a> {
    fn sort_arity(&self, name: &str) -> Option<usize> {
        self.declared
            .sorts
            .get(name)
            .filter(|(module, _)| self.modules.contains(module))
            .map(|(_, arity)| *arity)
    }

    fn head(&self, name: &str) -> Option<&Head<'a>> {
        self.declared
            .heads
            .get(name)
            .filter(|head| self.modules.contains(&head.module))
    }
}

/// Where a sort is written: a declaration's signature, or a pattern.
#[derive(Clone, Copy)]
enum Place {
    Declaration,
    Pattern,
}

/// The checks of one sentence, or of one pattern read alone.
struct SentenceChecker<'s, 'a> {
    scope: &'s Scope<'a>,
    module: &'s Module,
    position: usize,
    /// The sentence's position, or `None` for a pattern read alone ([`read_pattern`]).
    index: Option<usize>,
    found: &'s mut Vec<Violation>,
}

/// One step of the pattern walk: enter a node, or compute its sort once its children's sorts
/// are on the result stack.
enum Step<'p> {
    Enter(&'p Pattern),
    Exit(&'p Pattern, usize),
}

impl SentenceChecker<'_, '_> {
    fn report(&mut self, condition: Condition, node: usize, message: String) {
        self.found.push(violation(
            condition,
            self.module,
            self.position,
            self.index,
            node,
            message,
        ));
    }

    fn sentence(&mut self, sentence: &Sentence) {
        match sentence {
            Sentence::Import { .. } => {}
            Sentence::SortDeclaration { parameters, .. } => {
                self.distinct_variables(parameters.iter().map(String::as_str));
            }
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                ..
            } => self.head_declaration(symbol, argument_sorts, result_sort),
            Sentence::AliasDeclaration {
                alias,
                argument_sorts,
                result_sort,
                left,
                right,
                ..
            } => {
                self.head_declaration(alias, argument_sorts, result_sort);
                let variables = sort_variable_names(&alias.sort_parameters);
                let declared = self.alias_left(alias, argument_sorts, left, &variables);
                for variable in free_variables(right) {
                    if !declared.contains(&(variable.kind, variable.name.as_str())) {
                        self.report(
                            Condition::AliasFreeVariable,
                            0,
                            format!(
                                "alias {}'s right side has the free variable {}, which its left side does not declare",
                                alias.name, variable.name
                            ),
                        );
                    }
                }
                if let Some(sort) = self.pattern(right, &variables)
                    && &sort != result_sort
                {
                    self.report(
                        Condition::AliasResultSort,
                        0,
                        format!(
                            "alias {}'s right side has sort {} where its result sort is {}",
                            alias.name,
                            render(&sort),
                            render(result_sort)
                        ),
                    );
                }
            }
            Sentence::Axiom {
                parameters,
                pattern,
                ..
            }
            | Sentence::Claim {
                parameters,
                pattern,
                ..
            } => {
                self.distinct_variables(parameters.iter().map(String::as_str));
                let variables = parameters.iter().map(String::as_str).collect::<Vec<_>>();
                self.pattern(pattern, &variables);
            }
        }
    }

    /// The checks of an alias's left side (definition 4a and 4b), and the variables it declares.
    fn alias_left<'p>(
        &mut self,
        alias: &Symbol,
        argument_sorts: &[Sort],
        left: &'p Pattern,
        variables: &[&str],
    ) -> BTreeSet<(VariableKind, &'p str)> {
        let mut declared = BTreeSet::new();
        let Pattern::Application { symbol, arguments } = left else {
            self.report(
                Condition::AliasLeftSignature,
                0,
                format!("alias {}'s left side is no application of it", alias.name),
            );
            return declared;
        };
        if symbol != alias {
            self.report(
                Condition::AliasLeftSignature,
                0,
                format!(
                    "alias {}'s left side applies {} where it declares {}",
                    alias.name,
                    render_symbol(symbol),
                    render_symbol(alias)
                ),
            );
        }
        if arguments.len() != argument_sorts.len() {
            self.report(
                Condition::AliasLeftSignature,
                0,
                format!(
                    "alias {}'s left side has {} arguments where it declares {}",
                    alias.name,
                    arguments.len(),
                    argument_sorts.len()
                ),
            );
        }
        for (position, argument) in arguments.iter().enumerate() {
            let Pattern::Variable(variable) = argument else {
                self.report(
                    Condition::AliasLeftVariables,
                    0,
                    format!(
                        "alias {}'s left side argument {} is no variable",
                        alias.name,
                        position + 1
                    ),
                );
                continue;
            };
            self.sort(&variable.sort, variables, 0);
            if !declared.insert((variable.kind, variable.name.as_str())) {
                self.report(
                    Condition::AliasLeftVariables,
                    0,
                    format!(
                        "alias {}'s left side names the variable {} twice",
                        alias.name, variable.name
                    ),
                );
            }
            if let Some(expected) = argument_sorts.get(position)
                && &variable.sort != expected
            {
                self.report(
                    Condition::AliasLeftSignature,
                    0,
                    format!(
                        "alias {}'s left side variable {} has sort {} where it declares {}",
                        alias.name,
                        variable.name,
                        render(&variable.sort),
                        render(expected)
                    ),
                );
            }
        }
        declared
    }

    fn distinct_variables<'n>(&mut self, names: impl IntoIterator<Item = &'n str>) {
        let mut seen = BTreeSet::new();
        for name in names {
            if !seen.insert(name) {
                self.report(
                    Condition::RepeatedSortVariable,
                    0,
                    format!("sort variable {name} is declared twice"),
                );
            }
        }
    }

    fn head_declaration(&mut self, symbol: &Symbol, arguments: &[Sort], result: &Sort) {
        let variables = sort_variable_names(&symbol.sort_parameters);
        if variables.len() != symbol.sort_parameters.len()
            || variables.iter().collect::<BTreeSet<_>>().len() != variables.len()
        {
            self.report(
                Condition::DeclarationParameters,
                0,
                format!(
                    "{}'s sort parameters are not distinct sort variables",
                    symbol.name
                ),
            );
        }
        for sort in arguments.iter().chain(std::iter::once(result)) {
            self.sort_in(sort, &variables, 0, Place::Declaration);
        }
    }

    /// [`Self::sort_in`] for a sort a pattern uses.
    fn sort(&mut self, sort: &Sort, variables: &[&str], node: usize) -> bool {
        self.sort_in(sort, variables, node, Place::Pattern)
    }

    /// Whether `sort` is a declared sort in scope with the declared number of arguments, its
    /// variables among `variables`; reports where it is not: in a declaration's signature
    /// (definition 2b), or in a pattern (pattern 3 for a sort not declared, pattern 2 for one at
    /// another number of arguments).
    fn sort_in(&mut self, sort: &Sort, variables: &[&str], node: usize, place: Place) -> bool {
        let mut pending = vec![sort];
        let mut valid = true;
        while let Some(sort) = pending.pop() {
            match sort {
                Sort::Variable(name) => {
                    if !variables.contains(&name.as_str()) {
                        self.report(
                            Condition::UnlistedSortVariable,
                            node,
                            format!("sort variable {name} is not declared by the sentence"),
                        );
                        valid = false;
                    }
                }
                Sort::Application { name, arguments } => {
                    match self.scope.sort_arity(name) {
                        None => {
                            self.report(
                                match place {
                                    Place::Declaration => Condition::DeclarationSortNotInScope,
                                    Place::Pattern => Condition::UndeclaredSort,
                                },
                                node,
                                format!("sort {name} is not declared in scope"),
                            );
                            valid = false;
                        }
                        Some(arity) if arity != arguments.len() => {
                            self.report(
                                match place {
                                    Place::Declaration => Condition::DeclarationSortNotInScope,
                                    Place::Pattern => Condition::SortArity,
                                },
                                node,
                                format!(
                                    "sort {name} takes {arity} arguments, but is given {}",
                                    arguments.len()
                                ),
                            );
                            valid = false;
                        }
                        Some(_) => {}
                    }
                    pending.extend(arguments);
                }
            }
        }
        valid
    }

    /// The sort of `pattern`, reporting every violation in it; `None` where its sort cannot be
    /// known (an undeclared head, an ill-formed sort), above which no sort is compared.
    fn pattern(&mut self, root: &Pattern, variables: &[&str]) -> Option<Sort> {
        for (node, message) in binder_mismatches(root) {
            self.report(Condition::BinderSort, node, message);
        }
        let mut steps = vec![Step::Enter(root)];
        let mut sorts: Vec<Option<Sort>> = Vec::new();
        let mut counter = 0;
        while let Some(step) = steps.pop() {
            match step {
                Step::Enter(pattern) => {
                    counter += 1;
                    steps.push(Step::Exit(pattern, counter));
                    for child in children(pattern).into_iter().rev() {
                        steps.push(Step::Enter(child));
                    }
                }
                Step::Exit(pattern, node) => {
                    let count = children(pattern).len();
                    let operands = sorts.split_off(sorts.len() - count);
                    let sort = self.node(pattern, operands, variables, node);
                    sorts.push(sort);
                }
            }
        }
        sorts.pop().flatten()
    }

    /// The sort of `pattern` given its children's sorts, `operands` in order.
    fn node(
        &mut self,
        pattern: &Pattern,
        operands: Vec<Option<Sort>>,
        variables: &[&str],
        node: usize,
    ) -> Option<Sort> {
        match pattern {
            Pattern::String(_) => Some(Sort::Application {
                name: "SortString".to_owned(),
                arguments: Vec::new(),
            }),
            Pattern::Variable(variable) => self
                .sort(&variable.sort, variables, node)
                .then(|| variable.sort.clone()),
            Pattern::DomainValue { sort, .. }
            | Pattern::Top { sort }
            | Pattern::Bottom { sort } => self.sort(sort, variables, node).then(|| sort.clone()),
            Pattern::Application { symbol, .. } => {
                self.application(symbol, &operands, None, variables, node)
            }
            Pattern::AssociativeApplication {
                associativity,
                symbol,
                ..
            } => self.application(symbol, &operands, Some(*associativity), variables, node),
            Pattern::And { sort, .. }
            | Pattern::Or { sort, .. }
            | Pattern::Not { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Implies { sort, .. }
            | Pattern::Iff { sort, .. }
            | Pattern::Rewrites { sort, .. } => {
                let valid = self.sort(sort, variables, node);
                if valid {
                    self.operands(connective_name(pattern), sort, &operands, node);
                }
                valid.then(|| sort.clone())
            }
            Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
                let valid = self.sort(sort, variables, node);
                self.sort(&variable.sort, variables, node);
                if valid {
                    self.operands(connective_name(pattern), sort, &operands, node);
                }
                valid.then(|| sort.clone())
            }
            Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
                let valid = self.sort(&variable.sort, variables, node);
                if valid {
                    self.operands(connective_name(pattern), &variable.sort, &operands, node);
                }
                valid.then(|| variable.sort.clone())
            }
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                let operand_valid = self.sort(operand_sort, variables, node);
                let result_valid = self.sort(result_sort, variables, node);
                if operand_valid {
                    self.operands(connective_name(pattern), operand_sort, &operands, node);
                }
                result_valid.then(|| result_sort.clone())
            }
        }
    }

    /// Reports each of `operands` whose sort is known and is not `expected`.
    fn operands(
        &mut self,
        connective: &str,
        expected: &Sort,
        operands: &[Option<Sort>],
        node: usize,
    ) {
        for (position, operand) in operands.iter().enumerate() {
            if let Some(actual) = operand
                && actual != expected
            {
                self.report(
                    Condition::OperandSort,
                    node,
                    format!(
                        "{connective}: operand {} has sort {} where the connective's sort is {}",
                        position + 1,
                        render(actual),
                        render(expected)
                    ),
                );
            }
        }
    }

    /// The sort of an application of `symbol` to operands of sorts `operands`, plainly or as an
    /// associative fold.
    fn application(
        &mut self,
        symbol: &Symbol,
        operands: &[Option<Sort>],
        associativity: Option<Associativity>,
        variables: &[&str],
        node: usize,
    ) -> Option<Sort> {
        // The fold of no operand stands for nothing, whatever the head and its declaration, so
        // the form is reported first and has no sort; the head's own conditions are still read.
        let no_operand = associativity.is_some() && operands.is_empty();
        if no_operand {
            self.report(
                Condition::AssociativeNoOperand,
                node,
                format!(
                    "\\{}-assoc of {} has no operand: an associative application with no \
                     operands is no pattern (kk:t691-assoc-chain (1)(f))",
                    if associativity == Some(Associativity::Left) {
                        "left"
                    } else {
                        "right"
                    },
                    symbol.name
                ),
            );
        }
        let mut sort_arguments_valid = true;
        for sort in &symbol.sort_parameters {
            sort_arguments_valid &= self.sort(sort, variables, node);
        }
        let Some(head) = self.scope.head(&symbol.name) else {
            self.report(
                Condition::UndeclaredHead,
                node,
                format!("symbol or alias {} is not declared in scope", symbol.name),
            );
            return None;
        };
        if head.parameters.len() != symbol.sort_parameters.len() {
            self.report(
                Condition::SortArgumentCount,
                node,
                format!(
                    "symbol or alias {} takes {} sort arguments, but is given {}",
                    symbol.name,
                    head.parameters.len(),
                    symbol.sort_parameters.len()
                ),
            );
            return None;
        }
        if !sort_arguments_valid {
            return None;
        }
        let substitution = head
            .parameters
            .iter()
            .copied()
            .zip(&symbol.sort_parameters)
            .collect::<BTreeMap<_, _>>();
        let expected = head
            .arguments
            .iter()
            .map(|sort| substitute(sort, &substitution))
            .collect::<Vec<_>>();
        let result = substitute(head.result, &substitution);
        let mismatch = |checker: &mut Self, position: usize, actual: &Sort, expected: &Sort| {
            checker.report(
                Condition::ArgumentSort,
                node,
                format!(
                    "symbol or alias {}: argument {} has sort {} where its declaration asks for {}",
                    symbol.name,
                    position + 1,
                    render(actual),
                    render(expected)
                ),
            );
        };
        let Some(associativity) = associativity else {
            if expected.len() != operands.len() {
                self.report(
                    Condition::ArgumentCount,
                    node,
                    format!(
                        "symbol or alias {} takes {} arguments, but is given {}",
                        symbol.name,
                        expected.len(),
                        operands.len()
                    ),
                );
                return Some(result);
            }
            for (position, (operand, expected)) in operands.iter().zip(&expected).enumerate() {
                if let Some(actual) = operand
                    && actual != expected
                {
                    mismatch(self, position, actual, expected);
                }
            }
            return Some(result);
        };
        // `\left-assoc{}(f(a1, ..., an))` is `f(...f(f(a1, a2), a3)..., an)` and
        // `\right-assoc{}(f(a1, ..., an))` is `f(a1, f(a2, ...f(an-1, an)...))`: each
        // application of the fold must satisfy the conditions. With no operand there is no fold,
        // reported above.
        if no_operand {
            return None;
        }
        let [left, right] = expected.as_slice() else {
            self.report(
                Condition::ArgumentCount,
                node,
                format!(
                    "an associative application needs a binary head, but {} takes {} arguments",
                    symbol.name,
                    expected.len()
                ),
            );
            return Some(result);
        };
        let Some((first, rest)) = operands.split_first() else {
            unreachable!("an associative application with no operand returned above");
        };
        match associativity {
            Associativity::Left => {
                let mut accumulated = first.clone();
                for operand in rest {
                    if let Some(actual) = &accumulated
                        && actual != left
                    {
                        mismatch(self, 0, actual, left);
                    }
                    if let Some(actual) = operand
                        && actual != right
                    {
                        mismatch(self, 1, actual, right);
                    }
                    accumulated = Some(result.clone());
                }
                accumulated
            }
            Associativity::Right => {
                let Some((last, init)) = operands.split_last() else {
                    unreachable!("the operands are not empty");
                };
                for operand in init {
                    if let Some(actual) = operand
                        && actual != left
                    {
                        mismatch(self, 0, actual, left);
                    }
                }
                if init.is_empty() {
                    return last.clone();
                }
                if let Some(actual) = last
                    && actual != right
                {
                    mismatch(self, 1, actual, right);
                }
                if init.len() > 1 && &result != right {
                    mismatch(self, 1, &result, right);
                }
                Some(result)
            }
        }
    }
}

/// The children of `pattern` whose sorts its node reads. A binder's variable is no child: its
/// sort is read from the variable.
fn children(pattern: &Pattern) -> Vec<&Pattern> {
    match pattern {
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => Vec::new(),
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => arguments.iter().collect(),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => vec![argument],
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => vec![left, right],
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => vec![body],
    }
}

fn connective_name(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::And { .. } => "\\and",
        Pattern::Or { .. } => "\\or",
        Pattern::Not { .. } => "\\not",
        Pattern::Next { .. } => "\\next",
        Pattern::Implies { .. } => "\\implies",
        Pattern::Iff { .. } => "\\iff",
        Pattern::Rewrites { .. } => "\\rewrites",
        Pattern::Exists { .. } => "\\exists",
        Pattern::Forall { .. } => "\\forall",
        Pattern::Mu { .. } => "\\mu",
        Pattern::Nu { .. } => "\\nu",
        Pattern::Ceil { .. } => "\\ceil",
        Pattern::Floor { .. } => "\\floor",
        Pattern::Equals { .. } => "\\equals",
        Pattern::In { .. } => "\\in",
        _ => "",
    }
}

/// `sort` with its sort variables replaced as `substitution` maps them.
fn substitute(sort: &Sort, substitution: &BTreeMap<&str, &Sort>) -> Sort {
    match sort {
        Sort::Variable(name) => substitution
            .get(name.as_str())
            .map_or_else(|| sort.clone(), |replacement| (*replacement).clone()),
        Sort::Application { name, arguments } => Sort::Application {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute(argument, substitution))
                .collect(),
        },
    }
}

/// `sort` as KORE writes it.
fn render(sort: &Sort) -> String {
    match sort {
        Sort::Variable(name) => name.clone(),
        Sort::Application { name, arguments } => format!(
            "{name}{{{}}}",
            arguments.iter().map(render).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// `symbol` as KORE writes it, with its sort arguments.
fn render_symbol(symbol: &Symbol) -> String {
    format!(
        "{}{{{}}}",
        symbol.name,
        symbol
            .sort_parameters
            .iter()
            .map(render)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// The binder of `pattern`, if it is one: its variable and its body.
fn binder(pattern: &Pattern) -> Option<(&Variable, &Pattern)> {
    match pattern {
        Pattern::Exists { variable, body, .. }
        | Pattern::Forall { variable, body, .. }
        | Pattern::Mu { variable, body }
        | Pattern::Nu { variable, body } => Some((variable, body)),
        _ => None,
    }
}

/// The variables bound around a pattern, shared by the patterns below the same binders.
type Bound<'p> = std::rc::Rc<Vec<(VariableKind, &'p str)>>;

/// The free variables of `root`, each once, in the order of first occurrence.
pub(crate) fn free_variables(root: &Pattern) -> Vec<&Variable> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    // Each entry is a pattern and the variables bound around it.
    let mut pending: Vec<(&Pattern, Bound<'_>)> = vec![(root, std::rc::Rc::new(Vec::new()))];
    while let Some((pattern, bound)) = pending.pop() {
        if let Pattern::Variable(variable) = pattern {
            let key = (variable.kind, variable.name.as_str());
            if !bound.contains(&key) && seen.insert(key) {
                found.push(variable);
            }
            continue;
        }
        let inner = match binder(pattern) {
            Some((variable, _)) => {
                let mut inner = (*bound).clone();
                inner.push((variable.kind, variable.name.as_str()));
                std::rc::Rc::new(inner)
            }
            None => bound,
        };
        for child in children(pattern).into_iter().rev() {
            pending.push((child, std::rc::Rc::clone(&inner)));
        }
    }
    found
}

/// Each binder of `root` whose variable's sort differs from a free occurrence of that variable
/// in its body (pattern 5), with the binder's pre-order position (counted as [`children`] orders
/// the nodes, from 1) and a message.
fn binder_mismatches(root: &Pattern) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    let mut pending = vec![root];
    let mut counter = 0;
    while let Some(pattern) = pending.pop() {
        counter += 1;
        if let Some((variable, body)) = binder(pattern) {
            let key = (variable.kind, variable.name.as_str());
            if let Some(occurrence) = free_variables(body).into_iter().find(|occurrence| {
                (occurrence.kind, occurrence.name.as_str()) == key
                    && occurrence.sort != variable.sort
            }) {
                found.push((
                    counter,
                    format!(
                        "{}: the bound variable {} has sort {} and occurs free in the body at sort {}",
                        connective_name(pattern),
                        variable.name,
                        render(&variable.sort),
                        render(&occurrence.sort)
                    ),
                ));
            }
        }
        for child in children(pattern).into_iter().rev() {
            pending.push(child);
        }
    }
    found
}
