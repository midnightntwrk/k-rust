//! The digest of a finding's name (the parent module's documentation, "The digest"): SHA-256,
//! truncated to 128 bits, over a version tag, the finding's kind, an inner pair's position, the
//! hook or precondition row it states, each of its compiled sentences, and the declarations of
//! the symbols those sentences (and the row) apply.
//!
//! A sentence is hashed by exclusion: every field of the internalized [`RewriteRule`] and of its
//! [`RuleAttributes`] is read, the two structs destructured without `..` so that a field added
//! later does not compile until it is either hashed or excluded here, and only these are
//! excluded:
//! - `label` and `unique_id`: what the name's readable part calls the sentence, not what it says;
//! - `origins`: the written source, location and place in its module, which every edit above the
//!   sentence moves;
//! - `computed_attributes`: what the load derived from the rule and the rest of the definition
//!   (variable sets, discharges, caches), not part of the sentence; the parts it is derived from
//!   are hashed. Of the rest of the definition, only the declarations of the applied symbols,
//!   with the facts other sentences state of them (below), are covered.
//!
//! The patterns (left-hand side, right-hand side, conditions) are hashed as their KORE
//! externalization, node by node in pre-order with each node's child count, so that the bytes
//! read back one pattern; each variable is renamed by its first occurrence in that walk, over the
//! whole sentence, so two sentences that differ by a renaming of variables have one digest.
//!
//! A symbol's declaration is its sort variables, argument sorts, result sort and every symbol
//! attribute the backend keeps ([`SymbolAttributes`], read back as its declaration and
//! destructured without `..`, so a field added later does not compile until it is hashed; the
//! algebraic axioms, SMT attribute and collections by their `Debug` text, which writes every
//! field). An optional field (the SMT attribute, the hook, the collections, and a sentence's
//! alternative and overload) is hashed by its presence first, the number 0 for none and 1 then
//! its value for one, so that no value reads as absence: a hook named `none` is not the absent
//! hook. The one exception is the keywords of a symbol whose name and `symbol'Kywd'` make it
//! different `BYTES` constants, hashed under their own tag only where they part, so that adding
//! the field left every agreeing symbol's digest as it was. Each attribute has its own tag. The
//! attributes include the facts the definition's written sentences state of the
//! symbol ([`StatedSymbolFacts`](crate::term::StatedSymbolFacts)): whether it has one value
//! (at every instance, and the instances an F1 sentence is written at where those add a fact:
//! not for a symbol that has one value at every instance without them, as a sort injection
//! has, so that its F1 at each subsort pair is left out),
//! whether it is one way, and whether a sentence states it apart from each symbol the finding
//! applies, its apartness from symbols the finding does not apply being left out, as a
//! constructor added to a sort would otherwise change the name of every finding about its
//! siblings. So an edit, a deletion or an erratum of such a sentence about the applied symbols
//! changes the digest. The subsort and overload relations of the mentioned sorts are not
//! covered, nor is any equation other than the finding's own and those stated facts: every new
//! sort sits under `KItem`, so covering the relations would change every digest at an unrelated
//! edit.
//!
//! The apartness of a symbol from the injections into its sort that kk:t401-inj-ctor-distinct's
//! convention adds (`SymbolAttributes::apart_from_injections`) is not hashed either, by the same
//! rule: it is no written sentence about the symbol but the subsort relation read through the
//! convention's scope test. Most of the test's keys are attributes hashed here (`function`,
//! `anywhere`, `sortInjection` by the symbol's type, `macro` or `alias`, `idem` among the
//! algebraic axioms); one is the overload relation (a `symbol-overload{}()` attribute naming the
//! symbol), which is left out; `macro-rec`, `alias-rec`, `unit` and the hooked-symbol sentence
//! kind are read by the test from the written declaration and kept by no field hashed here.
//! Hashing the source sorts would rename every finding about a constructor of `KItem` at each
//! new sort.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast as kore;
use sha2::{Digest as _, Sha256};

use crate::{
    definition::BackendDefinition,
    externalize,
    rule::{Concreteness, RewriteRule, RuleAttributes, RuleRhs},
    term::{
        FunctionType, Sort, SymbolAttributes, SymbolDeclaration, SymbolType,
        names::{VariableProvenance, split_marker},
    },
};

/// The version of the digest's encoding: a change to what it reads, or how, changes every
/// digest, so the names of the previous version are refused as `changed` once. v2 hashes each
/// symbol attribute under its own tag, an optional field by its presence then its value, and the
/// stated facts as named facts, where v1 hashed the attributes' `Debug` text.
pub const DIGEST_VERSION: &str = "k-rust-backend/finding-name/v2";

/// The bytes a digest is computed from, each field tagged and length-prefixed so that two
/// different encodings never write the same bytes.
pub(super) struct Writer {
    hasher: Sha256,
    /// The symbols the encoded sentences and row apply, KORE names.
    symbols: BTreeSet<String>,
}

impl Writer {
    pub(super) fn new(kind: &str) -> Self {
        let mut writer = Self {
            hasher: Sha256::new(),
            symbols: BTreeSet::new(),
        };
        writer.text(b'v', DIGEST_VERSION);
        writer.text(b'k', kind);
        writer
    }

    fn bytes(&mut self, tag: u8, bytes: &[u8]) {
        self.hasher.update([tag]);
        self.hasher.update((bytes.len() as u64).to_le_bytes());
        self.hasher.update(bytes);
    }

    pub(super) fn text(&mut self, tag: u8, text: &str) {
        self.bytes(tag, text.as_bytes());
    }

    pub(super) fn number(&mut self, tag: u8, number: u64) {
        self.bytes(tag, &number.to_le_bytes());
    }

    /// An optional field: the number 0 when absent; the number 1, then the text, when present.
    fn optional(&mut self, tag: u8, text: Option<&str>) {
        match text {
            None => self.number(tag, 0),
            Some(text) => {
                self.number(tag, 1);
                self.text(tag, text);
            }
        }
    }

    /// A symbol the finding names outside its sentences (a precondition row's), whose
    /// declaration [`Self::finish`] hashes.
    pub(super) fn symbol(&mut self, name: &str) {
        self.symbols.insert(name.to_owned());
    }

    /// One compiled sentence (the module documentation).
    pub(super) fn rule(&mut self, rule: &RewriteRule) {
        let RewriteRule {
            lhs,
            lhs_alternative,
            rhs,
            requires,
            ensures,
            attributes,
            // Derived from the rest of the rule and the definition (the module documentation).
            computed_attributes: _,
            existentials,
        } = rule;
        let RuleAttributes {
            priority,
            numbers,
            // What the readable part calls the sentence.
            label: _,
            unique_id: _,
            simplification,
            preserves_definedness,
            concreteness,
            smt_lemma,
            executable,
            // Provenance: source, location and place in the module.
            origins: _,
            overload,
            frontend_readings,
        } = attributes;
        let mut names = Renaming::default();
        self.text(b'S', "sentence");
        self.pattern(&externalize::term(lhs), &mut names);
        match lhs_alternative {
            Some(alternative) => {
                self.number(b'a', 1);
                self.number(b'a', *alternative as u64);
            }
            None => self.number(b'a', 0),
        }
        let condition_sort = Sort::variable("R");
        match rhs {
            RuleRhs::Term(term) => {
                self.text(b'r', "term");
                self.pattern(&externalize::term(term), &mut names);
            }
            RuleRhs::Disjunction(alternatives) => {
                self.text(b'r', "disjunction");
                self.number(b'n', alternatives.len() as u64);
                for alternative in alternatives {
                    self.pattern(&externalize::term(&alternative.term), &mut names);
                    self.number(b'n', alternative.ensures.len() as u64);
                    for predicate in alternative.ensures.iter() {
                        self.pattern(
                            &externalize::ml_pattern(predicate, &condition_sort),
                            &mut names,
                        );
                    }
                }
            }
            RuleRhs::Top => self.text(b'r', "top"),
            RuleRhs::Bottom => self.text(b'r', "bottom"),
            RuleRhs::Predicates(predicates) => {
                self.text(b'r', "predicates");
                self.number(b'n', predicates.len() as u64);
                for predicate in predicates {
                    self.pattern(
                        &externalize::ml_pattern(predicate, &condition_sort),
                        &mut names,
                    );
                }
            }
        }
        for (tag, condition) in [(b'q', requires), (b'e', ensures)] {
            self.number(tag, condition.len() as u64);
            for predicate in condition.iter() {
                self.pattern(
                    &externalize::ml_pattern(predicate, &condition_sort),
                    &mut names,
                );
            }
        }
        let mut renamed = existentials
            .iter()
            .map(|variable| {
                (
                    names.name(false, &externalize::external_variable_name(&variable.name)),
                    externalize::sort(&variable.sort).to_string(),
                )
            })
            .collect::<Vec<_>>();
        renamed.sort();
        self.number(b'x', renamed.len() as u64);
        for (name, sort) in renamed {
            self.text(b'x', &name);
            self.text(b's', &sort);
        }
        self.number(b'p', *priority);
        // Marks of one number are their rank; marks of several state each candidate, so two
        // rules that differ there are told apart (and every other rule's digest is unchanged).
        if numbers.several().is_some() {
            let candidates = numbers.candidates();
            self.number(b'm', candidates.len() as u64);
            for candidate in candidates {
                self.number(b'm', candidate);
            }
        } else if numbers.owise {
            // An owise mark of one number ranks 200, as a stated 200 does, but the two are
            // different marks (an owise sentence applies only where no other of its group does,
            // and `deferred::fold_selected_requires` reads the mark), so they are told apart.
            self.number(b'o', 1);
        }
        self.number(b'b', u64::from(*simplification));
        self.number(b'b', u64::from(*preserves_definedness));
        self.number(b'b', u64::from(*smt_lemma));
        self.number(b'b', u64::from(*executable));
        // The readings the sentence rests on are part of what it states; hashed only where it
        // lists some, so that every other sentence's digest is unchanged.
        if !frontend_readings.is_empty() {
            self.number(b'd', frontend_readings.len() as u64);
            for reading in frontend_readings {
                self.text(b'd', reading.parameter);
                self.text(b'd', reading.reading);
            }
        }
        match concreteness {
            Concreteness::Unconstrained => self.text(b'c', "unconstrained"),
            Concreteness::All(kind) => self.text(b'c', &format!("all {kind:?}")),
            Concreteness::Some(constrained) => {
                // A constraint names a rule variable by its name without the provenance marker
                // and by its sort: renamed as that variable is.
                let externals = rule
                    .computed_attributes
                    .variables
                    .iter()
                    .map(|variable| {
                        let unmarked = split_marker(
                            &variable.name,
                            &[VariableProvenance::Rule, VariableProvenance::Equation],
                        )
                        .1
                        .into_owned();
                        (
                            (unmarked, variable.sort),
                            externalize::external_variable_name(&variable.name),
                        )
                    })
                    .collect::<BTreeMap<_, _>>();
                let mut constraints = constrained
                    .iter()
                    .map(|((name, sort), kind)| {
                        let renamed = externals
                            .get(&(name.to_string(), *sort))
                            .and_then(|external| names.existing(false, external))
                            .unwrap_or_else(|| format!("unread {name}"));
                        (
                            renamed,
                            externalize::sort(sort).to_string(),
                            format!("{kind:?}"),
                        )
                    })
                    .collect::<Vec<_>>();
                constraints.sort();
                self.text(b'c', "some");
                self.number(b'n', constraints.len() as u64);
                for (name, sort, kind) in constraints {
                    self.text(b'x', &name);
                    self.text(b's', &sort);
                    self.text(b'c', &kind);
                }
            }
        }
        match overload {
            Some((greater, lesser)) => {
                self.number(b'o', 1);
                self.text(b'o', greater);
                self.text(b'o', lesser);
                self.symbols.insert(greater.to_string());
                self.symbols.insert(lesser.to_string());
            }
            None => self.number(b'o', 0),
        }
    }

    /// `pattern` node by node in pre-order, each with its child count, variables renamed by
    /// `names`; every applied symbol is remembered for [`Self::finish`].
    fn pattern(&mut self, pattern: &kore::Pattern, names: &mut Renaming) {
        let mut work = vec![pattern];
        while let Some(node) = work.pop() {
            let children = k_rust_kore::kore::walk::children(node);
            self.node(node, names);
            self.number(b'n', children.len() as u64);
            work.extend(children.into_iter().rev());
        }
    }

    fn node(&mut self, node: &kore::Pattern, names: &mut Renaming) {
        use kore::Pattern;
        match node {
            Pattern::String(text) => self.bytes(1, text.as_bytes()),
            Pattern::Variable(variable) => {
                self.text(2, "variable");
                self.variable(variable, names);
            }
            Pattern::Application { symbol, .. } => {
                self.text(3, &symbol.to_string());
                self.symbols.insert(symbol.name.clone());
            }
            Pattern::Top { sort } => self.text(4, &sort.to_string()),
            Pattern::Bottom { sort } => self.text(5, &sort.to_string()),
            Pattern::And { sort, .. } => self.text(6, &sort.to_string()),
            Pattern::Or { sort, .. } => self.text(7, &sort.to_string()),
            Pattern::Not { sort, .. } => self.text(8, &sort.to_string()),
            Pattern::Next { sort, .. } => self.text(9, &sort.to_string()),
            Pattern::Implies { sort, .. } => self.text(10, &sort.to_string()),
            Pattern::Iff { sort, .. } => self.text(11, &sort.to_string()),
            Pattern::Rewrites { sort, .. } => self.text(12, &sort.to_string()),
            Pattern::Exists { sort, variable, .. } => {
                self.text(13, &sort.to_string());
                self.variable(variable, names);
            }
            Pattern::Forall { sort, variable, .. } => {
                self.text(14, &sort.to_string());
                self.variable(variable, names);
            }
            Pattern::Mu { variable, .. } => {
                self.text(15, "mu");
                self.variable(variable, names);
            }
            Pattern::Nu { variable, .. } => {
                self.text(16, "nu");
                self.variable(variable, names);
            }
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            } => {
                self.text(17, &operand_sort.to_string());
                self.text(17, &result_sort.to_string());
            }
            Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            } => {
                self.text(18, &operand_sort.to_string());
                self.text(18, &result_sort.to_string());
            }
            Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            } => {
                self.text(19, &operand_sort.to_string());
                self.text(19, &result_sort.to_string());
            }
            Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                self.text(20, &operand_sort.to_string());
                self.text(20, &result_sort.to_string());
            }
            Pattern::DomainValue { sort, value } => {
                self.text(21, &sort.to_string());
                self.bytes(21, value.as_bytes());
            }
            Pattern::AssociativeApplication {
                associativity,
                symbol,
                ..
            } => {
                self.text(22, &format!("{associativity:?}"));
                self.text(22, &symbol.to_string());
                self.symbols.insert(symbol.name.clone());
            }
        }
    }

    fn variable(&mut self, variable: &kore::Variable, names: &mut Renaming) {
        let set = variable.kind == kore::VariableKind::Set;
        let name = names.name(set, &variable.name);
        self.text(b'x', &name);
        self.text(b's', &variable.sort.to_string());
    }

    /// The digest: the declarations of every symbol remembered, then the hash, truncated to 128
    /// bits, as 32 lowercase hexadecimal digits.
    pub(super) fn finish(mut self, definition: &BackendDefinition) -> String {
        let symbols = std::mem::take(&mut self.symbols);
        self.number(b'n', symbols.len() as u64);
        for name in &symbols {
            self.text(b'y', name);
            match definition.symbols().get(name.as_str()) {
                Some(symbol) => {
                    let crate::term::Symbol {
                        name: _,
                        sort_variables,
                        argument_sorts,
                        result_sort,
                        attributes,
                    } = &**symbol;
                    self.number(b'n', sort_variables.len() as u64);
                    for variable in sort_variables {
                        self.text(b'v', variable);
                    }
                    self.number(b'n', argument_sorts.len() as u64);
                    for sort in argument_sorts {
                        self.text(b's', &externalize::sort(sort).to_string());
                    }
                    self.text(b's', &externalize::sort(result_sort).to_string());
                    self.attributes(attributes, &symbols);
                }
                None => self.text(b'u', "undeclared"),
            }
        }
        let hash: [u8; 32] = self.hasher.finalize().into();
        hash[..16]
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    /// Every field of a symbol's attributes, each under its own tag (the module documentation).
    /// The declaration is destructured without `..`, so a field added later does not compile
    /// until it is hashed here. The facts the written sentences state are hashed as named facts:
    /// one value, one way, and, for each symbol the finding applies (`symbols`, in order), whether
    /// a sentence states this symbol apart from it.
    fn attributes(&mut self, attributes: &SymbolAttributes, symbols: &BTreeSet<String>) {
        let SymbolDeclaration {
            symbol_type,
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            algebraic,
            macro_or_alias,
            has_evaluators,
            smt,
            hook,
            collection,
            result_collection,
            stated,
            parted_constant_keywords,
        } = attributes.declaration();
        self.text(
            b't',
            match symbol_type {
                SymbolType::Constructor => "constructor",
                SymbolType::Function(FunctionType::Total) => "total",
                SymbolType::Function(FunctionType::Partial) => "partial",
                SymbolType::Plain => "plain",
            },
        );
        for flag in [
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            macro_or_alias,
            has_evaluators,
        ] {
            self.number(b'b', u64::from(flag));
        }
        self.text(b'g', &format!("{algebraic:?}"));
        self.optional(b'i', smt.map(|smt| format!("{smt:?}")).as_deref());
        self.optional(b'h', hook.as_deref());
        self.optional(
            b'l',
            collection
                .map(|collection| format!("{collection:?}"))
                .as_deref(),
        );
        self.optional(
            b'l',
            result_collection
                .map(|collection| format!("{collection:?}"))
                .as_deref(),
        );
        self.number(b'f', u64::from(stated.one_value()));
        // The instances at which an F1 written at less than every instance states one value,
        // hashed under their own tag only where some is written (a count, then each instance's
        // sorts), so that the digest of a symbol with none is the one before they were read.
        // Only where they add a fact: a symbol that has one value at every instance without them
        // (`SymbolAttributes::one_value_without_instance_sentences`: a sort injection, a
        // `function{}()` beside `total{}()`, a symbol with an F1 written at every instance)
        // answers every step as it would with none, so they state nothing a name must follow.
        // A kompiled text writes one such F1 for `inj` at each subsort pair; hashing them would
        // rename every finding that applies `inj` at an edit that adds or drops a subsort
        // anywhere, with no judgement changed.
        let instances = stated.one_value_instances();
        if !instances.is_empty() && !attributes.one_value_without_instance_sentences() {
            self.number(b'I', instances.len() as u64);
            for instance in instances {
                self.number(b'I', instance.len() as u64);
                for sort in instance {
                    self.text(b'I', &externalize::sort(sort).to_string());
                }
            }
        }
        self.number(b'f', u64::from(stated.one_way()));
        self.number(b'f', symbols.len() as u64);
        for other in symbols {
            self.number(b'f', u64::from(stated.apart_from(other)));
        }
        // The keywords of a symbol whose name and `symbol'Kywd'` make it different `BYTES`
        // constants, hashed only where they part (a count, then each keyword), so that the
        // digests of symbols whose marks agree, every kompiled text's, are those before the
        // field was kept.
        if let Some(keywords) = parted_constant_keywords {
            self.number(b'w', keywords.len() as u64);
            for keyword in keywords.iter() {
                self.text(b'w', keyword);
            }
        }
    }
}

/// The renaming of one sentence's variables by first occurrence: the `n`th distinct variable
/// met is `V{n}` (`@V{n}` for a set variable).
#[derive(Default)]
struct Renaming(BTreeMap<(bool, String), usize>);

impl Renaming {
    fn name(&mut self, set: bool, name: &str) -> String {
        let next = self.0.len();
        let index = *self.0.entry((set, name.to_owned())).or_insert(next);
        if set {
            format!("@V{index}")
        } else {
            format!("V{index}")
        }
    }

    fn existing(&self, set: bool, name: &str) -> Option<String> {
        self.0.get(&(set, name.to_owned())).map(|index| {
            if set {
                format!("@V{index}")
            } else {
                format!("V{index}")
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use sha2::Digest as _;

    use super::Writer;
    use crate::{
        smt::SmtType,
        term::{FunctionType, Sort, StatedSymbolFacts, SymbolAttributes, SymbolType},
    };

    /// The hash of one symbol's attributes as [`Writer::finish`] writes them.
    fn hash(attributes: &SymbolAttributes) -> [u8; 32] {
        let mut writer = Writer::new("test");
        writer.attributes(attributes, &BTreeSet::new());
        writer.hasher.finalize().into()
    }

    /// A hook named `none` is not the absent hook, and an SMT attribute is not a hook with the
    /// same text: each optional field is hashed by its presence, under its own tag. The contrast:
    /// equal attributes hash alike.
    #[test]
    fn presence_and_tag_tell_optional_attributes_apart() {
        let plain = SymbolAttributes::constructor();
        let mut hook_none = plain.clone();
        hook_none.hook = Some("none".into());
        assert_ne!(hash(&plain), hash(&hook_none));

        let smt = SmtType::Lib("f".to_owned());
        let mut with_smt = plain.clone();
        with_smt.smt = Some(smt.clone());
        let mut with_hook = plain.clone();
        with_hook.hook = Some(format!("{smt:?}").into());
        assert_ne!(hash(&with_smt), hash(&with_hook));

        assert_eq!(hash(&hook_none), hash(&hook_none.clone()));
        assert_eq!(hash(&plain), hash(&SymbolAttributes::constructor()));
    }

    /// `attributes` with the facts `one_value` (F1 at every instance) and, where `at_instance`,
    /// an F1 written at the instance `{SortInt{}}` only.
    fn stated(
        attributes: &SymbolAttributes,
        one_value: bool,
        at_instance: bool,
    ) -> SymbolAttributes {
        let instances = if at_instance {
            BTreeSet::from([vec![Sort::simple("SortInt")]])
        } else {
            BTreeSet::new()
        };
        attributes.clone().with_stated_facts(
            StatedSymbolFacts::new(one_value, false, BTreeSet::new())
                .with_one_value_instances(instances),
        )
    }

    /// Whether an F1 written at one instance changes the hash of `attributes`.
    fn instance_hashed(attributes: &SymbolAttributes, one_value: bool) -> bool {
        hash(&stated(attributes, one_value, true)) != hash(&stated(attributes, one_value, false))
    }

    /// An F1 written at less than every instance is hashed where it adds a fact: at a partial
    /// function, a plain symbol, a function whose one value rests on `functional{}()` alone and a
    /// declared constructor whose at most one value rests on a reading, each of which it gives
    /// one value there with nothing asked. It is not hashed where the symbol has one value at
    /// every instance without it: a sort injection (the F1 kompile writes at each subsort pair),
    /// a `function{}()` beside `total{}()`, a symbol with an F1 written at every instance. The
    /// contrast pairs differ only in what gives the one value.
    #[test]
    fn an_instance_f1_is_hashed_only_where_it_adds_a_fact() {
        let typed = |symbol_type: SymbolType| {
            let mut attributes = SymbolAttributes::constructor();
            attributes.set_symbol_type(symbol_type);
            attributes.with_declared_function(true)
        };
        let partial = typed(SymbolType::Function(FunctionType::Partial));
        let mut plain = SymbolAttributes::constructor();
        plain.set_symbol_type(SymbolType::Plain);
        let total = typed(SymbolType::Function(FunctionType::Total));
        let mut functional_alone = total.clone();
        functional_alone.functional_axiom_alone = true;
        let declared_constructor = SymbolAttributes::constructor();
        let mut injection = SymbolAttributes::constructor().declaration();
        injection.declared_constructor = false;
        let injection = SymbolAttributes::from(injection);

        for adds in [&partial, &plain, &functional_alone, &declared_constructor] {
            assert!(!adds.one_value_without_instance_sentences(), "{adds:?}");
            assert!(instance_hashed(adds, false), "{adds:?}");
        }
        for redundant in [&injection, &total] {
            assert!(
                redundant.one_value_without_instance_sentences(),
                "{redundant:?}"
            );
            assert!(!instance_hashed(redundant, false), "{redundant:?}");
        }
        // An F1 at every instance gives the partial function one value at each, so one written
        // at an instance adds nothing beside it.
        assert!(!instance_hashed(&partial, true));
    }
}
