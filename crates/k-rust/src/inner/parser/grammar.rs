//! ```toml algorithm
//! id = "parser.grammar.build"
//! name = "construction of a reusable inner-parser grammar"
//! sites = ["Grammar::from_collected_sentences", "Grammar::from_rule_sentences", "Grammar::from_program_sentences", "Grammar::from_configuration_sentences", "Grammar::from_sentences", "Grammar::add_production"]
//! variable = "S = visible sentences; I = production items"
//! counters = ["ParserGrammarBuilds"]
//! span = "per call"
//!
//! [[cost]]
//! mode = "one grammar"
//! bound = "O(S x I) plus declared relation and specialization work"
//! ```
//!
//! ```toml algorithm
//! id = "parser.grammar.unary_cycles"
//! name = "detection of productive unary grammar cycles"
//! sites = ["Grammar::identify_productive_unary_cycles", "unary_reachable", "Grammar::productive_unary_cycle_error"]
//! variable = "P = productions; U = unary productions; V = sorts; E = unary edges"
//! counters = []
//! no_counter = "productive-cycle detection has no dedicated counter"
//!
//! [[cost]]
//! mode = "one grammar"
//! bound = "O(U x V x E)"
//!
//! [[cost]]
//! mode = "one reported unary cycle"
//! bound = "O(P x V) to select a unary production path, plus its rendering"
//! ```
//!
//! Construction of reusable parser grammars from visible K sentences.
//!
//! Production insertion is O(|sentences| * |items|), plus the declared relation computations and
//! the specialized parametric, list, and record expansions. Productive unary-cycle detection is
//! O(|unary productions| * |sorts| * |unary edges|) and runs once after construction.
//! A completed flagged production reports the text span and the unary production path that
//! returns from its child sort to its result sort.

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::{Arc, OnceLock};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::definition::ast::TransientWireValue;
use crate::definition::production_kind::FieldProjectionSource;
use crate::definition::{
    AttributeKey, Attributes, PartialOrder, ProductionCatalog, ProductionItem, Regex as KRegex,
    Sentence, SortDenotations, SortHead, compute_associativities, compute_disambiguation_subsorts,
    compute_overloads, compute_priorities, compute_subsorts, parse_regex,
};
use crate::kast::{FrontendSort, Label, ProductionIdentity, Sort};
use crate::names::BuiltinSort;

use super::disambiguation::parse_apply_priority;
use super::parametric::concretize_parametric_productions;
use super::scanner::{DeclarationSite, Item, Layout, Scanner, compile_item, literal_order};
use super::{
    CyclicDerivation, Grammar, LexingView, ParseError, ParseProvenance, ParserRole, Production,
    ProductionOptions,
};
use crate::kast::TermSpan;

impl Grammar {
    pub(in crate::inner) fn from_program_sentences<'a>(
        sentences: impl IntoIterator<Item = &'a Sentence>,
        source_catalog: &ProductionCatalog<'_>,
        sort_denotations: SortDenotations,
    ) -> Result<Self, ParseError> {
        let mut sentences = sentences.into_iter().cloned().collect::<Vec<_>>();
        // Program grammars parse the empty list as the empty string rather than the
        // `.Sort` terminator. Record each erased terminator's source production at
        // the moment of erasure so the link survives the rewrite.
        let mut erased = Vec::new();
        for sentence in &mut sentences {
            let is_terminator = matches!(
                &*sentence,
                Sentence::Production { items, attributes, .. }
                    if matches!(
                        attributes.string(AttributeKey::UserList),
                        Some("*") | Some("+")
                    )
                        && !items
                            .iter()
                            .any(|item| matches!(item, ProductionItem::NonTerminal { .. }))
            );
            if !is_terminator {
                continue;
            }
            let source = catalog_production(source_catalog, sentence);
            if let Sentence::Production { items, .. } = sentence {
                items.clear();
            }
            if let Some(source) = source {
                erased.push((sentence.clone(), source));
            }
        }
        let program_syntax = sentences.len();
        Self::from_collected_sentences(
            sentences.iter().collect(),
            program_syntax,
            Some(SourceLinks {
                catalog: source_catalog,
                erased,
            }),
            ParserRole::Program,
            false,
            sort_denotations,
        )
    }

    pub fn from_sentences<'a>(
        sentences: impl IntoIterator<Item = &'a Sentence>,
    ) -> Result<Self, ParseError> {
        let sentences = sentences.into_iter().collect::<Vec<_>>();
        let program_syntax = sentences.len();
        Self::from_collected_sentences(
            sentences,
            program_syntax,
            None,
            ParserRole::Rule,
            false,
            SortDenotations::default(),
        )
    }

    #[cfg(all(test, debug_assertions))]
    pub(in crate::inner) fn from_configuration_sentences<'a>(
        sentences: impl IntoIterator<Item = &'a Sentence>,
        sort_denotations: SortDenotations,
    ) -> Result<Self, ParseError> {
        let sentences = sentences.into_iter().collect::<Vec<_>>();
        let program_syntax = sentences.len();
        Self::from_configuration_view(sentences, program_syntax, sort_denotations)
    }

    /// The configuration grammar of `sentences`, whose first `program_syntax` sentences are the
    /// module's own syntax ([`Production::program_text`]) and the rest syntax the configuration
    /// grammar adds to it.
    pub(in crate::inner) fn from_configuration_view<'a>(
        sentences: impl IntoIterator<Item = &'a Sentence>,
        program_syntax: usize,
        sort_denotations: SortDenotations,
    ) -> Result<Self, ParseError> {
        let sentences = sentences.into_iter().collect::<Vec<_>>();
        Self::from_collected_sentences(
            sentences,
            program_syntax,
            None,
            ParserRole::Rule,
            true,
            sort_denotations,
        )
    }

    /// The rule grammar of `sentences`, whose first `program_syntax` sentences are the module's
    /// own syntax ([`Production::program_text`]) and the rest syntax the rule grammar adds to it.
    pub(in crate::inner) fn from_rule_sentences<'a>(
        sentences: impl IntoIterator<Item = &'a Sentence>,
        program_syntax: usize,
        source_catalog: &ProductionCatalog<'_>,
        sort_denotations: SortDenotations,
    ) -> Result<Self, ParseError> {
        let sentences = sentences.into_iter().collect::<Vec<_>>();
        Self::from_collected_sentences(
            sentences,
            program_syntax,
            Some(SourceLinks::catalog(source_catalog)),
            ParserRole::Rule,
            true,
            sort_denotations,
        )
    }

    fn from_collected_sentences(
        sentences: Vec<&Sentence>,
        program_syntax: usize,
        source_links: Option<SourceLinks<'_, '_>>,
        role: ParserRole,
        include_default_layout: bool,
        sort_denotations: SortDenotations,
    ) -> Result<Self, ParseError> {
        let _span = measure::algorithm_span(Algorithm::ParserGrammarBuild);
        let lexical = sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::SyntaxLexical { name, regex, .. } => Some((name, regex)),
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => None,
            })
            .map(|(name, regex)| {
                parse_regex(regex)
                    .map(|regex| (name.clone(), regex))
                    .map_err(|error| ParseError::InvalidRegex {
                        regex: regex.clone(),
                        message: error.to_string(),
                    })
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let layout_declared = sentences.iter().any(|sentence| match sentence {
            Sentence::SyntaxSort { sort, .. } | Sentence::Production { sort, .. } => {
                sort.is_frontend(FrontendSort::Layout)
            }
            Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => false,
        });
        let layout_sentences = sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::Production { sort, items, .. }
                    if sort.is_frontend(FrontendSort::Layout) =>
                {
                    Some((*sentence, items))
                }
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxLexical { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => None,
            })
            .map(|(sentence, items)| match items.as_slice() {
                [ProductionItem::RegexTerminal { regex }] => Ok((sentence, regex.clone())),
                _ => Err(ParseError::InvalidLayoutProduction),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let priorities = compute_priorities(sentences.iter().copied())
            .map_err(|cycle| ParseError::CircularPriorities { path: cycle.path })?;
        let associativities = compute_associativities(sentences.iter().copied());
        let semantic_subsorts = match role {
            ParserRole::Program => compute_subsorts(sentences.iter().copied(), false),
            ParserRole::Rule => compute_disambiguation_subsorts(&sentences),
        }
        .map_err(|cycle| ParseError::CircularSubsorts { path: cycle.path })?;
        let overloads =
            compute_overloads(sentences.iter().copied(), &semantic_subsorts).map_err(|cycle| {
                ParseError::CircularOverloads {
                    path: cycle.path.into_iter().map(|id| id.to_string()).collect(),
                }
            })?;
        let external = source_links.is_some();
        let source_links =
            source_links.unwrap_or_else(|| SourceLinks::catalog(overloads.catalog()));
        let source_production_texts = source_links
            .catalog
            .productions()
            .filter_map(|(id, sentence)| {
                ProductionText::of(sentence).map(|text| (source_links.catalog.identity(id), text))
            })
            .collect();
        let overload_order = {
            let relations = overloads
                .order()
                .direct_relations()
                .iter()
                .filter_map(|(lesser, greater)| {
                    let lesser = if external {
                        source_links.resolve(overloads.catalog().production(*lesser))?
                    } else {
                        overloads.catalog().identity(*lesser)
                    };
                    let greater = if external {
                        source_links.resolve(overloads.catalog().production(*greater))?
                    } else {
                        overloads.catalog().identity(*greater)
                    };
                    (lesser != greater).then_some((lesser, greater))
                })
                .collect::<BTreeSet<_>>();
            PartialOrder::new(relations).map_err(|cycle| ParseError::CircularOverloads {
                path: cycle.path.into_iter().map(|id| id.to_string()).collect(),
            })?
        };
        let layout_sources = layout_sentences
            .into_iter()
            .map(|(sentence, regex)| (regex, source_links.resolve(sentence)))
            .collect::<Vec<_>>();
        let mut grammar = Self {
            sort_denotations,
            scanner: Scanner::default(),
            source_production_texts,
            layout: if include_default_layout {
                Layout::compile_with_default(layout_sources, &lexical)?
            } else if layout_declared {
                Layout::compile(layout_sources, &lexical)?
            } else {
                Layout::default()
            },
            priorities,
            associativities,
            overloads: overload_order,
            role,
            // A parse halts at a token whose lexing may depend on an open point
            // (`Grammar::lexing_walk`), in the program view or in the rule and configuration
            // views, which hold K's lexemes (`kk:t437-lexemes-in-rule-view`).
            halt_view: Some(match role {
                ParserRole::Program => LexingView::Program,
                ParserRole::Rule => LexingView::RuleOrConfiguration,
            }),
            ..Self::default()
        };
        // The placeholders come from the parametric plan and are registered before any
        // production is added, so every unary production is judged against them.
        let concretization = concretize_parametric_productions(&sentences);
        grammar.register_placeholders(&concretization);
        // The module's own syntax, which a program of the module writes: its leading sentences,
        // as far as they are program syntax at all (`is_program_syntax_sentence`).
        let program_syntax = sentences
            .iter()
            .take(program_syntax)
            .copied()
            .filter(|sentence| is_program_syntax_sentence(sentence))
            .map(std::ptr::from_ref)
            .collect::<HashSet<_>>();
        let is_program_syntax =
            |sentence: &Sentence| program_syntax.contains(&std::ptr::from_ref(sentence));
        for sentence in &sentences {
            let Sentence::Production {
                label,
                parameters,
                sort,
                items,
                attributes,
            } = *sentence
            else {
                continue;
            };
            if sort.is_frontend(FrontendSort::Layout) {
                continue;
            }
            // A production with sort parameters stands for its instances at concrete sorts, and
            // the grammar's nonterminals are concrete sorts, so it enters the grammar through
            // the instances `add_parametric_productions` adds from the concretization plan
            // above. The configuration grammar adds the concrete bridge productions it needs.
            if !parameters.is_empty() {
                continue;
            }
            let source_production = source_links.resolve(sentence);
            let source_production_text =
                source_production.and_then(|_| ProductionText::of(sentence));
            grammar.add_production_with_lexical(
                sort.clone(),
                items,
                label.clone(),
                ProductionOptions {
                    token: attributes.has(AttributeKey::Token),
                    transparent: attributes.has(AttributeKey::Bracket),
                    bracket: attributes.has(AttributeKey::Bracket),
                    bracket_label: attributes
                        .label(AttributeKey::BracketLabel)
                        .map(|label| label.name),
                    apply_priority: attributes.string(AttributeKey::ApplyPriority),
                    function: attributes.has(AttributeKey::Function),
                    macro_like: attributes.has_any(&AttributeKey::MACRO_LIKE),
                    prefer: attributes.has(AttributeKey::Prefer),
                    avoid: attributes.has(AttributeKey::Avoid),
                    source_production,
                    source_production_text: source_production_text.as_ref(),
                    source: attributes.source(),
                    location: attributes.location(),
                    user_list: attributes.has(AttributeKey::UserList),
                    user_list_nonempty: attributes.string(AttributeKey::UserList) == Some("+"),
                    // `prec` on an ordinary production is ignored (`kk:t436-nontoken-prec`).
                    precedence: attributes.token_precedence(),
                    shares_literals: false,
                    hook: attributes.string(AttributeKey::Hook),
                    program_text: is_program_syntax(sentence),
                },
                &lexical,
            )?;
        }
        grammar.add_parametric_productions(
            concretization,
            &lexical,
            source_links.catalog,
            is_program_syntax,
        )?;
        grammar.initialize_user_lists()?;
        let original_productions = grammar.productions.len();
        for production in 0..original_productions {
            grammar.add_record_productions(production)?;
        }
        grammar.identify_productive_unary_cycles();
        measure::bump(Counter::ParserGrammarBuilds);
        Ok(grammar)
    }
}

impl Grammar {
    /// Let every argument position of sort `S` also recognize `rule_sorts[S]`, the rule
    /// scaffolding sort that derives `S`, `S #as V`, and a rewrite between two of those.
    ///
    /// A rewrite `L => R` whose sides have sort `S` stands for a term of sort `S` in a rule
    /// pattern, so it is admissible wherever an `S` is, and it lowers to the same untyped
    /// `#KRewrite` at any depth. The widened position only changes what the recognizer predicts;
    /// the declared item sort stays in `items` for inference, priorities, and list completion.
    ///
    /// Positions are left unchanged where widening would add a second derivation of the same
    /// rewrite or would change a production that is not a monomorphic constructor:
    /// - an unlabeled single-nonterminal production (a subsort or chain), because the rewrite is
    ///   already admitted at the result sort, whose `#Rule` sort is predicted there;
    /// - the productions of the `scaffolding` sorts (the `#Rule` sorts and the rewrite-side sorts
    ///   below them), so the operands of `=>` and `#as` stay plain `S` and a rewrite cannot be
    ///   the direct operand of another rewrite or of an `#as`;
    /// - the rule structure (`#RuleBody`, `#RuleContent`): the body is already a `#Rule` position
    ///   and side conditions are not patterns;
    /// - token productions and concretized parametric productions.
    ///
    /// Generated record-field productions are widened like their source production, so a named
    /// field `name: S` admits the same rewrites as the positional argument.
    #[cfg(not(feature = "z3-inference"))]
    pub(in crate::inner) fn admit_rewrites_in_argument_positions(
        &mut self,
        rule_sorts: &BTreeMap<Sort, Sort>,
        scaffolding: &BTreeSet<Sort>,
    ) {
        let rule_sort_ids = rule_sorts
            .iter()
            .filter_map(|(sort, rule_sort)| Some((self.sort_id(sort)?, self.sort_id(rule_sort)?)))
            .collect::<BTreeMap<_, _>>();
        let scaffolding = scaffolding
            .iter()
            .filter_map(|sort| self.sort_id(sort))
            .collect::<BTreeSet<_>>();
        let mut changed = false;
        for production in &mut self.productions {
            let unary_chain = production.label.is_none()
                && !production.bracket
                && matches!(production.items.as_slice(), [Item::NonTerminal(_)]);
            if unary_chain
                || production.token
                || production.parametric_origin.is_some()
                || scaffolding.contains(&production.result_id)
                || production.result.is_frontend(FrontendSort::RuleBody)
                || production.result.is_frontend(FrontendSort::RuleContent)
            {
                continue;
            }
            for sort_id in production.item_sort_ids.iter_mut().flatten() {
                if let Some(rule_sort_id) = rule_sort_ids.get(sort_id) {
                    *sort_id = *rule_sort_id;
                    changed = true;
                }
            }
        }
        if changed {
            self.invalidate_prediction_analysis();
        }
    }

    /// Add `result ::= items` where every operand declared `declared` is recognized as
    /// `recognized`, a scaffolding sort that derives `declared` and further patterns of it.
    ///
    /// As at a widened argument position, the declared sort stays in `items` for inference,
    /// priorities, and list completion; only what the recognizer predicts at the operand changes.
    #[cfg(not(feature = "z3-inference"))]
    pub(in crate::inner) fn add_with_recognized_operands(
        &mut self,
        result: Sort,
        items: Vec<ProductionItem>,
        label: Option<Label>,
        declared: &Sort,
        recognized: &Sort,
    ) -> Result<(), ParseError> {
        self.add_production(result, &items, label, false, false)?;
        let recognized = self.intern_sort(recognized);
        let production = self
            .productions
            .last_mut()
            .expect("add_production pushed a production");
        for (item, sort_id) in production.items.iter().zip(&mut production.item_sort_ids) {
            if matches!(item, Item::NonTerminal(sort) if sort == declared) {
                *sort_id = Some(recognized);
            }
        }
        self.invalidate_prediction_analysis();
        Ok(())
    }

    pub(crate) fn add(
        &mut self,
        result: Sort,
        items: Vec<ProductionItem>,
        label: Option<Label>,
        token: bool,
        transparent: bool,
    ) -> Result<(), ParseError> {
        self.add_production(result, &items, label, token, transparent)
    }

    pub(crate) fn add_with_source_text(
        &mut self,
        result: Sort,
        items: Vec<ProductionItem>,
        label: Option<Label>,
        token: bool,
        transparent: bool,
        source_production_text: &str,
    ) -> Result<(), ParseError> {
        let source_production_text = ProductionText::rendered(source_production_text.to_owned());
        self.add_production_with_lexical(
            result,
            &items,
            label,
            ProductionOptions {
                token,
                transparent,
                source_production_text: Some(&source_production_text),
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    pub(crate) fn add_token_with_precedence(
        &mut self,
        result: Sort,
        item: ProductionItem,
        precedence: &str,
    ) -> Result<(), ParseError> {
        self.invalidate_prediction_analysis();
        if self.has_equivalent_production(&result, std::slice::from_ref(&item), true) {
            let compiled = compile_item(&item, &BTreeMap::new())?;
            let lexeme = self.scanner.register(
                &compiled,
                Some(precedence),
                &DeclarationSite {
                    source: None,
                    location: None,
                    production: ProductionText::rendered(render_added_production(
                        &result,
                        std::slice::from_ref(&item),
                        true,
                        Some(precedence),
                    )),
                    token: true,
                    sort: result.clone(),
                },
            )?;
            // The production is already in the grammar only when one with its items reads its
            // lexeme at this precedence. The same regex at another precedence is another lexeme
            // (`LexemeIdentity`), which this production must accept, or no production would.
            if self.productions.iter().any(|production| {
                production.result == result
                    && production.token
                    && production.declared_items == std::slice::from_ref(&item)
                    && production.item_lexeme_ids == [lexeme]
            }) {
                return Ok(());
            }
        }
        self.add_production_with_lexical(
            result,
            &[item],
            None,
            ProductionOptions {
                token: true,
                precedence: Some(precedence),
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    /// [`Self::add_token_with_precedence`] for a lexeme of K's own rule syntax (a variable, a
    /// label, a string, a cell name), which wins over a definition's lexeme at equal length and
    /// precedence (`Scanner::mark_kernel`).
    pub(crate) fn add_kernel_token(
        &mut self,
        result: Sort,
        item: ProductionItem,
        precedence: &str,
    ) -> Result<(), ParseError> {
        let compiled = compile_item(&item, &BTreeMap::new())?;
        self.add_token_with_precedence(result, item, precedence)?;
        self.scanner.mark_kernel(&compiled, Some(precedence))
    }

    pub(crate) fn add_token_subsort(
        &mut self,
        result: impl Into<String>,
        child: impl Into<String>,
    ) -> Result<(), ParseError> {
        let result = Sort::new(result);
        let item = ProductionItem::NonTerminal {
            sort: Sort::new(child),
            name: None,
        };
        if self.has_equivalent_production(&result, std::slice::from_ref(&item), true) {
            return Ok(());
        }
        self.add_production_with_lexical(
            result,
            &[item],
            None,
            ProductionOptions {
                token: true,
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    pub(crate) fn has_equivalent_production(
        &self,
        result: &Sort,
        items: &[ProductionItem],
        token: bool,
    ) -> bool {
        self.productions.iter().any(|production| {
            &production.result == result
                && production.declared_items == items
                && production.token == token
        })
    }

    /// The first two productions, in grammar order, with the same result, items, label and token
    /// kind, and so the same texts and the same terms: their indices and what they share.
    #[cfg(test)]
    pub(crate) fn first_repeated_production(&self) -> Option<(usize, usize, String)> {
        let mut seen = BTreeMap::new();
        self.productions
            .iter()
            .enumerate()
            .find_map(|(index, production)| {
                let key = format!(
                    "{:?} {:?} {:?} {}",
                    production.result,
                    production.label,
                    production.declared_items,
                    production.token
                );
                seen.insert(key.clone(), index)
                    .map(|first| (first, index, key))
            })
    }

    #[cfg(test)]
    pub(crate) fn equivalent_production_count(
        &self,
        result: &Sort,
        items: &[ProductionItem],
        token: bool,
    ) -> usize {
        self.productions
            .iter()
            .filter(|production| {
                &production.result == result
                    && production.declared_items == items
                    && production.token == token
            })
            .count()
    }

    /// Whether some production of the grammar declares the terminal `terminal` among its items.
    #[cfg(test)]
    pub(crate) fn has_production_with_terminal(&self, terminal: &str) -> bool {
        self.productions.iter().any(|production| {
            production
                .declared_items
                .iter()
                .any(|item| matches!(item, ProductionItem::Terminal(text) if text == terminal))
        })
    }

    #[cfg(test)]
    pub(in crate::inner) fn scanner(&self) -> &Scanner {
        &self.scanner
    }

    pub(crate) fn add_bracket(
        &mut self,
        result: Sort,
        items: Vec<ProductionItem>,
        source_attributes: Option<&Attributes>,
    ) -> Result<(), ParseError> {
        // Parametric source brackets have already been instantiated in this grammar.
        // Preserve their parse label and applyPriority contract: an untagged fallback
        // with the same syntax would keep alternatives that the source bracket rejects.
        if self.productions_for(&result).any(|index| {
            let production = &self.productions[index];
            production.bracket && production.declared_items == items
        }) {
            return Ok(());
        }
        let bracket_label = source_attributes
            .and_then(|attributes| attributes.label(AttributeKey::BracketLabel))
            .map_or_else(|| format!("#bracket:{result}"), |label| label.name);
        self.add_production_with_lexical(
            result,
            &items,
            None,
            ProductionOptions {
                transparent: true,
                bracket: true,
                bracket_label: Some(bracket_label),
                apply_priority: source_attributes
                    .and_then(|attributes| attributes.string(AttributeKey::ApplyPriority)),
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    /// A bracket production `items` for `result` that is grouping only: it is `avoid`, so where
    /// another well-sorted reading of the same text exists, prefer/avoid filtering keeps that one.
    ///
    /// Like [`Self::add_bracket`], it adds nothing when `result` already has a bracket with the
    /// same items, so a source bracket (such as a parametric one instantiated at `result`) keeps
    /// its own label and reading.
    pub(crate) fn add_avoided_bracket(
        &mut self,
        result: Sort,
        items: Vec<ProductionItem>,
    ) -> Result<(), ParseError> {
        if self.productions_for(&result).any(|index| {
            let production = &self.productions[index];
            production.bracket && production.declared_items == items
        }) {
            return Ok(());
        }
        let bracket_label = format!("#bracket:{result}");
        self.add_production_with_lexical(
            result,
            &items,
            None,
            ProductionOptions {
                transparent: true,
                bracket: true,
                bracket_label: Some(bracket_label),
                avoid: true,
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    pub(crate) fn add_left_associative(&mut self, label: impl Into<String>) {
        let label = label.into();
        self.associativities.left.insert((label.clone(), label));
        self.relation_index = std::sync::OnceLock::new();
    }

    #[cfg(test)]
    pub(crate) fn add_right_associative(&mut self, label: impl Into<String>) {
        let label = label.into();
        self.associativities.right.insert((label.clone(), label));
        self.relation_index = std::sync::OnceLock::new();
    }

    /// Add the token production `result ::= "t" [token]` for every terminal `t` of the grammar's
    /// productions that satisfies `predicate` (the configuration grammar's `#CellName` reading of
    /// a terminal, so that a cell whose name is also a keyword of the module can be written).
    ///
    /// These productions are krust's construction, not the text's, and declare nothing about
    /// precedence: each reads its terminal through the lexeme the productions that write it
    /// registered ([`Scanner::register_shared`]), at whatever precedence they gave it. A literal
    /// the text gives one precedence (`syntax Kw ::= "abc" [token, prec(1)]`) keeps that one
    /// precedence, and is not met by a second, krust's default, that no text wrote.
    pub(in crate::inner) fn add_matching_terminal_tokens(
        &mut self,
        result: Sort,
        predicate: impl Fn(&str) -> bool,
    ) -> Result<(), ParseError> {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "Item is not a sentence kind; only the listed variants are special here"
        )]
        let terminals = self
            .productions
            .iter()
            .flat_map(|production| &production.items)
            .filter_map(|item| match item {
                Item::Terminal(value) if predicate(value) => Some(value.clone()),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        for terminal in terminals {
            self.add_terminal_token_reading(result.clone(), terminal)?;
        }
        Ok(())
    }

    /// Add the token production `result ::= "terminal" [token]`, krust's construction that only
    /// reads a literal the text's productions write (a `#CellName` or a `KLabel` reading of a
    /// terminal): it declares no precedence, shares the lexeme they registered
    /// ([`Scanner::register_shared`]), writes no token in the order among literals of one text,
    /// and so is tied with none of theirs, and takes the token whichever production's it is
    /// ([`Scanner::admits`]).
    pub(crate) fn add_terminal_token_reading(
        &mut self,
        result: Sort,
        terminal: String,
    ) -> Result<(), ParseError> {
        self.add_production_with_lexical(
            result,
            &[ProductionItem::Terminal(terminal)],
            None,
            ProductionOptions {
                token: true,
                shares_literals: true,
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    pub(super) fn identify_productive_unary_cycles(&mut self) {
        let edges = self
            .productions
            .iter()
            .filter_map(|production| match production.items.as_slice() {
                [Item::NonTerminal(child)] => Some((production.result.clone(), child.clone())),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        self.productive_unary_cycles = self
            .productions
            .iter()
            .enumerate()
            .filter_map(|(index, production)| {
                let [Item::NonTerminal(child)] = production.items.as_slice() else {
                    return None;
                };
                (production.label.is_some()
                    && !production.transparent
                    && unary_reachable(child, &production.result, &edges))
                .then_some(index)
            })
            .collect();
    }

    /// Render the unary cycle selected by the existing completion check. Every edge in the
    /// witness is a single-nonterminal production, so none matches an empty sibling item.
    pub(super) fn productive_unary_cycle_error(
        &self,
        production: usize,
        input: &str,
        origin: usize,
        end: usize,
        provenance: ParseProvenance,
    ) -> ParseError {
        let first = &self.productions[production];
        let [Item::NonTerminal(child)] = first.items.as_slice() else {
            unreachable!("a productive unary cycle starts with a unary production");
        };
        let mut pending = VecDeque::from([child.clone()]);
        let mut visited = BTreeSet::from([child.clone()]);
        let mut parents = BTreeMap::new();
        while let Some(sort) = pending.pop_front() {
            if sort == first.result {
                break;
            }
            for (index, candidate) in self.productions.iter().enumerate() {
                let [Item::NonTerminal(next)] = candidate.items.as_slice() else {
                    continue;
                };
                if candidate.result == sort && visited.insert(next.clone()) {
                    parents.insert(next.clone(), (sort.clone(), index));
                    pending.push_back(next.clone());
                }
            }
        }
        let mut path = Vec::new();
        let mut sort = first.result.clone();
        while sort != *child {
            let (previous, index) = parents
                .get(&sort)
                .expect("the flagged unary production has a path back to its result");
            path.push(*index);
            sort = previous.clone();
        }
        path.reverse();
        let productions = std::iter::once(production)
            .chain(path)
            .map(|index| render_parsing_production(&self.productions[index]))
            .collect();
        ParseError::CyclicDerivation(Box::new(CyclicDerivation {
            sort: first.result.clone(),
            text: input[origin..end].to_owned(),
            productions,
            empty: Vec::new(),
            span: Some(TermSpan {
                source: provenance.source,
                start: provenance.base_offset + origin,
                end: provenance.base_offset + end,
            }),
        }))
    }

    fn add_production(
        &mut self,
        result: Sort,
        items: &[ProductionItem],
        label: Option<Label>,
        token: bool,
        transparent: bool,
    ) -> Result<(), ParseError> {
        self.add_production_with_lexical(
            result,
            items,
            label,
            ProductionOptions {
                token,
                transparent,
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
        )
    }

    /// Register and return the recognition placeholder of the parametric head `head`, in the
    /// role the definition gives its spelling.
    ///
    /// Registration must precede every production: a unary production added before it would be
    /// judged without the placeholder and could put a scaffolding pair into a subsort relation.
    pub(super) fn placeholder_sort(&mut self, head: &SortHead, role: Placeholder) -> Sort {
        debug_assert!(
            self.productions.is_empty(),
            "placeholder of {head:?} registered after a production was added"
        );
        let placeholder = placeholder_of(head);
        self.placeholders.insert(placeholder.clone(), role);
        placeholder
    }

    /// Whether a unary production between `child` and `result` touches a scaffolding placeholder.
    ///
    /// A scaffolding placeholder denotes no set of terms, so no unary production touching it
    /// states an inclusion between sorts, whoever adds it. A placeholder spelling that the
    /// definition also declares as an instance is a defined sort: its unary productions state
    /// inclusions like those of any defined sort, and only the bridges added by
    /// `add_recognition_bridge` are kept out of the relations.
    fn touches_scaffolding(&self, child: &Sort, result: &Sort) -> bool {
        [child, result]
            .into_iter()
            .any(|sort| self.placeholders.get(sort) == Some(&Placeholder::Scaffolding))
    }

    /// The parametric sorts a term of this grammar can have: every result sort and declared
    /// nonterminal item sort of a production that has parameters and is not a scaffolding
    /// placeholder.
    ///
    /// On a grammar that satisfies the G1 check these are the view's declared instances, plus a
    /// placeholder spelling the definition declares (`Placeholder::DeclaredInstance`). A
    /// scaffolding placeholder denotes no set of terms, so it is left out. The sorts a position
    /// is only recognized at (`Production::item_sort_ids`) are not read: they describe what the
    /// recognizer accepts, not what a term is.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Item is not a sentence kind; only the listed variants are special here"
    )]
    pub(super) fn parametric_values(&self) -> BTreeSet<&Sort> {
        self.productions
            .iter()
            .flat_map(|production| {
                std::iter::once(&production.result).chain(production.items.iter().filter_map(
                    |item| match item {
                        Item::NonTerminal(sort) => Some(sort),
                        _ => None,
                    },
                ))
            })
            .filter(|sort| {
                !sort.parameters.is_empty()
                    && self.placeholders.get(*sort) != Some(&Placeholder::Scaffolding)
            })
            .collect()
    }

    /// Record `lesser <= greater` for sort inference alone, with no production: a variable at a
    /// position of sort `greater` may be inferred at `lesser`, and no other term of sort `lesser`
    /// is recognized there.
    pub(in crate::inner) fn add_inference_subsort(&mut self, lesser: &Sort, greater: &Sort) {
        self.insert_subsort_pair(lesser, greater, SubsortRelation::Semantic);
    }

    fn insert_subsort_pair(&mut self, lesser: &Sort, greater: &Sort, relation: SubsortRelation) {
        debug_assert!(
            !self.touches_scaffolding(lesser, greater),
            "subsort pair ({lesser}, {greater}) has a scaffolding placeholder side"
        );
        let relations = match relation {
            SubsortRelation::Semantic => &mut self.subsort_relations,
            SubsortRelation::Syntactic => &mut self.syntactic_subsort_relations,
        };
        relations.insert((lesser.clone(), greater.clone()));
    }

    /// Add the recognition bridge `placeholder ::= instance`, by which a slot whose parameter has
    /// no parse-time value recognizes a declared instance at the registered `placeholder`.
    ///
    /// The bridge states no inclusion: `MInt{64}` and `MInt{K}` are instances of `MInt` at two
    /// different parameters, so they are different sorts, and `MInt{64} <= MInt{K}` in a relation
    /// would let inference choose `K` for a parameter constrained by that slot instead of the
    /// width its token or cast anchors. The bridge is therefore added without its pairs even when
    /// the definition declares the placeholder spelling, while the definition's own unary
    /// productions, including one with the same shape, keep theirs.
    pub(super) fn add_recognition_bridge(
        &mut self,
        placeholder: Sort,
        instance: Sort,
    ) -> Result<(), ParseError> {
        debug_assert!(
            self.placeholders.contains_key(&placeholder),
            "recognition bridge into the unregistered sort {placeholder}"
        );
        self.add_production_of(
            placeholder,
            &[ProductionItem::NonTerminal {
                sort: instance,
                name: None,
            }],
            None,
            // The bridge only lets a slot recognize a declared instance, so it writes nothing of
            // its own: the text under it is the instance's, and whether that is program text is
            // decided by the instance's productions.
            ProductionOptions {
                program_text: true,
                ..ProductionOptions::default()
            },
            &BTreeMap::new(),
            UnaryProduction::RecognitionBridge,
        )
    }

    pub(super) fn add_production_with_lexical(
        &mut self,
        result: Sort,
        items: &[ProductionItem],
        label: Option<Label>,
        options: ProductionOptions<'_>,
        lexical: &BTreeMap<String, KRegex>,
    ) -> Result<(), ParseError> {
        self.add_production_of(
            result,
            items,
            label,
            options,
            lexical,
            UnaryProduction::Inclusion,
        )
    }

    fn add_production_of(
        &mut self,
        result: Sort,
        items: &[ProductionItem],
        label: Option<Label>,
        options: ProductionOptions<'_>,
        lexical: &BTreeMap<String, KRegex>,
        unary: UnaryProduction,
    ) -> Result<(), ParseError> {
        // Registration of an earlier item can survive a later compile/attribute failure.
        self.invalidate_prediction_analysis();
        let declared_items = items
            .iter()
            .filter(|item| !matches!(item, ProductionItem::Terminal(value) if value.is_empty()))
            .cloned()
            .collect();
        let field_names = items
            .iter()
            .filter_map(|item| match item {
                ProductionItem::NonTerminal { name, .. } => Some(name.clone()),
                ProductionItem::RegexTerminal { .. } | ProductionItem::Terminal(_) => None,
            })
            .collect();
        let declaration = DeclarationSite {
            source: options.source.map(str::to_owned),
            location: options.location,
            production: options.source_production_text.cloned().unwrap_or_else(|| {
                ProductionText::rendered(render_added_production(
                    &result,
                    items,
                    options.token,
                    options.precedence,
                ))
            }),
            token: options.token,
            sort: result.clone(),
        };
        debug_assert!(
            !(options.shares_literals && options.precedence.is_some()),
            "a production that shares its literals' lexemes declares no precedence"
        );
        let mut compiled_items = Vec::new();
        let mut item_lexeme_ids = Vec::new();
        for item in items
            .iter()
            .filter(|item| !matches!(item, ProductionItem::Terminal(value) if value.is_empty()))
        {
            let item = compile_item(item, lexical)?;
            item_lexeme_ids.push(if options.shares_literals {
                self.scanner.register_shared(&item, &declaration)?
            } else {
                self.scanner
                    .register(&item, options.precedence, &declaration)?
            });
            compiled_items.push(item);
        }
        let items = compiled_items;
        let index = self.productions.len();
        let result_id = self.intern_sort(&result);
        let item_sort_ids = items
            .iter()
            .map(|item| match item {
                Item::NonTerminal(sort) => Some(self.intern_sort(sort)),
                Item::Terminal(_) | Item::Regex { .. } => None,
            })
            .collect::<Vec<_>>();
        // A production with one nonterminal and no terminal is a syntactic subsort whether or
        // not it is labelled: it puts a phrase of its nonterminal's sort where its result sort
        // is expected, which priority filtering looks through. Only an unlabelled one is a
        // semantic subsort; a labelled one is a constructor whose argument values are not
        // values of its result sort.
        let syntactic_subsort =
            !options.bracket && matches!(items.as_slice(), [Item::NonTerminal(_)]);
        let nonterminals = items
            .iter()
            .filter(|item| matches!(item, Item::NonTerminal(_)))
            .count();
        let first_nonterminal = matches!(items.first(), Some(Item::NonTerminal(_)));
        let last_nonterminal = matches!(items.last(), Some(Item::NonTerminal(_)));
        let parse_label = label
            .as_ref()
            .map(|label| label.name.clone())
            .or_else(|| options.bracket_label.clone())
            .or_else(|| {
                options
                    .bracket
                    .then(|| format!("#bracket:{result}:{index}"))
            });
        let apply_priority = options
            .apply_priority
            .map(parse_apply_priority)
            .transpose()?;
        // A recognition bridge, or any unary production touching a scaffolding placeholder, only
        // widens what the recognizer accepts, so it states no inclusion between sorts. Such a pair
        // in the semantic relation would let inference choose `K` for a parameter constrained by a
        // placeholder slot, and in the syntactic relation would let bracket-overload selection
        // rank productions through a recognition step.
        if let [Item::NonTerminal(child)] = items.as_slice()
            && unary == UnaryProduction::Inclusion
            && !self.touches_scaffolding(child, &result)
        {
            if label.is_none() && syntactic_subsort {
                self.insert_subsort_pair(child, &result, SubsortRelation::Semantic);
            }
            if !options.bracket {
                self.insert_subsort_pair(child, &result, SubsortRelation::Syntactic);
            }
        }
        // The relation index numbers each production's label and holds its associativity edges.
        self.relation_index = std::sync::OnceLock::new();
        self.productions.push(Production {
            result: result.clone(),
            result_id,
            declared_items,
            items,
            item_sort_ids,
            item_lexeme_ids,
            literal_order: (!options.shares_literals)
                .then(|| literal_order(options.token, options.precedence)),
            label,
            token: options.token,
            transparent: options.transparent,
            bracket: options.bracket,
            syntactic_subsort,
            nonterminals,
            first_nonterminal,
            last_nonterminal,
            parse_label,
            apply_priority,
            function: options.function,
            macro_like: options.macro_like,
            prefer: options.prefer,
            avoid: options.avoid,
            source_production: options.source_production,
            source_production_text: options.source_production_text.cloned(),
            user_list: options.user_list,
            user_list_nonempty: options.user_list_nonempty,
            field_names,
            record: None,
            parametric_origin: None,
            term_production: None,
            hook: options.hook.map(str::to_owned),
            program_text: options.program_text,
        });
        self.by_result[result_id].push(index);
        Ok(())
    }
}

struct SourceLinks<'c, 'a> {
    catalog: &'c ProductionCatalog<'a>,
    /// Sentences rewritten by the program grammar, paired with the source
    /// production they were derived from.
    erased: Vec<(Sentence, ProductionIdentity)>,
}

impl<'c, 'a> SourceLinks<'c, 'a> {
    fn catalog(catalog: &'c ProductionCatalog<'a>) -> Self {
        Self {
            catalog,
            erased: Vec::new(),
        }
    }

    fn resolve(&self, sentence: &Sentence) -> Option<ProductionIdentity> {
        self.erased
            .iter()
            .find_map(|(erased, source)| (erased == sentence).then_some(*source))
            .or_else(|| catalog_production(self.catalog, sentence))
    }
}

/// The syntax of the field projections a parsing module's text may apply, rules and programs
/// alike: one function production `Field ::= name "(" Sort ")"` labelled
/// `project:<klabel>:<name>` per named nonterminal of a field projection source
/// ([`FieldProjectionSource::of`], the witness the kompile pass that declares the projections
/// also reads, and whose [`FieldProjectionSource::projection_production`] builds both), unless
/// the module already defines one of those labels itself. The projection rules are the kompile
/// pass's; a parsing grammar needs only the syntax.
pub(in crate::inner) fn named_projection_productions<'a>(
    sentences: impl IntoIterator<Item = &'a Sentence>,
) -> Vec<Sentence> {
    let mut attributes = Attributes::default();
    attributes.mark(AttributeKey::GeneratedRuleSyntax);
    field_projection_productions(sentences, &attributes)
}

/// The field projection productions of [`named_projection_productions`], each with `attributes`
/// (and `function`, which [`FieldProjectionSource::projection_production`] marks).
pub(in crate::inner) fn field_projection_productions<'a>(
    sentences: impl IntoIterator<Item = &'a Sentence>,
    attributes: &Attributes,
) -> Vec<Sentence> {
    let sentences = sentences.into_iter().collect::<Vec<_>>();
    let defined = sentences
        .iter()
        .filter_map(|sentence| match sentence {
            Sentence::Production {
                label: Some(label), ..
            } => Some(label.name.as_str()),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        })
        .collect::<HashSet<_>>();
    let mut generated = Vec::new();
    for sentence in &sentences {
        let Some(source) = FieldProjectionSource::of(sentence) else {
            continue;
        };
        let fields = source
            .nonterminals()
            .filter_map(|(sort, name)| Some((sort, name?)))
            .collect::<Vec<_>>();
        if fields.iter().any(|(_, name)| {
            defined.contains(
                Label::field_projection(&source.label().name, name)
                    .name
                    .as_str(),
            )
        }) {
            continue;
        }
        for (field_sort, name) in fields {
            generated.push(source.projection_production(field_sort, name, attributes.clone()));
        }
    }
    generated
}

pub(super) fn catalog_production(
    catalog: &ProductionCatalog<'_>,
    sentence: &Sentence,
) -> Option<ProductionIdentity> {
    if matches!(sentence, Sentence::Production { attributes, .. } if attributes.has(AttributeKey::GeneratedRuleSyntax))
    {
        return None;
    }
    catalog
        .find_equivalent(sentence)
        .map(|production| catalog.identity(production))
}

/// A production's diagnostic text, `syntax {P} S ::= items [attributes]`, rendered on first read.
///
/// Rendering the attribute list materializes and prints a generated production's origin
/// receipt, which can be tens of kilobytes of JSON, and a grammar build would do so for every
/// production in scope; only diagnostics read the text, so the grammar keeps the sentence and
/// renders it once when one does. The rendered text is exactly `render_production`'s.
#[derive(Clone, Debug)]
pub(super) struct ProductionText(Arc<LazyProductionText>);

#[derive(Debug)]
struct LazyProductionText {
    sentence: Option<Sentence>,
    text: OnceLock<String>,
}

impl ProductionText {
    /// The text of a production sentence; `None` for any other sentence.
    pub(super) fn of(sentence: &Sentence) -> Option<Self> {
        matches!(sentence, Sentence::Production { .. }).then(|| {
            Self(Arc::new(LazyProductionText {
                sentence: Some(sentence.clone()),
                text: OnceLock::new(),
            }))
        })
    }

    /// A text already rendered by the caller.
    pub(super) fn rendered(text: String) -> Self {
        Self(Arc::new(LazyProductionText {
            sentence: None,
            text: OnceLock::from(text),
        }))
    }

    pub(super) fn as_str(&self) -> &str {
        self.0.text.get_or_init(|| {
            let sentence = self
                .0
                .sentence
                .as_ref()
                .expect("an unrendered production text keeps its sentence");
            render_production(sentence).expect("a production sentence has a text")
        })
    }
}

pub(super) fn render_production(sentence: &Sentence) -> Option<String> {
    let Sentence::Production {
        parameters,
        sort,
        items,
        attributes,
        ..
    } = sentence
    else {
        return None;
    };
    let parameters = if parameters.is_empty() {
        String::new()
    } else {
        format!(
            "{{{}}} ",
            parameters
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let items = items
        .iter()
        .map(render_production_item)
        .collect::<Vec<_>>()
        .join(" ");
    // Production text is built for every production of every grammar; the shared origin receipt
    // is printed from its cached text, so its JSON tree is neither kept on the definition for
    // the rest of the compile nor rebuilt per production.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "TransientWireValue and serde_json::Value are not sentence kinds; only the listed variants are special here"
    )]
    let attributes = attributes
        .transient_wire_entries()
        .filter(|(key, _)| {
            !matches!(
                AttributeKey::from_name(key),
                Some(
                    AttributeKey::Source
                        | AttributeKey::Location
                        | AttributeKey::SourceId
                        | AttributeKey::SentenceStartOffset
                        | AttributeKey::SentenceEndOffset
                        | AttributeKey::InputAddresses
                )
            )
        })
        .map(|(key, value)| match value {
            // A record-backed receipt renders to a JSON object, whose compact text is what the
            // structured-value arm below prints; a receipt loaded from a stored value may hold any
            // JSON value and goes through that match like every other entry.
            TransientWireValue::Origin(origin) if origin.record().is_some() => {
                format!("{key}({})", origin.text())
            }
            value => match value.get().as_ref() {
                serde_json::Value::String(value) if value.is_empty() => key.to_owned(),
                serde_json::Value::Null => key.to_owned(),
                serde_json::Value::String(value) => format!("{key}({value})"),
                value => format!("{key}({value})"),
            },
        })
        .collect::<Vec<_>>();
    let attributes = if attributes.is_empty() {
        String::new()
    } else {
        format!(" [{}]", attributes.join(", "))
    };
    Some(format!("syntax {parameters}{sort} ::= {items}{attributes}"))
}

pub(super) fn render_added_production(
    result: &Sort,
    items: &[ProductionItem],
    token: bool,
    precedence: Option<&str>,
) -> String {
    let items = items
        .iter()
        .map(render_production_item)
        .collect::<Vec<_>>()
        .join(" ");
    let mut attributes = Vec::new();
    if token {
        attributes.push(AttributeKey::Token.as_str().to_owned());
    }
    if let Some(precedence) = precedence {
        attributes.push(format!("prec({precedence})"));
    }
    let attributes = if attributes.is_empty() {
        String::new()
    } else {
        format!(" [{}]", attributes.join(", "))
    };
    format!("syntax {result} ::= {items}{attributes}")
}

pub(super) fn render_parsing_production(production: &Production) -> String {
    production.source_production_text.as_ref().map_or_else(
        || {
            render_added_production(
                &production.result,
                &production.declared_items,
                production.token,
                None,
            )
        },
        |text| text.as_str().to_owned(),
    )
}

/// The recognition placeholder `H{K}` of the parametric head `H`: the sort a slot of head `H` is
/// recognized at when its parameter has no parse-time value, reached from every declared instance
/// of `H` by a recognition bridge. The one spelling shared by the grammar's registration
/// (`Grammar::placeholder_sort`) and the concretization plan's bridges.
///
/// The spelling has one `K` whatever the arity of `H`, so heads that share a name share the
/// placeholder. The sort checks admit `MInt` with one argument only, so for a loaded definition
/// the one-`K` spelling is the placeholder of the only parametric head. A construction that
/// bypasses the checks may bring a head of another arity: a slot of that head whose parameters
/// have no parse-time value is written with one `K` per argument, which is not this spelling, so
/// it is recognized at no placeholder, and the generated-grammar sort check (G1) reports such a
/// slot of a generated production in debug builds.
pub(super) fn placeholder_of(head: &SortHead) -> Sort {
    Sort::with_parameters(head.as_str(), vec![Sort::new(BuiltinSort::K.k_name())])
}

/// The role a definition gives the spelling of a recognition placeholder `H{K}`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Placeholder {
    /// No visible sentence declares `H{K}`: parser scaffolding that denotes no set of terms.
    Scaffolding,
    /// A visible sentence declares the spelling `H{K}`: a defined sort that is also the target of
    /// the recognition bridges from the instances of `H`.
    DeclaredInstance,
}

/// Whether a unary production states an inclusion between its sorts.
#[derive(Clone, Copy, Eq, PartialEq)]
enum UnaryProduction {
    /// A production of the definition or generated from it: it states `child <= result` unless
    /// it touches a scaffolding placeholder.
    Inclusion,
    /// A recognition bridge (`Grammar::add_recognition_bridge`): it states no inclusion.
    RecognitionBridge,
}

/// Which of a grammar's two subsort relations a unary production contributes to.
#[derive(Clone, Copy)]
enum SubsortRelation {
    /// Unlabeled, non-bracket unary productions: read by sort inference.
    Semantic,
    /// Every non-bracket unary production, labeled or not: read by bracket-overload selection.
    Syntactic,
}

/// Whether a sentence of the module's own syntax is syntax a program writes: a production, except
/// a cell, which is configuration structure, and a user list's written terminator (`.Names`), the
/// rule notation of the empty list, which a program writes as no text at all.
fn is_program_syntax_sentence(sentence: &Sentence) -> bool {
    let Sentence::Production {
        items, attributes, ..
    } = sentence
    else {
        return false;
    };
    let written_list_terminator = attributes.has(AttributeKey::UserList)
        && items
            .iter()
            .any(|item| matches!(item, ProductionItem::Terminal(value) if !value.is_empty()))
        && !items
            .iter()
            .any(|item| matches!(item, ProductionItem::NonTerminal { .. }));
    !attributes.has(AttributeKey::Cell) && !written_list_terminator
}

fn render_production_item(item: &ProductionItem) -> String {
    match item {
        ProductionItem::NonTerminal { sort, name } => name
            .as_ref()
            .map_or_else(|| sort.to_string(), |name| format!("{name}:{sort}")),
        ProductionItem::RegexTerminal { regex, .. } => {
            format!("r{}", crate::kast::string::quote(regex))
        }
        ProductionItem::Terminal(value) => crate::kast::string::quote(value),
    }
}

fn unary_reachable(start: &Sort, target: &Sort, edges: &BTreeSet<(Sort, Sort)>) -> bool {
    let mut pending = vec![start.clone()];
    let mut visited = BTreeSet::new();
    // Invariant: `visited` contains the explored unary closure and `pending` contains reachable
    // sorts whose outgoing edges have not yet been scanned.
    while let Some(sort) = pending.pop() {
        if &sort == target {
            return true;
        }
        if !visited.insert(sort.clone()) {
            continue;
        }
        pending.extend(
            edges
                .iter()
                .filter(|(from, _)| from == &sort)
                .map(|(_, to)| to.clone()),
        );
    }
    false
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use super::super::{
        DiagnosticWork, PARSE_ATTEMPTS, ParseContext, ParseProvenance, ParsedTerm, PredictionMode,
        Pruning,
    };
    use super::*;
    use crate::kast::{Term, TermMetadata};
    use crate::provenance::SourceId;

    #[test]
    fn a_registered_placeholder_never_enters_a_subsort_relation() {
        let mint_64 = Sort::with_parameters("MInt", vec![Sort::new("64")]);
        let unary = |sort: &Sort| {
            vec![ProductionItem::NonTerminal {
                sort: sort.clone(),
                name: None,
            }]
        };
        let mut grammar = Grammar::default();
        let placeholder =
            grammar.placeholder_sort(&SortHead::new("MInt", 1), Placeholder::Scaffolding);
        assert_eq!(
            placeholder,
            Sort::with_parameters("MInt", vec![Sort::new("K")])
        );

        // The bridge added the way the parametric pass added it before placeholders were
        // registered: an unlabeled, non-bracket unary production with default options.
        grammar
            .add(placeholder.clone(), unary(&mint_64), None, false, false)
            .unwrap();
        let bridge = (mint_64.clone(), placeholder.clone());
        assert!(!grammar.subsort_relations.contains(&bridge));
        assert!(!grammar.syntactic_subsort_relations.contains(&bridge));
        // The production is still there for the recognizer.
        assert!(grammar.productions.iter().any(|production| {
            production.result == placeholder
                && matches!(production.items.as_slice(), [Item::NonTerminal(child)] if child == &mint_64)
        }));

        // A placeholder child is excluded as well, labeled or not.
        let int = Sort::new("Int");
        grammar
            .add(int.clone(), unary(&placeholder), None, false, false)
            .unwrap();
        grammar
            .add(
                int.clone(),
                unary(&placeholder),
                Some(Label::new("toInt")),
                false,
                false,
            )
            .unwrap();
        let from_placeholder = (placeholder.clone(), int.clone());
        assert!(!grammar.subsort_relations.contains(&from_placeholder));
        assert!(
            !grammar
                .syntactic_subsort_relations
                .contains(&from_placeholder)
        );

        // Control: the same call between sorts that are not placeholders states the inclusion.
        grammar
            .add(int.clone(), unary(&mint_64), None, false, false)
            .unwrap();
        let control = (mint_64, int);
        assert!(grammar.subsort_relations.contains(&control));
        assert!(grammar.syntactic_subsort_relations.contains(&control));
    }

    #[test]
    fn a_declared_placeholder_spelling_drops_only_the_recognition_bridges() {
        let mint_64 = Sort::with_parameters("MInt", vec![Sort::new("64")]);
        let foo = Sort::new("Foo");
        let mint_foo_foo = Sort::with_parameters("MInt", vec![foo.clone(), foo]);
        let unary = |sort: &Sort| {
            vec![ProductionItem::NonTerminal {
                sort: sort.clone(),
                name: None,
            }]
        };
        let mut grammar = Grammar::default();
        let mint_k =
            grammar.placeholder_sort(&SortHead::new("MInt", 1), Placeholder::DeclaredInstance);

        // The bridges from the declared instances, including `MInt{K}` itself and an instance of
        // the arity-two head, whose placeholder has the same spelling.
        for instance in [&mint_64, &mint_k, &mint_foo_foo] {
            grammar
                .add_recognition_bridge(mint_k.clone(), instance.clone())
                .unwrap();
            let bridge = (instance.clone(), mint_k.clone());
            assert!(!grammar.subsort_relations.contains(&bridge), "{bridge:?}");
            assert!(
                !grammar.syntactic_subsort_relations.contains(&bridge),
                "{bridge:?}"
            );
        }

        // The declared sort's own unary productions state inclusions in both directions, and so
        // does a production of the definition with a bridge's shape: it is not a bridge.
        let kitem = Sort::new("KItem");
        let kbott = Sort::new("KBott");
        grammar
            .add(kitem.clone(), unary(&mint_k), None, false, false)
            .unwrap();
        grammar
            .add(mint_k.clone(), unary(&kbott), None, false, false)
            .unwrap();
        grammar
            .add(mint_k.clone(), unary(&mint_foo_foo), None, false, false)
            .unwrap();
        for pair in [
            (mint_k.clone(), kitem),
            (kbott, mint_k.clone()),
            (mint_foo_foo, mint_k),
        ] {
            assert!(grammar.subsort_relations.contains(&pair), "{pair:?}");
            assert!(
                grammar.syntactic_subsort_relations.contains(&pair),
                "{pair:?}"
            );
        }
    }

    #[test]
    fn a_placeholder_has_one_k_whatever_the_arity_of_its_head() {
        let k = Sort::new("K");
        assert_eq!(
            placeholder_of(&SortHead::new("MInt", 1)),
            Sort::with_parameters("MInt", vec![k.clone()])
        );
        assert_eq!(
            placeholder_of(&SortHead::new("MInt", 2)),
            Sort::with_parameters("MInt", vec![k])
        );
    }

    #[test]
    fn production_text_prints_a_stored_origin_value_like_any_attribute() {
        let text = |origin: serde_json::Value| {
            let attributes = Attributes::new(BTreeMap::from([(
                AttributeKey::Origin.as_str().to_owned(),
                origin,
            )]));
            render_production(&Sentence::Production {
                label: Some(Label::new("lbl")),
                parameters: vec![],
                sort: Sort::new("S"),
                items: vec![ProductionItem::Terminal("x".into())],
                attributes,
            })
            .expect("a production has a text")
        };
        let key = AttributeKey::Origin.as_str();
        assert_eq!(
            text(serde_json::json!("foo")),
            format!("syntax S ::= \"x\" [{key}(foo)]")
        );
        assert_eq!(
            text(serde_json::Value::Null),
            format!("syntax S ::= \"x\" [{key}]")
        );
        assert_eq!(
            text(serde_json::json!("")),
            format!("syntax S ::= \"x\" [{key}]")
        );
        assert_eq!(
            text(serde_json::json!({"pass": "p"})),
            format!("syntax S ::= \"x\" [{key}({{\"pass\":\"p\"}})]")
        );
    }

    #[test]
    fn retains_productive_cycles_after_a_viable_prefix() {
        fn nonterminal(name: &str) -> ProductionItem {
            ProductionItem::NonTerminal {
                sort: Sort::new(name),
                name: None,
            }
        }

        fn production(result: &str, items: Vec<ProductionItem>, label: &str) -> Sentence {
            Sentence::Production {
                label: Some(Label::new(label)),
                parameters: vec![],
                sort: Sort::new(result),
                items,
                attributes: Attributes::default(),
            }
        }

        fn unfiltered(grammar: &Grammar, start: &str, input: &str) -> Result<Term, ParseError> {
            grammar.parse_attempt_explained(
                &Sort::new(start),
                input,
                ParseContext {
                    is_anywhere: false,
                    provenance: ParseProvenance {
                        source: SourceId(0),
                        base_offset: 0,
                    },
                    diagnostic_provenance: false,
                    diagnostic_work: DiagnosticWork::Unlimited,
                },
                PredictionMode::Unfiltered,
                &mut Pruning::default(),
            )
        }

        let grammar = Grammar::from_sentences(&[
            production(
                "Start",
                vec![ProductionItem::Terminal("x".into()), nonterminal("Tail")],
                "start",
            ),
            production(
                "Tail",
                vec![nonterminal("Cycle"), ProductionItem::Terminal("z".into())],
                "tail",
            ),
            production(
                "Tail",
                vec![ProductionItem::Terminal("dead".into())],
                "dead",
            ),
            production("Cycle", vec![nonterminal("Cycle")], "wrap"),
            production("Cycle", vec![], "unit"),
        ])
        .unwrap();
        for input in ["x", "x y"] {
            let error = unfiltered(&grammar, "Start", input).unwrap_err();
            let ParseError::CyclicDerivation(cycle) = &error else {
                panic!("expected a cyclic derivation, got {error:?}");
            };
            assert_eq!(cycle.sort, Sort::new("Cycle"));
            assert!(cycle.text.is_empty());
            assert_eq!(cycle.productions.len(), 1);
            assert!(cycle.productions[0].contains("syntax Cycle ::= Cycle"));
            assert!(cycle.empty.is_empty());
            PARSE_ATTEMPTS.set(0);
            assert_eq!(grammar.parse(&Sort::new("Start"), input), Err(error));
            assert_eq!(PARSE_ATTEMPTS.get(), 1);
        }
    }

    #[test]
    fn external_catalog_overloads_remain_in_source_production_id_space() {
        let production = |sort: &str,
                          child: Option<&str>,
                          terminal: Option<&str>,
                          label: Option<&str>,
                          attributes: Attributes| {
            let items = child
                .map(|child| ProductionItem::NonTerminal {
                    sort: Sort::new(child),
                    name: None,
                })
                .into_iter()
                .chain(terminal.map(|terminal| ProductionItem::Terminal(terminal.into())))
                .collect();
            Sentence::Production {
                label: label.map(Label::new),
                parameters: Vec::new(),
                sort: Sort::new(sort),
                items,
                attributes,
            }
        };
        let mut cell_attributes = Attributes::default();
        cell_attributes.mark(AttributeKey::Cell);
        let sentences = vec![
            production("Cell", None, Some("<cell>"), Some("cell"), cell_attributes),
            production("Big", Some("Small"), None, None, Attributes::default()),
            production(
                "Small",
                None,
                Some("x"),
                Some("value"),
                Attributes::default(),
            ),
            production("Big", None, Some("x"), Some("value"), Attributes::default()),
        ];
        let source_catalog = ProductionCatalog::from_visible(&sentences);
        let parsing_sentences = sentences
            .iter()
            .filter(|sentence| {
                !matches!(sentence, Sentence::Production { attributes, .. }
                if attributes.has(AttributeKey::Cell))
            })
            .collect::<Vec<_>>();
        let program_syntax = parsing_sentences.len();
        let grammar = Grammar::from_rule_sentences(
            parsing_sentences,
            program_syntax,
            &source_catalog,
            SortDenotations::default(),
        )
        .unwrap();
        let source_id = |sort: &str| {
            source_catalog
                .productions()
                .find_map(|(id, sentence)| match sentence {
                    Sentence::Production {
                        label: Some(label),
                        sort: result,
                        ..
                    } if label.name == "value" && result.name == sort => Some(id),
                    _ => None,
                })
                .unwrap()
        };
        let small = source_catalog.identity(source_id("Small"));
        let big = source_catalog.identity(source_id("Big"));
        let cell = source_catalog
            .productions()
            .find_map(|(id, sentence)| match sentence {
                Sentence::Production {
                    label: Some(label), ..
                } if label.name == "cell" => Some(source_catalog.identity(id)),
                _ => None,
            })
            .unwrap();

        assert!(grammar.overloads.less_than(&small, &big));
        assert!(!grammar.overloads.contains(&cell));

        let parsed = |source| {
            let production = grammar
                .productions
                .iter()
                .position(|production| production.source_production == Some(source))
                .unwrap();
            ParsedTerm::Production {
                production,
                children: Vec::new(),
                metadata: TermMetadata::default(),
            }
        };
        let filtered =
            grammar.filter_overloads_prefer_avoid(ParsedTerm::Ambiguity(BTreeSet::from([
                parsed(small),
                parsed(big),
            ])));
        assert!(matches!(filtered, ParsedTerm::Production { production, .. }
            if grammar.productions[production].source_production == Some(small)));
    }

    /// A bracket is erased by every parser, so no term applies it: neither the rule grammar nor
    /// the kompile pass that declares field projections offers a projection through it, while
    /// the same production without `bracket` gets one in both.
    #[test]
    fn a_bracket_with_a_named_nonterminal_yields_no_field_projection_in_the_grammar_or_the_pass() {
        let paren = |bracket: bool| {
            let mut attributes = Attributes::default();
            if bracket {
                attributes.mark(AttributeKey::Bracket);
            }
            Sentence::Production {
                label: Some(Label::new("paren")),
                parameters: Vec::new(),
                sort: Sort::new("Exp"),
                items: vec![
                    ProductionItem::Terminal("(".into()),
                    ProductionItem::NonTerminal {
                        sort: Sort::new("Exp"),
                        name: Some("inner".into()),
                    },
                    ProductionItem::Terminal(")".into()),
                ],
                attributes,
            }
        };
        let field_labels = |sentences: &[Sentence]| {
            sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Production {
                        label: Some(label), ..
                    } if label.name == "project:paren:inner" => Some(label.name.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let pass = |production: Sentence| {
            let definition = crate::definition::Definition {
                main_module: "MAIN".into(),
                modules: vec![crate::definition::FlatModule {
                    name: "MAIN".into(),
                    imports: Vec::new(),
                    local_sentences: vec![Arc::new(production)],
                    attributes: Attributes::default(),
                }],
                attributes: Attributes::default(),
            };
            crate::kompile::generate_sort_projections(&definition)
                .unwrap()
                .modules[0]
                .local_sentences
                .iter()
                .map(|sentence| (**sentence).clone())
                .collect::<Vec<_>>()
        };

        let bracket = paren(true);
        assert!(field_labels(&named_projection_productions([&bracket])).is_empty());
        assert!(field_labels(&pass(bracket)).is_empty());

        // Control: without `bracket` the production is a base production and gets the
        // projection in both.
        let base = paren(false);
        assert_eq!(
            field_labels(&named_projection_productions([&base])),
            ["project:paren:inner"]
        );
        assert_eq!(field_labels(&pass(base)), ["project:paren:inner"]);
    }

    #[test]
    fn a_production_with_sort_parameters_yields_no_field_projection_in_the_grammar_or_the_pass() {
        let pick = |parameters: Vec<Sort>| Sentence::Production {
            label: Some(Label::new("pick")),
            parameters,
            sort: Sort::new("Foo"),
            items: vec![
                ProductionItem::Terminal("pick".into()),
                ProductionItem::Terminal("(".into()),
                ProductionItem::NonTerminal {
                    sort: Sort::with_parameters("MInt", vec![Sort::new("W")]),
                    name: Some("x".into()),
                },
                ProductionItem::Terminal(",".into()),
                ProductionItem::NonTerminal {
                    sort: Sort::new("Int"),
                    name: Some("y".into()),
                },
                ProductionItem::Terminal(")".into()),
            ],
            attributes: Attributes::default(),
        };
        let field_labels = |sentences: &[Sentence]| {
            sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Production {
                        label: Some(label), ..
                    } if label.name.starts_with("project:pick:") => Some(label.name.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let pass = |production: Sentence| {
            let definition = crate::definition::Definition {
                main_module: "MAIN".into(),
                modules: vec![crate::definition::FlatModule {
                    name: "MAIN".into(),
                    imports: Vec::new(),
                    local_sentences: vec![Arc::new(production)],
                    attributes: Attributes::default(),
                }],
                attributes: Attributes::default(),
            };
            crate::kompile::generate_sort_projections(&definition)
                .unwrap()
                .modules[0]
                .local_sentences
                .iter()
                .map(|sentence| (**sentence).clone())
                .collect::<Vec<_>>()
        };

        let parametric = pick(vec![Sort::new("W")]);
        assert_eq!(
            (
                field_labels(&named_projection_productions([&parametric])),
                field_labels(&pass(parametric))
            ),
            (Vec::<String>::new(), Vec::<String>::new())
        );

        // Control: without the binder the production is a source and gets both projections in
        // both.
        let closed = pick(Vec::new());
        assert_eq!(
            field_labels(&named_projection_productions([&closed])),
            ["project:pick:x", "project:pick:y"]
        );
        assert_eq!(
            field_labels(&pass(closed)),
            ["project:pick:x", "project:pick:y"]
        );
    }

    #[cfg(feature = "z3-inference")]
    fn syntax_sort(parameters: Vec<Sort>, sort: Sort) -> Sentence {
        Sentence::SyntaxSort {
            parameters,
            sort,
            attributes: Attributes::default(),
        }
    }

    #[cfg(feature = "z3-inference")]
    fn production(
        parameters: Vec<Sort>,
        sort: Sort,
        label: &str,
        arguments: Vec<ProductionItem>,
    ) -> Sentence {
        let mut items = vec![ProductionItem::Terminal(format!("{label}("))];
        for (index, argument) in arguments.into_iter().enumerate() {
            if index != 0 {
                items.push(ProductionItem::Terminal(",".into()));
            }
            items.push(argument);
        }
        items.push(ProductionItem::Terminal(")".into()));
        Sentence::Production {
            label: Some(Label::new(label)),
            parameters,
            sort,
            items,
            attributes: Attributes::default(),
        }
    }

    #[cfg(feature = "z3-inference")]
    fn nonterminal(sort: Sort) -> ProductionItem {
        ProductionItem::NonTerminal { sort, name: None }
    }

    #[cfg(feature = "z3-inference")]
    #[test]
    fn parametric_values_are_the_declared_instances_without_scaffolding() {
        // `syntax {W} Int ::= width(MInt{W})` next to the one declared instance `MInt{8}`: the
        // instance production mentions the scaffolding placeholder `MInt{K}`, which denotes no
        // set of terms, so only `MInt{8}` is a parametric sort a term can have.
        let w = Sort::new("W");
        let mint_w = Sort::with_parameters("MInt", vec![w.clone()]);
        let mint_8 = Sort::with_parameters("MInt", vec![Sort::new("8")]);
        let mint_k = Sort::with_parameters("MInt", vec![Sort::new("K")]);
        let mut sentences = vec![
            syntax_sort(Vec::new(), Sort::new("Int")),
            syntax_sort(vec![w.clone()], mint_w.clone()),
            syntax_sort(Vec::new(), mint_8.clone()),
            production(
                vec![w],
                Sort::new("Int"),
                "width",
                vec![nonterminal(mint_w)],
            ),
        ];
        let grammar = Grammar::from_sentences(&sentences).unwrap();
        assert_eq!(
            grammar.placeholders.get(&mint_k),
            Some(&Placeholder::Scaffolding)
        );
        assert_eq!(grammar.parametric_values(), BTreeSet::from([&mint_8]));

        // Declared, the placeholder spelling is a sort of the module like any other instance.
        sentences.push(syntax_sort(Vec::new(), mint_k.clone()));
        let grammar = Grammar::from_sentences(&sentences).unwrap();
        assert_eq!(
            grammar.parametric_values(),
            BTreeSet::from([&mint_8, &mint_k])
        );
    }
}
