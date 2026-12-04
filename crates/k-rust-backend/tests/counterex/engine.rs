//! A finite model finder for a KORE text's theory, and the queries that search for a model
//! falsifying a decided answer.
//!
//! The encoding is matching logic's semantics, taken literally over finite carriers. Each sort
//! `S` has a carrier of at most `bound` elements, `S.0` always present and the others switched on
//! by a Boolean each (`active`, monotone, so carriers are non-empty and symmetric models are
//! not counted twice). Each symbol instance `σ : S1 … Sk → S` is a relation: one Boolean per
//! argument tuple and result element, true where the result element is among the elements the
//! application denotes. Symbols are relations, not functions: an application may denote no
//! element or several, and only a law (written or added by a convention) says otherwise. A
//! pattern's denotation under a valuation of its element variables is a vector of Booleans over
//! its sort's carrier; quantifiers expand over the carrier, and `\equals`, `\ceil`, `\floor` and
//! `\in` are predicates (all of the result sort's carrier or none of it). An axiom holds when its
//! pattern denotes the whole carrier at every valuation of its free variables. An axiom's sort
//! parameter is read at a one-element sort, which is exact for the predicate patterns these texts
//! write at a sort parameter.
//!
//! Everything is a propositional problem; Z3 decides it under a timeout. A model found is a
//! model of the encoded sentences: a candidate counterexample to an answer, as good as the list
//! of sentences encoded ([`Theory::notes`] says what is and is not). No model up to the bound is
//! information only: a theory whose models are all infinite (a free constructor `g : Exp → Exp`
//! apart from the sort's constants, say) has no model at any bound.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast::{
    Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use z3::{Params, SatResult, Solver, ast::Bool};

pub type Res<T> = Result<T, String>;

/// The sort an axiom's sort parameter is read at: one element, so a predicate pattern there is
/// true or false.
const PARAM_SORT: &str = "#R";

/// The pick of registry row overload-uncovered-arguments (kk:t407-overload-uncovered).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverloadPick {
    /// Members' terms at arguments no more specific overload covers are apart from one another,
    /// from the sort's constructors outside every family and from the injections into the sort,
    /// and each member is injective there.
    OverloadEqual,
    /// Nothing is stated of the members' terms beyond the written sentences.
    CoveredOnly,
}

/// The readings the theory is built under.
#[derive(Clone, Copy, Debug)]
pub struct Reading {
    pub overload: OverloadPick,
    /// kk:t406-ctor-algebraic-attribute [ruling.kore] (5): assoc{}(), comm{}(), idem{}() and
    /// unit{}(e) on a binary symbol `S, S → S` add their law.
    pub attribute_laws: bool,
}

/// A decided answer whose negation is searched for.
#[derive(Clone, Debug)]
pub enum Answer {
    /// The theory has no model.
    NoModel,
    /// In every model the configurations reached from the start that no rule applies to are
    /// the elements the listed patterns denote (a pattern may carry a condition).
    Finals(Vec<Pattern>),
}

/// What a search found.
#[derive(Debug)]
pub enum Verdict {
    /// A model of the encoded theory where the queried property holds, rendered.
    Model(String),
    /// No model with every carrier at most this size.
    NoModelUpTo(usize),
    /// Z3 stopped (timeout or resource limit).
    Unknown(String),
}

impl Verdict {
    pub fn is_model(&self) -> bool {
        matches!(self, Verdict::Model(_))
    }
}

#[derive(Clone, Debug, Default)]
struct Attrs {
    constructor: bool,
    functional: bool,
    function: bool,
    injective: bool,
    sort_injection: bool,
    anywhere: bool,
    assoc: bool,
    comm: bool,
    idem: bool,
    unit: Option<String>,
    hooked: bool,
}

#[derive(Clone, Debug)]
struct Decl {
    params: Vec<String>,
    args: Vec<Sort>,
    result: Sort,
    attrs: Attrs,
}

/// A symbol instance: the symbol's name and its sort parameters.
type Key = (String, Vec<String>);

/// An overload axiom `general(…, inj{A,B}(x), …) = specific(…)`: which positions of the general
/// member's argument it covers, and through which injection.
#[derive(Clone, Debug)]
struct Cover {
    general: Key,
    positions: Vec<Option<Key>>,
}

/// A loaded text: its sorts, declarations, axioms and rewrite rules.
pub struct Text {
    sorts: Vec<String>,
    decls: BTreeMap<String, Decl>,
    axioms: Vec<(Vec<String>, Pattern, Attributes)>,
    rules: Vec<(Pattern, Pattern)>,
    subsorts: Vec<(String, String)>,
    families: Vec<BTreeSet<Key>>,
    covers: Vec<Cover>,
    written_heads: BTreeSet<String>,
}

fn attr_named<'a>(attributes: &'a Attributes, name: &str) -> Option<&'a Pattern> {
    attributes
        .0
        .iter()
        .find(|p| matches!(p, Pattern::Application { symbol, .. } if symbol.name == name))
}

fn has_attr(attributes: &Attributes, name: &str) -> bool {
    attr_named(attributes, name).is_some()
}

fn read_attrs(attributes: &Attributes, hooked: bool) -> Attrs {
    let unit = match attr_named(attributes, "unit") {
        Some(Pattern::Application { arguments, .. }) => match arguments.first() {
            Some(Pattern::Application { symbol, .. }) => Some(symbol.name.clone()),
            _ => None,
        },
        _ => None,
    };
    Attrs {
        constructor: has_attr(attributes, "constructor"),
        functional: has_attr(attributes, "functional"),
        function: has_attr(attributes, "function"),
        injective: has_attr(attributes, "injective"),
        sort_injection: has_attr(attributes, "sortInjection"),
        anywhere: has_attr(attributes, "anywhere"),
        assoc: has_attr(attributes, "assoc"),
        comm: has_attr(attributes, "comm"),
        idem: has_attr(attributes, "idem"),
        unit,
        hooked,
    }
}

fn sort_name(sort: &Sort, subst: &BTreeMap<String, String>) -> Res<String> {
    match sort {
        Sort::Variable(v) => subst
            .get(v)
            .cloned()
            .ok_or_else(|| format!("unbound sort variable {v}")),
        Sort::Application { name, arguments } if arguments.is_empty() => Ok(name.clone()),
        Sort::Application { name, .. } => Err(format!("parametric sort {name}: out of scope")),
    }
}

fn plain(name: &str) -> Sort {
    Sort::Application {
        name: name.to_string(),
        arguments: vec![],
    }
}

/// The equation an axiom states, if it is one: `l = r`, under a premise or not.
fn equation_of(pattern: &Pattern) -> Option<(&Pattern, &Pattern)> {
    match pattern {
        Pattern::Equals { left, right, .. } => Some((left, right)),
        Pattern::Implies { right, .. } => match right.as_ref() {
            Pattern::Equals { left, right, .. } => Some((left, right)),
            Pattern::And { arguments, .. } => arguments.iter().find_map(equation_of),
            _ => None,
        },
        _ => None,
    }
}

impl Text {
    /// Loads `module` of `definition` and the modules it imports.
    pub fn load(definition: &Definition, module: &str) -> Res<Text> {
        let mut text = Text {
            sorts: vec![],
            decls: BTreeMap::new(),
            axioms: vec![],
            rules: vec![],
            subsorts: vec![],
            families: vec![],
            covers: vec![],
            written_heads: BTreeSet::new(),
        };
        let mut seen = BTreeSet::new();
        text.read_module(definition, module, &mut seen)?;
        text.analyse()?;
        Ok(text)
    }

    fn read_module(
        &mut self,
        definition: &Definition,
        name: &str,
        seen: &mut BTreeSet<String>,
    ) -> Res<()> {
        if !seen.insert(name.to_string()) {
            return Ok(());
        }
        let module = definition
            .modules
            .iter()
            .find(|m| m.name == name)
            .ok_or_else(|| format!("no module {name}"))?;
        for sentence in &module.sentences {
            match sentence {
                Sentence::Import { module, .. } => self.read_module(definition, module, seen)?,
                Sentence::SortDeclaration {
                    hooked,
                    name,
                    parameters,
                    ..
                } => {
                    if *hooked {
                        return Err(format!("hooked sort {name}: out of scope"));
                    }
                    if !parameters.is_empty() {
                        return Err(format!("parametric sort {name}: out of scope"));
                    }
                    self.sorts.push(name.clone());
                }
                Sentence::SymbolDeclaration {
                    hooked,
                    symbol,
                    argument_sorts,
                    result_sort,
                    attributes,
                } => {
                    let params = symbol
                        .sort_parameters
                        .iter()
                        .map(|s| match s {
                            Sort::Variable(v) => Ok(v.clone()),
                            _ => Err(format!(
                                "symbol {} declares a non-variable sort parameter",
                                symbol.name
                            )),
                        })
                        .collect::<Res<Vec<_>>>()?;
                    let attrs = read_attrs(attributes, *hooked);
                    if attrs.hooked {
                        return Err(format!("hooked symbol {}: out of scope", symbol.name));
                    }
                    self.decls.insert(
                        symbol.name.clone(),
                        Decl {
                            params,
                            args: argument_sorts.clone(),
                            result: result_sort.clone(),
                            attrs,
                        },
                    );
                }
                Sentence::AliasDeclaration { alias, .. } => {
                    return Err(format!("alias {}: out of scope", alias.name));
                }
                Sentence::Axiom {
                    parameters,
                    pattern,
                    attributes,
                } => match pattern.as_ref() {
                    Pattern::Rewrites { left, right, .. } => self
                        .rules
                        .push((left.as_ref().clone(), right.as_ref().clone())),
                    _ => self.axioms.push((
                        parameters.clone(),
                        pattern.as_ref().clone(),
                        attributes.clone(),
                    )),
                },
                // A claim is no sentence of the theory.
                Sentence::Claim { .. } => {}
            }
        }
        Ok(())
    }

    fn analyse(&mut self) -> Res<()> {
        let none = BTreeMap::new();
        for (_, pattern, attributes) in &self.axioms {
            if let Some(Pattern::Application { symbol, .. }) = attr_named(attributes, "subsort") {
                let [low, high] = symbol.sort_parameters.as_slice() else {
                    return Err("subsort attribute without two sorts".into());
                };
                self.subsorts
                    .push((sort_name(low, &none)?, sort_name(high, &none)?));
            }
            if let Some((Pattern::Application { symbol, .. }, _)) = equation_of(pattern) {
                self.written_heads.insert(symbol.name.clone());
            }
            if let Some(Pattern::Application { arguments, .. }) =
                attr_named(attributes, "symbol-overload")
            {
                let members = arguments
                    .iter()
                    .map(|a| match a {
                        Pattern::Application { symbol, .. } => Ok((symbol.name.clone(), vec![])),
                        _ => Err("symbol-overload argument is no symbol".to_string()),
                    })
                    .collect::<Res<BTreeSet<Key>>>()?;
                self.families.push(members);
                let Some((Pattern::Application { symbol, arguments }, _)) = equation_of(pattern)
                else {
                    return Err("overload axiom is no equation at an application".into());
                };
                let mut positions = vec![];
                for argument in arguments {
                    positions.push(match argument {
                        Pattern::Application {
                            symbol: inj,
                            arguments,
                        } if arguments.len() == 1 => {
                            let params = inj
                                .sort_parameters
                                .iter()
                                .map(|s| sort_name(s, &none))
                                .collect::<Res<Vec<_>>>()?;
                            Some((inj.name.clone(), params))
                        }
                        Pattern::Variable(_) => None,
                        _ => return Err("overload axiom argument of another shape".into()),
                    });
                }
                self.covers.push(Cover {
                    general: (symbol.name.clone(), vec![]),
                    positions,
                });
            }
        }
        // Families sharing a member are one family.
        let mut merged: Vec<BTreeSet<Key>> = vec![];
        for family in std::mem::take(&mut self.families) {
            let mut family = family;
            merged.retain(|other| {
                if other.is_disjoint(&family) {
                    true
                } else {
                    family.extend(other.iter().cloned());
                    false
                }
            });
            merged.push(family);
        }
        self.families = merged;
        for (a, b) in &self.subsorts {
            if self.subsorts.iter().any(|(c, _)| c == b) {
                return Err(format!(
                    "subsort chain {a} < {b} < …: the injection triangle is not encoded"
                ));
            }
        }
        Ok(())
    }

    fn in_family(&self, name: &str) -> bool {
        self.families
            .iter()
            .any(|f| f.iter().any(|(n, _)| n == name))
    }

    fn has_law_attribute(attrs: &Attrs) -> bool {
        attrs.assoc || attrs.comm || attrs.idem || attrs.unit.is_some()
    }

    /// Heads the left side of a no-claim equation of the theory, written or added by a
    /// convention keyed on an attribute.
    fn equation_head(&self, name: &str, reading: &Reading) -> bool {
        self.written_heads.contains(name)
            || (reading.attribute_laws
                && self
                    .decls
                    .get(name)
                    .is_some_and(|d| Self::has_law_attribute(&d.attrs)))
    }

    /// Row constructor-attribute-meaning's default constructors-unless-equated, and
    /// kk:t228-ctor-distinct's scope: constructor{}(), no function{}(), no anywhere{}(), no
    /// overload family, no equation it heads, no law attribute.
    fn constructor_scope(&self, name: &str, reading: &Reading) -> bool {
        self.decls.get(name).is_some_and(|d| {
            d.attrs.constructor
                && !d.attrs.function
                && !d.attrs.anywhere
                && !Self::has_law_attribute(&d.attrs)
                && !self.in_family(name)
                && !self.equation_head(name, reading)
        })
    }

    /// kk:t401-inj-ctor-distinct (1)'s productions: no function{}(), no anywhere{}(), no overload
    /// family, neither idem nor unit.
    fn injection_apart_scope(&self, name: &str) -> bool {
        self.decls.get(name).is_some_and(|d| {
            !d.attrs.function
                && !d.attrs.anywhere
                && !d.attrs.idem
                && d.attrs.unit.is_none()
                && !self.in_family(name)
        })
    }
}

/// One relation: a symbol instance's argument sorts, result sort, tuples and table.
struct Rel {
    args: Vec<String>,
    result: String,
    tuples: Vec<Vec<usize>>,
    /// `table[t][e]`: the result element `e` is among the elements the application at tuple `t`
    /// denotes.
    table: Vec<Vec<Bool>>,
}

/// The theory of a text under a reading, encoded at a bound.
pub struct Theory<'t> {
    text: &'t Text,
    reading: Reading,
    bound: usize,
    active: BTreeMap<String, Vec<Bool>>,
    rels: BTreeMap<Key, Rel>,
    constraints: Vec<Bool>,
    /// What the encoding states and leaves out, printed with every model.
    pub notes: Vec<String>,
}

type Env = BTreeMap<String, (String, usize)>;

fn and(values: &[Bool]) -> Bool {
    match values.len() {
        0 => Bool::from_bool(true),
        1 => values[0].clone(),
        _ => Bool::and(values),
    }
}

fn or(values: &[Bool]) -> Bool {
    match values.len() {
        0 => Bool::from_bool(false),
        1 => values[0].clone(),
        _ => Bool::or(values),
    }
}

fn is_false(b: &Bool) -> bool {
    b.as_bool() == Some(false)
}

fn tuples(sizes: &[usize]) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for &n in sizes {
        out = out
            .into_iter()
            .flat_map(|t| (0..n).map(move |i| [t.clone(), vec![i]].concat()))
            .collect();
    }
    out
}

fn free_variables(pattern: &Pattern, bound: &mut Vec<String>, out: &mut BTreeMap<String, Sort>) {
    match pattern {
        Pattern::Variable(Variable { name, sort, .. }) => {
            if !bound.contains(name) {
                out.insert(name.clone(), sort.clone());
            }
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            bound.push(variable.name.clone());
            free_variables(body, bound, out);
            bound.pop();
        }
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => {
            arguments.iter().for_each(|a| free_variables(a, bound, out))
        }
        Pattern::Not { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => free_variables(argument, bound, out),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            free_variables(left, bound, out);
            free_variables(right, bound, out);
        }
        _ => {}
    }
}

impl<'t> Theory<'t> {
    /// Encodes the theory of `text` under `reading` with every carrier at most `bound`, reading
    /// the symbol instances that `extra` patterns (the start, the answer) use as well.
    pub fn new(
        text: &'t Text,
        reading: Reading,
        bound: usize,
        extra: &[&Pattern],
    ) -> Res<Theory<'t>> {
        let mut theory = Theory {
            text,
            reading,
            bound,
            active: BTreeMap::new(),
            rels: BTreeMap::new(),
            constraints: vec![],
            notes: vec![],
        };
        for sort in &text.sorts {
            let flags: Vec<Bool> = (0..bound)
                .map(|i| {
                    if i == 0 {
                        Bool::from_bool(true)
                    } else {
                        Bool::new_const(format!("active|{sort}|{i}"))
                    }
                })
                .collect();
            for i in 1..bound {
                theory.constraints.push(flags[i].implies(&flags[i - 1]));
            }
            theory.active.insert(sort.clone(), flags);
        }
        theory
            .active
            .insert(PARAM_SORT.to_string(), vec![Bool::from_bool(true)]);
        // The instances: every declared symbol without sort parameters, the injections of the
        // subsort pairs, and every instance a sentence or an extra pattern applies.
        let mut keys: BTreeSet<Key> = text
            .decls
            .iter()
            .filter(|(_, d)| d.params.is_empty())
            .map(|(n, _)| (n.clone(), vec![]))
            .collect();
        let injection = text
            .decls
            .iter()
            .find(|(_, d)| d.params.len() == 2 && has_sort_injection(d))
            .map(|(n, _)| n);
        if let Some(inj) = injection {
            for (low, high) in &text.subsorts {
                keys.insert((inj.clone(), vec![low.clone(), high.clone()]));
            }
        }
        for (params, pattern, _) in &text.axioms {
            collect_instances(pattern, &param_subst(params), &mut keys)?;
        }
        for (l, r) in &text.rules {
            collect_instances(l, &BTreeMap::new(), &mut keys)?;
            collect_instances(r, &BTreeMap::new(), &mut keys)?;
        }
        for p in extra {
            collect_instances(p, &BTreeMap::new(), &mut keys)?;
        }
        for key in keys {
            theory.add_relation(key)?;
        }
        theory.written()?;
        theory.conventions()?;
        Ok(theory)
    }

    fn add_relation(&mut self, key: Key) -> Res<()> {
        let decl = self
            .text
            .decls
            .get(&key.0)
            .ok_or_else(|| format!("undeclared symbol {}", key.0))?;
        let subst: BTreeMap<String, String> = decl
            .params
            .iter()
            .cloned()
            .zip(key.1.iter().cloned())
            .collect();
        let args = decl
            .args
            .iter()
            .map(|s| sort_name(s, &subst))
            .collect::<Res<Vec<_>>>()?;
        let result = sort_name(&decl.result, &subst)?;
        for s in args.iter().chain([&result]) {
            if !self.active.contains_key(s) || s == PARAM_SORT {
                return Err(format!("symbol {} at undeclared sort {s}", key.0));
            }
        }
        let sizes: Vec<usize> = args.iter().map(|_| self.bound).collect();
        let tuples = tuples(&sizes);
        let mut table = vec![];
        for t in &tuples {
            let guard = self.tuple_active(&args, t);
            let mut row = vec![];
            for e in 0..self.bound {
                let b = Bool::new_const(format!("{}{:?}|{t:?}|{e}", key.0, key.1));
                // Only active arguments and results are related.
                self.constraints
                    .push(b.implies(and(&[guard.clone(), self.active[&result][e].clone()])));
                row.push(b);
            }
            table.push(row);
        }
        self.rels.insert(
            key,
            Rel {
                args,
                result,
                tuples,
                table,
            },
        );
        Ok(())
    }

    fn tuple_active(&self, sorts: &[String], tuple: &[usize]) -> Bool {
        let parts: Vec<Bool> = sorts
            .iter()
            .zip(tuple)
            .map(|(s, &i)| self.active[s][i].clone())
            .collect();
        and(&parts)
    }

    fn size(&self, sort: &str) -> usize {
        if sort == PARAM_SORT { 1 } else { self.bound }
    }

    /// The denotation of `pattern` under `env`: its sort and one Boolean per carrier element.
    fn eval(
        &self,
        pattern: &Pattern,
        subst: &BTreeMap<String, String>,
        env: &Env,
    ) -> Res<(String, Vec<Bool>)> {
        Ok(match pattern {
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name,
                sort,
            }) => {
                let sort = sort_name(sort, subst)?;
                let (vs, i) = env
                    .get(name)
                    .ok_or_else(|| format!("unvalued variable {name}"))?;
                if *vs != sort {
                    return Err(format!("variable {name} at two sorts"));
                }
                let den = (0..self.size(&sort))
                    .map(|e| Bool::from_bool(e == *i))
                    .collect();
                (sort, den)
            }
            Pattern::Application { symbol, arguments } => {
                let key = instance_key(symbol, subst)?;
                let rel = self
                    .rels
                    .get(&key)
                    .ok_or_else(|| format!("no relation for {key:?}"))?;
                let dens = arguments
                    .iter()
                    .map(|a| Ok(self.eval(a, subst, env)?.1))
                    .collect::<Res<Vec<_>>>()?;
                let mut den = vec![vec![]; self.size(&rel.result)];
                for (t, tuple) in rel.tuples.iter().enumerate() {
                    let parts: Vec<Bool> = tuple
                        .iter()
                        .enumerate()
                        .map(|(k, &i)| dens[k][i].clone())
                        .collect();
                    if parts.iter().any(is_false) {
                        continue;
                    }
                    let args = and(&parts);
                    for (e, cell) in den.iter_mut().enumerate() {
                        cell.push(and(&[args.clone(), rel.table[t][e].clone()]));
                    }
                }
                (rel.result.clone(), den.iter().map(|c| or(c)).collect())
            }
            Pattern::Top { sort } => {
                let sort = sort_name(sort, subst)?;
                let den = self.active[&sort].clone();
                (sort, den)
            }
            Pattern::Bottom { sort } => {
                let sort = sort_name(sort, subst)?;
                (sort.clone(), vec![Bool::from_bool(false); self.size(&sort)])
            }
            Pattern::And { sort, arguments } | Pattern::Or { sort, arguments } => {
                let sort = sort_name(sort, subst)?;
                let dens = arguments
                    .iter()
                    .map(|a| Ok(self.eval(a, subst, env)?.1))
                    .collect::<Res<Vec<_>>>()?;
                let conj = matches!(pattern, Pattern::And { .. });
                let den = (0..self.size(&sort))
                    .map(|e| {
                        let col: Vec<Bool> = dens.iter().map(|d| d[e].clone()).collect();
                        if conj {
                            and(&[self.active[&sort][e].clone(), and(&col)])
                        } else {
                            or(&col)
                        }
                    })
                    .collect();
                (sort, den)
            }
            Pattern::Not { sort, argument } => {
                let sort = sort_name(sort, subst)?;
                let (_, d) = self.eval(argument, subst, env)?;
                let den = d
                    .iter()
                    .enumerate()
                    .map(|(e, x)| and(&[x.not(), self.active[&sort][e].clone()]))
                    .collect();
                (sort, den)
            }
            Pattern::Implies { sort, left, right } | Pattern::Iff { sort, left, right } => {
                let sort = sort_name(sort, subst)?;
                let (_, l) = self.eval(left, subst, env)?;
                let (_, r) = self.eval(right, subst, env)?;
                let iff = matches!(pattern, Pattern::Iff { .. });
                let den = (0..self.size(&sort))
                    .map(|e| {
                        let v = if iff {
                            l[e].iff(&r[e])
                        } else {
                            l[e].implies(&r[e])
                        };
                        and(&[v, self.active[&sort][e].clone()])
                    })
                    .collect();
                (sort, den)
            }
            Pattern::Exists {
                sort,
                variable,
                body,
            }
            | Pattern::Forall {
                sort,
                variable,
                body,
            } => {
                if variable.kind != VariableKind::Element {
                    return Err("set variable: out of scope".into());
                }
                let sort = sort_name(sort, subst)?;
                let vs = sort_name(&variable.sort, subst)?;
                let exists = matches!(pattern, Pattern::Exists { .. });
                let mut cols = vec![vec![]; self.size(&sort)];
                for v in 0..self.size(&vs) {
                    let mut inner = env.clone();
                    inner.insert(variable.name.clone(), (vs.clone(), v));
                    let (_, d) = self.eval(body, subst, &inner)?;
                    let a = self.active[&vs][v].clone();
                    for (e, col) in cols.iter_mut().enumerate() {
                        col.push(if exists {
                            and(&[a.clone(), d[e].clone()])
                        } else {
                            a.implies(&d[e])
                        });
                    }
                }
                let den = cols
                    .iter()
                    .enumerate()
                    .map(|(e, c)| {
                        if exists {
                            or(c)
                        } else {
                            and(&[and(c), self.active[&sort][e].clone()])
                        }
                    })
                    .collect();
                (sort, den)
            }
            Pattern::Ceil {
                result_sort,
                argument,
                ..
            }
            | Pattern::Floor {
                result_sort,
                argument,
                ..
            } => {
                let sort = sort_name(result_sort, subst)?;
                let (os, d) = self.eval(argument, subst, env)?;
                let b = if matches!(pattern, Pattern::Ceil { .. }) {
                    or(&d)
                } else {
                    let parts: Vec<Bool> = d
                        .iter()
                        .enumerate()
                        .map(|(e, x)| self.active[&os][e].implies(x))
                        .collect();
                    and(&parts)
                };
                self.predicate(sort, b)
            }
            Pattern::Equals {
                result_sort,
                left,
                right,
                ..
            }
            | Pattern::In {
                result_sort,
                left,
                right,
                ..
            } => {
                let sort = sort_name(result_sort, subst)?;
                let (_, l) = self.eval(left, subst, env)?;
                let (_, r) = self.eval(right, subst, env)?;
                let b = if matches!(pattern, Pattern::Equals { .. }) {
                    and(&l.iter().zip(&r).map(|(a, b)| a.iff(b)).collect::<Vec<_>>())
                } else {
                    or(&l
                        .iter()
                        .zip(&r)
                        .map(|(a, b)| and(&[a.clone(), b.clone()]))
                        .collect::<Vec<_>>())
                };
                self.predicate(sort, b)
            }
            other => return Err(format!("construct out of scope: {}", construct_name(other))),
        })
    }

    fn predicate(&self, sort: String, b: Bool) -> (String, Vec<Bool>) {
        let den = self.active[&sort]
            .iter()
            .map(|a| and(&[a.clone(), b.clone()]))
            .collect();
        (sort, den)
    }

    /// The constraint that `pattern` denotes the whole carrier at every valuation of its free
    /// variables.
    fn holds(&self, pattern: &Pattern, subst: &BTreeMap<String, String>) -> Res<Bool> {
        let mut fv = BTreeMap::new();
        free_variables(pattern, &mut vec![], &mut fv);
        let mut parts = vec![];
        for (env, guard) in self.valuations(&fv, subst)? {
            let (sort, den) = self.eval(pattern, subst, &env)?;
            let all: Vec<Bool> = den
                .iter()
                .enumerate()
                .map(|(e, d)| self.active[&sort][e].implies(d))
                .collect();
            parts.push(guard.implies(and(&all)));
        }
        Ok(and(&parts))
    }

    fn valuations(
        &self,
        fv: &BTreeMap<String, Sort>,
        subst: &BTreeMap<String, String>,
    ) -> Res<Vec<(Env, Bool)>> {
        let names: Vec<&String> = fv.keys().collect();
        let sorts = fv
            .values()
            .map(|s| sort_name(s, subst))
            .collect::<Res<Vec<_>>>()?;
        let sizes: Vec<usize> = sorts.iter().map(|s| self.size(s)).collect();
        Ok(tuples(&sizes)
            .into_iter()
            .map(|t| {
                let env: Env = names
                    .iter()
                    .zip(&sorts)
                    .zip(&t)
                    .map(|((n, s), &i)| ((*n).clone(), (s.clone(), i)))
                    .collect();
                (env, self.tuple_active(&sorts, &t))
            })
            .collect())
    }

    fn written(&mut self) -> Res<()> {
        let mut out = vec![];
        for (params, pattern, _) in &self.text.axioms {
            out.push(self.holds(pattern, &param_subst(params))?);
        }
        self.constraints.extend(out);
        self.notes.push(format!(
            "written: {} axioms, every one at every valuation (k-rust-a8's ruling 3 of 2026-12-03); {} rewrite rules",
            self.text.axioms.len(),
            self.text.rules.len()
        ));
        Ok(())
    }

    fn rel_keys_of(&self, name: &str) -> Vec<Key> {
        self.rels
            .keys()
            .filter(|(n, _)| n == name)
            .cloned()
            .collect()
    }

    /// At every active tuple the application denotes exactly one element.
    fn one_value(&self, key: &Key) -> Bool {
        let rel = &self.rels[key];
        let mut parts = vec![];
        for (t, tuple) in rel.tuples.iter().enumerate() {
            let row = &rel.table[t];
            let mut one = vec![or(row)];
            for a in 0..row.len() {
                for b in a + 1..row.len() {
                    one.push(and(&[row[a].clone(), row[b].clone()]).not());
                }
            }
            parts.push(self.tuple_active(&rel.args, tuple).implies(and(&one)));
        }
        and(&parts)
    }

    /// No element is both among `σ(a)` and `τ(b)`, for every `a`, `b` the guards admit (and
    /// `a ≠ b` where `σ` is `τ`).
    fn apart(
        &self,
        sigma: &Key,
        tau: &Key,
        guard_sigma: &dyn Fn(&[usize]) -> Bool,
        guard_tau: &dyn Fn(&[usize]) -> Bool,
    ) -> Bool {
        let (rs, rt) = (&self.rels[sigma], &self.rels[tau]);
        let same = sigma == tau;
        let mut parts = vec![];
        for (i, ti) in rs.tuples.iter().enumerate() {
            for (j, tj) in rt.tuples.iter().enumerate() {
                if same && i >= j {
                    continue;
                }
                let g = and(&[guard_sigma(ti), guard_tau(tj)]);
                for e in 0..self.size(&rs.result) {
                    parts.push(
                        g.implies(and(&[rs.table[i][e].clone(), rt.table[j][e].clone()]).not()),
                    );
                }
            }
        }
        and(&parts)
    }

    /// The elements of `S` that the injection `key` reaches.
    fn image(&self, key: &Key, e: usize) -> Bool {
        let rel = &self.rels[key];
        or(&rel
            .table
            .iter()
            .map(|row| row[e].clone())
            .collect::<Vec<_>>())
    }

    /// No overload more specific than `general` covers the argument tuple.
    fn uncovered(&self, general: &Key, tuple: &[usize]) -> Bool {
        let mut parts = vec![];
        for cover in self.text.covers.iter().filter(|c| &c.general == general) {
            let mut at = vec![];
            for (k, position) in cover.positions.iter().enumerate() {
                if let Some(inj) = position
                    && self.rels.contains_key(inj)
                {
                    at.push(self.image(inj, tuple[k]));
                }
            }
            parts.push(and(&at).not());
        }
        and(&parts)
    }

    fn conventions(&mut self) -> Res<()> {
        let text = self.text;
        let reading = self.reading;
        let mut out = vec![];
        let truth = |_: &[usize]| Bool::from_bool(true);
        let names: Vec<String> = text.decls.keys().cloned().collect();
        // Row functional-attribute-meaning (functional-axiom) and row
        // constructor-term-value-count (one-value): one value at every argument.
        for name in &names {
            let attrs = &text.decls[name].attrs;
            if attrs.functional || attrs.constructor {
                for key in self.rel_keys_of(name) {
                    out.push(self.one_value(&key));
                }
            }
        }
        self.notes.push("functional{}() and constructor{}(): one value at every argument (functional-axiom, one-value)".into());
        // Row constructor-attribute-meaning (constructors-unless-equated): injectivity and
        // distinctness in kk:t228-ctor-distinct's scope, and no junk at every sort with a
        // constructor{}() symbol, its generators being its symbols without function{}() and the
        // injections into it.
        let scope: Vec<String> = names
            .iter()
            .filter(|n| text.constructor_scope(n, &reading))
            .cloned()
            .collect();
        for (i, a) in scope.iter().enumerate() {
            let ka = (a.clone(), vec![]);
            out.push(self.apart(&ka, &ka, &truth, &truth));
            for b in &scope[i + 1..] {
                let kb = (b.clone(), vec![]);
                if self.rels[&ka].result == self.rels[&kb].result {
                    out.push(self.apart(&ka, &kb, &truth, &truth));
                }
            }
        }
        for sort in &text.sorts {
            let with_ctor = text.decls.iter().any(|(n, d)| {
                d.attrs.constructor
                    && self
                        .rels
                        .get(&(n.clone(), vec![]))
                        .is_some_and(|r| &r.result == sort)
            });
            if !with_ctor {
                continue;
            }
            let generators: Vec<Key> = self
                .rels
                .iter()
                .filter(|((n, _), r)| &r.result == sort && !text.decls[n].attrs.function)
                .map(|(k, _)| k.clone())
                .collect();
            for e in 0..self.bound {
                let mut built = vec![];
                for g in &generators {
                    built.extend(self.rels[g].table.iter().map(|row| row[e].clone()));
                }
                out.push(self.active[sort][e].implies(or(&built)));
            }
        }
        self.notes.push(format!(
            "constructors-unless-equated: injective and pairwise apart {scope:?}; one-step no junk at each sort with a constructor (generators: its symbols without function{{}}() and its injections)"
        ));
        // Row injective-attribute-meaning: injective{}() without function{}() (or with
        // anywhere{}()), heading no equation.
        let mut injective = vec![];
        for name in &names {
            let attrs = &text.decls[name].attrs;
            if attrs.injective
                && (!attrs.function || attrs.anywhere)
                && !text.equation_head(name, &reading)
            {
                for key in self.rel_keys_of(name) {
                    out.push(self.apart(&key, &key, &truth, &truth));
                    injective.push(key);
                }
            }
        }
        self.notes
            .push(format!("injective{{}}(): injective {injective:?}"));
        // kk:t401-inj-ctor-distinct (1) and (2).
        let injections: Vec<Key> = self
            .rels
            .keys()
            .filter(|(n, p)| p.len() == 2 && has_sort_injection(&text.decls[n]))
            .cloned()
            .collect();
        for inj in &injections {
            let sort = &inj.1[1];
            for name in names.iter().filter(|n| text.injection_apart_scope(n)) {
                let key = (name.clone(), vec![]);
                if self.rels.get(&key).is_some_and(|r| &r.result == sort) {
                    out.push(self.apart(inj, &key, &truth, &truth));
                }
            }
            for other in &injections {
                if other > inj && other.1[1] == *sort && !self.common_lower(&inj.1[0], &other.1[0])
                {
                    out.push(self.apart(inj, other, &truth, &truth));
                }
            }
        }
        self.notes.push("kk:t401-inj-ctor-distinct (1), (2): injections apart from the sort's non-function, non-family productions without idem or unit, and from one another without a common lower sort".into());
        // Row overload-uncovered-arguments.
        if reading.overload == OverloadPick::OverloadEqual {
            for family in &text.families {
                let members: Vec<Key> = family
                    .iter()
                    .filter(|k| self.rels.contains_key(*k))
                    .cloned()
                    .collect();
                for (i, p) in members.iter().enumerate() {
                    let sort = self.rels[p].result.clone();
                    let gp = |t: &[usize]| self.uncovered(p, t);
                    out.push(self.apart(p, p, &gp, &gp));
                    for q in &members[i + 1..] {
                        let gq = |t: &[usize]| self.uncovered(q, t);
                        out.push(self.apart(p, q, &gp, &gq));
                    }
                    for d in &scope {
                        let kd = (d.clone(), vec![]);
                        if self.rels[&kd].result == sort {
                            out.push(self.apart(p, &kd, &gp, &truth));
                        }
                    }
                    for inj in injections.iter().filter(|k| k.1[1] == sort) {
                        out.push(self.apart(p, inj, &gp, &truth));
                    }
                }
            }
            self.notes.push(format!(
                "overload-equal: families {:?} injective at uncovered arguments, apart there from one another, from the constructors in scope and from the injections (coverage by direct overload axioms only)",
                text.families
            ));
        } else {
            self.notes.push(
                "overload-equal-covered-only: nothing beyond the written overload axioms".into(),
            );
        }
        // kk:t406-ctor-algebraic-attribute [ruling.kore] (5).
        if reading.attribute_laws {
            let mut added = vec![];
            for name in &names {
                let d = &text.decls[name];
                let laws = law_sentences(name, d);
                if laws.is_empty() {
                    continue;
                }
                let Some(laws) = laws.into_iter().collect::<Option<Vec<_>>>() else {
                    self.notes.push(format!(
                        "law attribute of {name} at another shape: an open point, no law added"
                    ));
                    continue;
                };
                for law in &laws {
                    out.push(self.holds(law, &BTreeMap::new())?);
                }
                added.push(name.clone());
            }
            self.notes.push(format!(
                "attribute laws (assoc, comm, idem as x x = x where defined, unit): {added:?}"
            ));
        }
        self.notes.push("not encoded: finite generation (row constructor-terms-finite), the injection triangle (texts with subsort chains are refused), hooked sorts and symbols, errata exclusion".into());
        self.constraints.extend(out);
        Ok(())
    }

    fn common_lower(&self, a: &str, b: &str) -> bool {
        let below =
            |x: &str, y: &str| x == y || self.text.subsorts.iter().any(|(l, h)| l == x && h == y);
        self.text.sorts.iter().any(|s| below(s, a) && below(s, b))
    }

    /// The configurations a rule applies to, and the steps, over the carrier of `sort`.
    fn transitions(&self, sort: &str) -> Res<(Vec<Bool>, Vec<Vec<Bool>>)> {
        let n = self.size(sort);
        let mut applies = vec![vec![]; n];
        let mut step = vec![vec![vec![]; n]; n];
        let none = BTreeMap::new();
        for (l, r) in &self.text.rules {
            let mut fl = BTreeMap::new();
            free_variables(l, &mut vec![], &mut fl);
            let mut fr = BTreeMap::new();
            free_variables(r, &mut vec![], &mut fr);
            if fr.keys().any(|k| !fl.contains_key(k)) {
                return Err(
                    "a rule's right side has a variable its left side lacks: out of scope".into(),
                );
            }
            for (env, guard) in self.valuations(&fl, &none)? {
                let (ls, ld) = self.eval(l, &none, &env)?;
                if ls != sort {
                    return Err(format!("a rule at sort {ls}, the start at {sort}"));
                }
                let (_, rd) = self.eval(r, &none, &env)?;
                for e in 0..n {
                    let at = and(&[guard.clone(), ld[e].clone()]);
                    applies[e].push(at.clone());
                    for f in 0..n {
                        step[e][f].push(and(&[at.clone(), rd[f].clone()]));
                    }
                }
            }
        }
        Ok((
            applies.iter().map(|a| or(a)).collect(),
            step.iter()
                .map(|row| row.iter().map(|c| or(c)).collect())
                .collect(),
        ))
    }

    /// The constraint that the answer is false in the model.
    pub fn negation(&self, start: &Pattern, answer: &Answer) -> Res<Bool> {
        let finals = match answer {
            Answer::NoModel => return Ok(Bool::from_bool(true)),
            Answer::Finals(finals) => finals,
        };
        let none = BTreeMap::new();
        let (sort, s) = self.eval(start, &none, &Env::new())?;
        let (applies, step) = self.transitions(&sort)?;
        let n = self.size(&sort);
        // Reachability saturates within the carrier's size.
        let mut reach = s;
        for _ in 0..n {
            reach = (0..n)
                .map(|f| {
                    let mut via = vec![reach[f].clone()];
                    via.extend((0..n).map(|e| and(&[reach[e].clone(), step[e][f].clone()])));
                    or(&via)
                })
                .collect();
        }
        let reached_final: Vec<Bool> = (0..n)
            .map(|e| and(&[reach[e].clone(), applies[e].not()]))
            .collect();
        let listed = finals
            .iter()
            .map(|p| {
                let (ps, d) = self.eval(p, &none, &Env::new())?;
                if ps != sort {
                    return Err(format!("a final at sort {ps}, the start at {sort}"));
                }
                Ok(d)
            })
            .collect::<Res<Vec<_>>>()?;
        let mut wrong = vec![];
        // A reached final that no listed pattern denotes.
        for e in 0..n {
            let any: Vec<Bool> = listed.iter().map(|d| d[e].clone()).collect();
            wrong.push(and(&[reached_final[e].clone(), or(&any).not()]));
        }
        // A listed pattern with elements, none of them a reached final.
        for d in &listed {
            let hit: Vec<Bool> = (0..n)
                .map(|e| and(&[d[e].clone(), reached_final[e].clone()]))
                .collect();
            wrong.push(and(&[or(d), or(&hit).not()]));
        }
        Ok(or(&wrong))
    }

    /// Searches for a model of the theory and `query`, under a timeout in milliseconds.
    pub fn search(&self, query: &Bool, timeout_ms: u32) -> Verdict {
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32("timeout", timeout_ms);
        solver.set_params(&params);
        for c in &self.constraints {
            solver.assert(c);
        }
        solver.assert(query);
        match solver.check() {
            SatResult::Unsat => Verdict::NoModelUpTo(self.bound),
            SatResult::Unknown => Verdict::Unknown(solver.get_reason_unknown().unwrap_or_default()),
            SatResult::Sat => match solver.get_model() {
                Some(model) => Verdict::Model(self.render(&model)),
                None => Verdict::Unknown("no model returned".into()),
            },
        }
    }

    fn render(&self, model: &z3::Model) -> String {
        let truth = |b: &Bool| {
            model
                .eval(b, true)
                .and_then(|v| v.as_bool())
                .unwrap_or(false)
        };
        let mut out = String::new();
        for (sort, flags) in &self.active {
            if sort != PARAM_SORT {
                out.push_str(&format!(
                    "{sort}: {} elements\n",
                    flags.iter().filter(|b| truth(b)).count()
                ));
            }
        }
        for ((name, params), rel) in &self.rels {
            for (t, tuple) in rel.tuples.iter().enumerate() {
                if !rel
                    .args
                    .iter()
                    .zip(tuple)
                    .all(|(s, &i)| truth(&self.active[s][i]))
                {
                    continue;
                }
                let values: Vec<String> = (0..self.bound)
                    .filter(|&e| truth(&rel.table[t][e]))
                    .map(|e| format!("{}.{e}", rel.result))
                    .collect();
                let args: Vec<String> = rel
                    .args
                    .iter()
                    .zip(tuple)
                    .map(|(s, i)| format!("{s}.{i}"))
                    .collect();
                let params = if params.is_empty() {
                    String::new()
                } else {
                    format!("{{{}}}", params.join(","))
                };
                out.push_str(&format!(
                    "  {name}{params}({}) = {{{}}}\n",
                    args.join(", "),
                    values.join(", ")
                ));
            }
        }
        out.push_str("encoded:\n");
        for note in &self.notes {
            out.push_str(&format!("  - {note}\n"));
        }
        out
    }
}

fn has_sort_injection(d: &Decl) -> bool {
    d.attrs.sort_injection && d.params.len() == 2 && d.args.len() == 1
}

fn param_subst(params: &[String]) -> BTreeMap<String, String> {
    params
        .iter()
        .map(|p| (p.clone(), PARAM_SORT.to_string()))
        .collect()
}

fn instance_key(symbol: &Symbol, subst: &BTreeMap<String, String>) -> Res<Key> {
    let params = symbol
        .sort_parameters
        .iter()
        .map(|s| sort_name(s, subst))
        .collect::<Res<Vec<_>>>()?;
    Ok((symbol.name.clone(), params))
}

fn collect_instances(
    pattern: &Pattern,
    subst: &BTreeMap<String, String>,
    out: &mut BTreeSet<Key>,
) -> Res<()> {
    match pattern {
        Pattern::Application { symbol, arguments } => {
            out.insert(instance_key(symbol, subst)?);
            arguments
                .iter()
                .try_for_each(|a| collect_instances(a, subst, out))
        }
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => arguments
            .iter()
            .try_for_each(|a| collect_instances(a, subst, out)),
        Pattern::Not { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => collect_instances(argument, subst, out),
        Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => {
            collect_instances(body, subst, out)
        }
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            collect_instances(left, subst, out)?;
            collect_instances(right, subst, out)
        }
        _ => Ok(()),
    }
}

fn construct_name(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::String(_) => "string literal",
        Pattern::DomainValue { .. } => "domain value",
        Pattern::Next { .. } => "\\next",
        Pattern::Mu { .. } | Pattern::Nu { .. } => "fixpoint",
        Pattern::Rewrites { .. } => "\\rewrites inside a sentence",
        Pattern::AssociativeApplication { .. } => "associative application",
        Pattern::Variable(_) => "set variable",
        _ => "other",
    }
}

fn var(name: &str, sort: &str) -> Pattern {
    Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name: name.to_string(),
        sort: plain(sort),
    })
}

fn app(name: &str, arguments: Vec<Pattern>) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: name.to_string(),
            sort_parameters: vec![],
        },
        arguments,
    }
}

fn equals(sort: &str, left: Pattern, right: Pattern) -> Pattern {
    Pattern::Equals {
        operand_sort: Box::new(plain(sort)),
        result_sort: plain(PARAM_SORT),
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// The sentences kk:t406-ctor-algebraic-attribute [ruling.kore] (5) adds for a declaration's law
/// attributes: `None` for an attribute at a shape other than `S, S → S`.
fn law_sentences(name: &str, d: &Decl) -> Vec<Option<Pattern>> {
    let mut out = vec![];
    let shape = match (d.params.is_empty(), d.args.as_slice(), &d.result) {
        (
            true,
            [
                Sort::Application { name: a, .. },
                Sort::Application { name: b, .. },
            ],
            Sort::Application { name: r, .. },
        ) if a == r && b == r => Some(r.clone()),
        _ => None,
    };
    let c = |x: Pattern, y: Pattern| app(name, vec![x, y]);
    if d.attrs.assoc {
        out.push(shape.as_ref().map(|s| {
            let k = |n: &str| var(n, s);
            equals(
                s,
                c(c(k("K1"), k("K2")), k("K3")),
                c(k("K1"), c(k("K2"), k("K3"))),
            )
        }));
    }
    if d.attrs.comm {
        out.push(shape.as_ref().map(|s| {
            equals(
                s,
                c(var("K1", s), var("K2", s)),
                c(var("K2", s), var("K1", s)),
            )
        }));
    }
    if d.attrs.idem {
        out.push(shape.as_ref().map(|s| Pattern::Implies {
            sort: plain(PARAM_SORT),
            left: Box::new(Pattern::Ceil {
                operand_sort: Box::new(plain(s)),
                result_sort: plain(PARAM_SORT),
                argument: Box::new(c(var("K", s), var("K", s))),
            }),
            right: Box::new(equals(s, c(var("K", s), var("K", s)), var("K", s))),
        }));
    }
    if let Some(unit) = &d.attrs.unit {
        out.push(
            shape
                .as_ref()
                .map(|s| equals(s, c(var("K", s), app(unit, vec![])), var("K", s))),
        );
        out.push(
            shape
                .as_ref()
                .map(|s| equals(s, c(app(unit, vec![]), var("K", s)), var("K", s))),
        );
    }
    out
}
