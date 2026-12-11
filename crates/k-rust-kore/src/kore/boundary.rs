//! Whether a KORE text is inside the boundary where kore.k owes values (k-rust-a8's decision of
//! 2026-12-09), as far as this checker reads it (slices 1 to 3).
//!
//! The decided boundary: kore.k owes values on a text when every fact a ground step relies on is
//! either written as a sentence or stated by an attribute under its decided default, the
//! attributes agree with the written sentences, no two written sentences contradict unless a
//! registered repair resolves the conflict, and the start is ground. [`kompile_boundary`]
//! judges the text's part reached from one main module, by its imports, and gives one of three
//! verdicts ([`Verdict`]):
//!
//! - [`Verdict::Inside`]: every clause the checker checks holds, and every axiom of the scope is
//!   one it reads. What it still leaves to the caller and to the run is listed at the end;
//! - [`Verdict::Outside`]: a clause of the boundary fails, each failure a [`Reason`] whose
//!   [`Clause`] is an Outside clause;
//! - [`Verdict::Unjudged`]: no clause is seen to fail, but the scope holds an axiom of a form the
//!   checker does not read yet, or a fact whose reading is not settled here. That is a limit of
//!   the checker, never a verdict on the text: it is not outside.
//!
//! The start is no part of a KORE definition (a compiler's output carries none), so the ground
//! start clause is the caller's.
//!
//! What the checker reads, each sentence of the scope once:
//!
//! - repairs ([`Repair`]): a sentence [`super::errata::matching_in`] names (t35, t100, t446), read as
//!   its aliases expand it ([`super::errata::matching_with_stop`]; kk:t100-ctor-unit (4) as the
//!   owner's ruling of 2026-12-01 states it: an alias application is read as what it denotes),
//!   is set aside: it states nothing and contradicts nothing. So is a held-open sentence
//!   ([`super::errata::held_open`], kk:t207-hook-result-sort (3)), held out of the theory, and
//!   the named pattern of t493 at
//!   same-head anywhere equations (below). An axiom whose expansion stops is matched as written,
//!   with the stop's reason: a recursive alias applied ([`Clause::RecursiveAliasApplied`],
//!   Outside) or a construct the expansion does not read ([`Clause::AliasExpansionUnread`]);
//! - claims: an axiom carrying `simplification{}()` is a claim, no sentence of the theory
//!   (kk:t217-simp-ens), and is passed;
//! - facts: an axiom [`stated_fact`] reads states one value, apart or one way; F3 written at a
//!   sort-parametric symbol states one way at every instance ([`parametric_one_way`]); a no-junk
//!   axiom (an `\or` of generators, below) states its sort's generators;
//! - rules: an axiom holding `\rewrites` at its top, and an equation, an axiom whose spine (the
//!   operands of `\and`, the right side of `\implies`) holds an `\equals` whose left operand is
//!   an application of a function symbol, one marked `function{}()` or declared
//!   `hooked-symbol` (or of a symbol marked `constructor{}()`, below);
//! - anywhere equations, whose left side an anywhere symbol heads: each evaluates its head as a
//!   function's equation does, so the symbol is evaluated, not constructor-like. Where both
//!   sides of one are headed by the same anywhere symbol, or its right side is a bare element
//!   variable, `injective{}()` on that symbol states nothing (k-rust-a8, 2026-12-09, "fixed
//!   attribute meanings", after Q21; the bare variable since DEEPREVIEW Q8 (a), 2026-12-11): that
//!   equation is listed as the repair [`Repair::SameHeadAnywhereInjective`]. The other anywhere
//!   equations keep the symbol's injectivity, with which they do not conflict;
//! - overload axioms, `symbol-overload{}(f(), g())` on the overload equation kompile writes for
//!   `f` and `g` (up to an injective renaming of its element variables: the axiom holds at every
//!   valuation, so their names are no part of it): a written fact. Q21(a) found the written facts
//!   beside the 89 real overload equations that cross sorts through `inj` to have a model, and
//!   nothing contradicts one unless `f` and `g` are stated apart: then it is the contradiction
//!   [`OVERLOAD_VS_NO_CONFUSION`] (Outside);
//! - `\top` overload axioms, `\top{S}() [symbol-overload{}(f{}(), g{}())]`, the axiom's one
//!   overload attribute, naming two different symbols, each declared once in the scope by a
//!   `symbol` sentence with no function, hook, injection, macro or alias mark, of one result sort:
//!   `\top` holds at every valuation, so the sentence states nothing and contradicts nothing. Its
//!   attribute names a family (kk:t407-overload-uncovered [ruling.kore] (2): the members are the
//!   attribute's arguments whatever the axiom's pattern, and coverage is what its left side
//!   writes, so a `\top` axiom covers no argument), and its members are out of the scope of
//!   kk:t396-ctor-attribute-alone's and kk:t401-inj-ctor-distinct's facts ([ruling.kore] (4) of
//!   each). No equation links the pair, so their facts are required (below).
//!
//! An overload axiom of another pattern or attribute form is unread (`overload`): an argument
//! with a sort argument, a function or hooked member, members of two sorts, one symbol named
//! twice, a second overload attribute, or an equation that is not kompile's.
//!
//! Every other axiom of the scope is unread ([`Clause::UnreadAxiom`]), among them the equations
//! headed by a symbol marked neither function nor constructor (`unmarked-equation`: whether the
//! text evaluates the symbol or equates two of its constructor terms is not read here).
//!
//! A sentence of kk:t100-ctor-unit (4)'s erratum form with sort parameters its pattern does not
//! use is read as the fact its pattern states (kk:t833-erratum-parametric-variant (2), (3);
//! [`variant_fact`]); beside its symbol's unit law it is [`Clause::VariantBesideUnitLaw`].
//!
//! The facts a ground step relies on, for each constructor-like symbol of the scope: a symbol
//! declared `symbol` with no `function{}()`, `sortInjection{}()`, `hook`, `macro`, `macro-rec`,
//! `alias` or `alias-rec` attribute, heading no anywhere equation, and not left unmarked at a
//! hooked sort. An anywhere symbol heading no anywhere equation (an overload's left side, say)
//! is constructor-like, with no constructor mark. Its application is matched against the
//! subject's, so a step relies on
//!
//! - its one value: a written F1 sentence (kk:t400-ctor-functional, one-value: the written
//!   sentence holds), or `functional{}()` (kk:t397-functional-attribute-alone, functional-axiom);
//! - its one way, where it takes arguments: a written F3 sentence (also at a sort-parametric
//!   symbol), `constructor{}()` (kk:t396-ctor-attribute-alone: no confusion with itself), or
//!   `injective{}()` (kk:t493-injective-attribute-alone);
//! - its being apart from each other constructor-like symbol of its result sort: a written F2
//!   sentence, or `constructor{}()` on both (t396: no confusion with the sort's other symbols
//!   that carry the attribute). A pair an overload axiom links is not required apart.
//!
//! At an overload member (a symbol an overload attribute names), `constructor{}()` states
//! neither its one way nor its apartness (t396's [ruling.kore] (4)), and what holds of a family's
//! terms is kk:t407-overload-uncovered's point (below). Nor is a member's overload equation beside
//! the attribute a contradiction: only a written F2 sentence makes it [`OVERLOAD_VS_NO_CONFUSION`].
//!
//! At every member, t407's decided default (overload-equal at a family closed under meets,
//! overload-equal-covered-only, which states nothing, otherwise) is the reading that may state the
//! facts the constructor attribute does not, and its subject is the family's constructor
//! productions whether or not they carry `constructor{}()`. The facts overload-equal would state
//! that no sentence writes are, marked or not: a member's one way, its being apart from another
//! member of its family (the classes of the pairs the overload attributes name; a pair a written
//! overload equation links is not required apart, a `\top` axiom's is), from a constructor of its
//! sort outside every family that carries `constructor{}()` and not `anywhere{}()`
//! (kk:t228-ctor-distinct (4)'s scope), and, at a member that only `\top` overload
//! axioms name, from the injected elements of each subsort of a sort that is not `SortK`.
//!
//! The checker reads the pick by the policy's closure test on sorts (`meet_closed`): at a
//! family it reads as closed under meets, overload-equal is the pick, and each such fact is
//! stated by an attribute under its decided default, the boundary's own inside condition
//! (k-rust-a8, 2026-12-12, on K233; counted in [`BoundaryReading::stated_by_t407`]). At a family
//! the test reads as not closed, or where the entry leaves open a point the test turns on (two
//! incomparable argument sorts with a common lower sort, members of two arities, two members at
//! one tuple below a third), or where the family is not wholly read (an unread overload axiom
//! names it, or a member is no constructor-like symbol declared once without sort parameters,
//! or carries a law or unit, or is at a sort on a cycle, or heads an operand of a written
//! equation other than the overload equations, which may disagree with overload-equal's facts and
//! is not read against them), each such fact is
//! [`Clause::OverloadMemberFact`] (Unjudged), never unstated: the decided default may state it.
//! A member of one family apart from a member of another is also an overload member fact where
//! both carry `constructor{}()`: overload-equal does not name that pair. A fact no reading of
//! t407 states stays [`Clause::UnstatedFact`]: a member apart from an unmarked symbol that is no
//! member, or from a member of another family where not both carry `constructor{}()`, or from an
//! injection at `SortK`.
//!
//! A fact neither written nor stated is [`Clause::UnstatedFact`] (Outside), unless an unread
//! axiom of the scope applies the symbol: that axiom may state the fact in a form the checker
//! does not read, so the fact is [`Clause::FactInUnreadAxiom`] (Unjudged) instead.
//!
//! No junk. A no-junk axiom `\or{S}(…)` lists the generators of `S` (its constructors, the
//! injections of its subsorts, and any other symbol of `S` it applies) and states that every
//! element of `S` is built by one of them; `constructor{}()` states the same with the sort's
//! marked symbols as generators (t396). Whether a ground step relies on a sort's no junk is not
//! a property of the text alone. A ground step from a constructor term matches it against rule
//! and equation left sides: one value, one way and apartness decide that match, and no junk
//! adds nothing, since the subject is already a generator's application. No junk is relied on
//! where the subject holds an application no generator heads (a function's that no equation
//! evaluates, an anywhere symbol's that its equation leaves) and the step's outcome depends on
//! which generator's element it is: that is a property of the start and the run. So the checker
//! does not decide it statically: a sort with a constructor-like symbol whose no junk is neither
//! written nor stated by the mark on every such symbol is [`Clause::NoJunkUnstated`]
//! (Unjudged), never Outside. Likewise a written no-junk axiom that omits a symbol marked
//! `constructor{}()` of its sort ([`Clause::NoJunkOmitsConstructor`], Unjudged): the attribute
//! and the sentence disagree only if the omitted symbol's elements cannot be among the listed
//! generators', which turns on injections and inhabited sorts not read here. A `\top` disjunct
//! makes the axiom state nothing; the sort is then read as having no written no junk.
//!
//! A constructor carrying `unit{}(e())` at kk:t100-ctor-unit [ruling.kore] (2)'s form, and no
//! other law, is the symbol t100's repair is about: K's text states its unit law, which makes its
//! no-confusion false, so no step relies on it (the repair withholds both t396's and t493's facts
//! there), and only its one value is required. At a (2) (i) shape ([`UnitShape::Void`]: no form of
//! the law is well sorted) the attribute states nothing, and the symbol is read as one without it
//! (k-rust-a8's ruling of 2026-12-11, Q4); so is one whose every unit attribute names a symbol
//! declared nowhere. At every other shape ((2) (ii), [`UnitShape::Other`]) whether a law holds is
//! open ([`Clause::UnitShapeOpen`], Unjudged), and only its one value is required. A
//! constructor-like symbol carrying `assoc`, `comm` or `idem` is equated by a law
//! kk:t406-ctor-algebraic-attribute adds, which the checker does not read
//! ([`Clause::LawOnConstructor`], Unjudged).
//!
//! A symbol marked `constructor{}()` that heads an operand of an equation of the theory (an
//! `\equals` on an axiom's spine, neither operand headed by a function or by an evaluated
//! anywhere symbol the attribute does not reach), is equated with another pattern while its
//! attribute states its no confusion: the attribute disagrees with the written sentence
//! ([`Clause::EquatedConstructor`], Outside). The symbol is one the attribute's facts reach
//! (kk:t396-ctor-attribute-alone, rule 5): no unit or law cell and no overload member. Its own
//! anywhere equations count. This is the site [`super::form_rewrites::kompile_shape`] refuses
//! (its `refuse_equated`).
//!
//! Injection facts. A ground step that builds or matches `inj{A, B}(t)` relies on the
//! injection's one value there, its one way, the triangle along chains, and its image being
//! apart from the sort's constructors and from other injections' images. The written text
//! states the one value at each pair the compiler writes a subsort axiom for (an F1 sentence
//! at that instance of `inj`), and no more. The rest is stated by the settled conventions of
//! kk:t399-inj-coherence-convention (the triangle at every chain of the subsort relation and
//! each injection one-to-one along it, which gives the one value at the pairs of the closure
//! too), kk:t401-inj-ctor-distinct (a constructor's elements apart from an injected subsort's;
//! two injections apart where their subsorts have no common lower sort) and
//! kk:t831-inj-ctor-common-lower (a constructor-built element of one subsort apart from
//! another's injected elements, common lower sort or not). Each is keyed by attributes the
//! text writes: the relation is the pairs the axioms' `subsort{A, B}()` attributes name,
//! closed under transitivity, and the injection is the one symbol declared `sortInjection{}()`
//! (t399 [ruling.kore] (4)). The checker reads them so, as facts an attribute states under a
//! settled ruling; [`BoundaryReading::subsort_pairs`] and [`BoundaryReading::apart_by_t401`]
//! count what they alone state. It reports where the conventions stop:
//!
//! - a second `sortInjection{}()` symbol ([`Clause::InjectionNotUnique`]): the conventions
//!   are read from the one injection, and with two the facts of each are not ruled
//!   (kk:t841-several-sort-injections);
//! - a `subsort{A, B}()` axiom that is not the F1 sentence of `inj{A, B}`
//!   ([`Clause::SubsortAxiomNotInjection`]): the attribute names a pair the sentence does not;
//! - a sentence of the theory (no claim, no repair, no unread axiom) applying `inj{A, B}` at
//!   concrete sorts the relation does not hold ([`Clause::InjectionOffRelation`]): there no
//!   sentence and no convention states anything of the injection (kk:t413-inj-no-subsort-pair);
//!   a pair the K text states and the compiler wrote no subsort axiom for is such a pair;
//! - a cycle of the relation ([`Clause::SubsortCycle`]): t401's scope leaves out a pair
//!   `S' < S` with `S` below or equal to `S'`;
//! - two incomparable sorts below a sort, with a common lower sort, each of which has elements
//!   of its own (not injected into it) that no production of t401's scope builds: a hooked
//!   sort, a sort of an anywhere symbol, an overload's argument, or a unit- or law-marked
//!   symbol, or a sort of a function's values whose no junk nothing states
//!   ([`Clause::InjectionsMeetUnruled`]): whether their injections meet at such elements
//!   is t831 (2)'s unruled point. By the triangle every injected element is the injection of an
//!   element of its own of some lower sort, and where one of the two is built in t401's scope,
//!   t831 (1) states it apart from the other's image;
//! - a written no-junk axiom that leaves out a subsort of its sort that no listed injection's
//!   sort is above ([`Clause::NoJunkOmitsSubsort`]): with t401, the subsort's injected elements
//!   are none of the listed generators', a contradiction where the subsort is inhabited, which
//!   is not read.
//!
//! None of these is Outside, on two grounds. Where the catalogue leaves the reading unruled (two
//! injections, a cycle, t831 (2)), the fact's reading is not settled, which is Unjudged by
//! definition. Where nothing states the fact (an injection off the relation, a no-junk axiom
//! against t401), the application concerned is not one of the text's values: the facts of a
//! constructor-like symbol are required (Outside where unstated) because every application of
//! it is a value, and whether two values are one element turns on them whatever the run; an
//! injection at a pair the relation does not hold builds no value any written sentence gives a
//! sort (in the real outputs it appears only in the premise of a generated sort predicate's
//! owise equation, `isSort32(K)` matching `K` against `kseq(inj{Sort32, KItem}(X), dotk)`), and
//! a step relies on it only where the run tries that sentence.
//!
//! A constructor-like symbol's apartness from the injected elements of each subsort of its sort
//! is required with its other facts: t401 (1) states it unless the symbol is out of t401's scope
//! (an anywhere symbol, a symbol of `SortK`), where a written F2 sentence must, else
//! [`Clause::UnstatedFact`] as for any constructor-like apartness (downgraded where an unread
//! axiom applies the symbol or the injection). A pair on a cycle is left to
//! [`Clause::SubsortCycle`]. An overload's
//! argument is linked to an injection by its written overload equation, which t401 (3) leaves
//! unruled and Q21(a) found consistent, and is not required apart; a member only `\top` overload
//! axioms name is linked to none, and its apartness is t407's point (above). A unit- or
//! law-marked symbol is not, as above.
//!
//! Evaluated symbols. A function symbol (`function{}()`, or a hooked symbol) is evaluated by its
//! equations or its hook, and a ground step relies on:
//!
//! - at most one value at each argument: `function{}()` states it
//!   (kk:t244-eq-many-valued-no-functional [ruling.kore] (5), settled). The right side of each
//!   equation is read for a form that may denote several elements, an `\or`, `\exists`,
//!   `\top`, set variable or fixpoint at a term position ([`Clause::ManyValuedRightSide`],
//!   Unjudged): with the bound it is a contradiction only where the alternatives are different
//!   elements, which is not read. An `\or` of branches guarded by a one-valued condition equal
//!   to `true` in one and `false` in the other (a lowered `#if`) is at most one element;
//! - at least one value, where its equations are total: a written F1 sentence,
//!   `functional{}()` (kk:t397-functional-attribute-alone) or `total{}()`
//!   (kk:t464-total-attribute-alone, at least one; with `function{}()` exactly one,
//!   kk:t465-total-with-function). A function with none of these is partial, and its
//!   application at an argument no equation fixes is kk:t13-fn-no-equation's point, decided
//!   (rest): no fact is left unstated, so nothing is required;
//! - equation coverage, likewise t13's: an argument no equation covers is no missing fact.
//!
//! That two equations of one function applying at one argument give different values is a
//! contradiction with `function{}()` that a ground run reaches and answers (no model); it is not
//! a fact left unstated, and it is not read statically.
//!
//! A function symbol of one argument or more that carries `anywhere{}()` (in
//! kk:t493-injective-attribute-alone's scope ((9) Key) where it also carries `injective{}()`, in
//! no entry's scope otherwise): a step that meets two of its applications the run leaves
//! unevaluated (a variable met twice, say) relies on its one way: a
//! written F3 sentence, or `injective{}()` under t493's default injectivity-unless-equated,
//! except at pattern (b), where the symbol heads both sides of one of its anywhere equations (an
//! equation on an axiom carrying the axiom attribute `anywhere{}()`) or the left side of one whose
//! right side is a bare element variable: there the equation equates its terms and the attribute
//! states nothing. No other default states it (kk:t801-injective-function-symbol (2) leaves
//! anywhere symbols out, kk:t818-kore-anywhere-apart (7) function symbols). Unstated, it is
//! [`Clause::EvaluatedFactUnstated`] (Unjudged): a missing fact of an evaluated symbol (K225,
//! k-rust-a8, 2026-12-12).
//!
//! An anywhere symbol heading an anywhere equation is evaluated at the arguments that equation
//! applies to, and there the step relies on the equation. At the arguments its equations leave,
//! its application is a value and a step relies on its one value (F1 or `functional{}()`), its
//! one way (F3, `injective{}()` unless a same-head equation repairs it, or `constructor{}()`) and
//! its being apart from its sort's other constructor-like and evaluated symbols and injected
//! subsorts: a written F2 sentence (t401 leaves anywhere productions out), `constructor{}()` on
//! both (kk:t396-ctor-attribute-alone's decided reading under rule 5 states both facts at a
//! symbol that heads a written equation, an anywhere one among them, as at one that heads none;
//! where the symbol's anywhere equation equates its term with another pattern, that is
//! [`Clause::EquatedConstructor`], as at any equation),
//! or kk:t818-kore-anywhere-apart's decided default, congruence-apart, where the symbol has
//! neither `function{}()` nor `constructor{}()` and heads the left side of an equation that
//! carries the axiom attribute `anywhere{}()`. That default states the symbol's terms one
//! element with another's where the congruence the anywhere equations generate relates them,
//! and apart where it does not; it is read where t818 (7) rules the pair:
//!
//! - apart from a constructor of its sort (marked, with no `unit`, `idem` or overload), or an
//!   injected subsort's elements (not `SortK`, on no cycle), outside the symbol's root class:
//!   the closure of its head under the root heads of the two sides of each anywhere equation
//!   and each written overload equation. No pair is apart so where an anywhere side may be any
//!   term: one with no head, or rooted at a function, hooked, macro or alias symbol, an
//!   overloaded symbol, or one carrying `unit` or `idem`;
//! - its one way, and apart from a constructor of its root class, where every anywhere
//!   equation carries the attribute and is built from variables, domain values and those
//!   symbols alone, with no requires: the congruence then rules every such pair.
//!
//! [`BoundaryReading::t818`] counts each. Two evaluated anywhere symbols are not read as
//! partners. A fact of
//! these neither written nor stated is [`Clause::EvaluatedFactUnstated`] (Unjudged): whether a
//! run meets the symbol at an argument its equations leave is a property of the start and the
//! run. A symbol of no argument with an equation whose premise is `\top` is evaluated at every
//! argument and needs none of them.
//!
//! What Inside leaves out: the ground start (the caller's clause); contradictions reached only
//! by evaluation (two equations at one argument, an `\or` right side's alternatives); and the
//! facts above that a run relies on only where it reaches them, which are Unjudged reasons, not
//! Inside, wherever the text leaves them unstated.

use std::collections::{BTreeMap, BTreeSet};

use super::alias_expansion::Stop;
use super::ast::VariableKind;
use super::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol};
use super::canonical::renamed_by_first_occurrence;
use super::errata::{Declarations, Erratum, HeldOpen, held_open, matching_with_stop};
use super::form_rewrites::{OVERLOAD_VS_NO_CONFUSION, equated_sites, overload_equation_declared};
use super::query::{applied_symbols, attribute, sentence_attributes};
use super::stated_facts::{
    StatedFact, StatedFacts, parametric_one_way, passed_silence, stated_fact, stated_facts_of,
    variant_fact,
};
use super::unit_law::{UnitShape, unit_shape};

/// The verdict on a text's scope ([`kompile_boundary`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Every clause the checker reads holds, and it reads every axiom of the scope (see the
    /// module documentation for what it leaves to the caller and the run).
    Inside,
    /// A clause of the decided boundary fails: each reason's clause is an Outside one
    /// ([`Clause::is_outside`]).
    Outside(Vec<Reason>),
    /// No clause is seen to fail, and the checker does not read all of the scope: each reason's
    /// clause is an Unjudged one. A limit of the checker, not a verdict on the text.
    Unjudged(Vec<Reason>),
}

impl Verdict {
    /// `inside`, `outside` or `unjudged`.
    #[must_use]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Inside => "inside",
            Self::Outside(_) => "outside",
            Self::Unjudged(_) => "unjudged",
        }
    }
}

/// One fact a ground step relies on of a constructor-like symbol.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Fact {
    OneValue,
    OneWay,
    Apart,
}

impl Fact {
    /// `one-value`, `one-way` or `apart`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::OneValue => "one-value",
            Self::OneWay => "one-way",
            Self::Apart => "apart",
        }
    }
}

/// The clause a [`Reason`] names.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Clause {
    /// Outside: a fact a ground step relies on is neither written as a sentence nor stated by
    /// an attribute under its decided default.
    UnstatedFact(Fact),
    /// Outside: a symbol marked `constructor{}()`, whose attribute states its no confusion, is
    /// equated with another pattern by an equation of the theory: the attribute disagrees with
    /// the written sentence.
    EquatedConstructor,
    /// Outside: an overload equation `f(…) = g(…)` beside a statement that `f` and `g` are
    /// apart, an unrepaired contradiction ([`OVERLOAD_VS_NO_CONFUSION`]). As
    /// [`super::form_rewrites::ShapeContradiction`], it over-approximates: whether `g`'s
    /// argument sorts are inhabited is not tested.
    OverloadVsNoConfusion,
    /// Outside: an axiom applies a recursive alias, one reached again from its own right side
    /// ([`super::alias_expansion::Stop::Recursive`]). What its application denotes is
    /// kk:t481-recursive-alias's open point, and under its decided default (undefined) the axiom
    /// leaves the module no theory, so no step of the text has a value to owe. The axiom's
    /// expansion stops, so it is matched against the errata as written, as kore.k keeps it. The
    /// reason's symbols are the recursive alias.
    RecursiveAliasApplied,
    /// Unjudged: an axiom's alias expansion stops at a construct the expansion does not read
    /// ([`super::alias_expansion::Stop::Unread`]): an associative chain at an alias that is not
    /// binary (kk:t691-assoc-chain (3)(a), not ruled), or an expansion past its size limit. The
    /// axiom is matched against the errata as written. The reason's symbols are the alias, where
    /// one is named, then the construct.
    AliasExpansionUnread,
    /// Unjudged: an axiom of a form the checker does not read, named by `form`: `overload`
    /// (neither the overload equation kompile writes nor a `\top` overload axiom the checker reads), `unmarked-equation`, `parametric-variant` (kk:t833's variant whose pattern no fact form reads), or the connective at the axiom's top (`or`,
    /// `forall`, …), followed, where the axiom's spine reaches an `\equals`, by the connective
    /// of its left operand (`implies>equals(ceil)`, a function's domain axiom).
    UnreadAxiom { form: String },
    /// Unjudged: a fact neither written in a form read nor stated by an attribute, of a symbol
    /// an unread axiom applies (the reason's `symbols` end with that axiom's position as
    /// `module#index`): the unread axiom may state it.
    FactInUnreadAxiom(Fact),
    /// Unjudged: an F1 sentence states the one value of a sort-parametric symbol at some of its
    /// instances only, and which instances a ground step reaches is not read here.
    OneValueAtSomeInstances,
    /// Unjudged: a constructor-like symbol carries `assoc`, `comm` or `idem`, whose law equates
    /// its applications; the law is not read here.
    LawOnConstructor,
    /// Unjudged: a sentence of kk:t100-ctor-unit [ruling.kore] (4)'s erratum form written with
    /// sort parameters its pattern does not use (kk:t833-erratum-parametric-variant), at a symbol
    /// whose unit law holds. The sentence states its pattern, a fact read with the others ((2),
    /// (3)); beside the law the text has no model where (5)'s steps have an element (an element
    /// of the symbol's sort that is no element of the unit, or of an application of `d`), which
    /// is not read here. The reason's symbols are the law's symbol.
    VariantBesideUnitLaw,
    /// Unjudged: a fact of an overload member (a symbol an overload attribute names) that no
    /// written sentence states, nor `injective{}()` for its one way. kk:t396-ctor-attribute-alone
    /// states no member's no confusion; kk:t407-overload-uncovered's decided default may state it
    /// at the arguments no more specific member covers, at a family the checker does not read as
    /// closed under meets (or across two families). The
    /// reason's symbols are the member and, for [`Fact::Apart`], the symbol it is not seen apart
    /// from.
    OverloadMemberFact(Fact),
    /// Unjudged: a constructor-like symbol carries `unit{}()` at a declaration of a shape
    /// kk:t100-ctor-unit [ruling.kore] (2) leaves open ([`UnitShape::Other`]: (ii), where some
    /// form of the law is well sorted but none is (2)'s, and the shapes of (i) its sufficient
    /// condition does not place). Whether a law equates the symbol's applications is not ruled
    /// (kore.k's ticket KK-UNIT-SHAPE), so neither are its one way and apartness.
    UnitShapeOpen,
    /// Unjudged: a sort with a constructor-like symbol has no no-junk statement: no no-junk
    /// axiom lists its generators, and not every constructor-like symbol of it carries
    /// `constructor{}()` (t396). Whether a ground step relies on the sort's no junk depends on
    /// the run (see the module documentation), so this is no verdict. The reason's symbols are
    /// the sort's, then the symbols without the mark.
    NoJunkUnstated,
    /// Unjudged: a written no-junk axiom of a sort omits a symbol of the sort that carries
    /// `constructor{}()`, which t396 makes one of the sort's generators. Whether the two
    /// contradict depends on the injections and the inhabited sorts, not read here.
    NoJunkOmitsConstructor,
    /// Unjudged: the scope declares more than one symbol marked `sortInjection{}()`. The
    /// conventions of kk:t399-inj-coherence-convention and kk:t401-inj-ctor-distinct are read
    /// from the one injection a text declares; with several, which facts each has is not ruled
    /// (kk:t841-several-sort-injections). The reason's symbols are the injections.
    InjectionNotUnique,
    /// Unjudged: an axiom carrying `subsort{A, B}()` is not the one-value sentence of
    /// `inj{A, B}`: the attribute names a pair of the subsort relation that the sentence does
    /// not write. The reason's symbols are `A` and `B`.
    SubsortAxiomNotInjection,
    /// Unjudged: a sentence of the theory applies the injection at a pair `A, B` that the
    /// written subsort relation (closed under transitivity) does not hold. There no sentence and
    /// no convention states the injection's one value, one way or apartness
    /// (kk:t413-inj-no-subsort-pair); a step relies on them only where it builds or matches that
    /// application. The reason's symbols are the injection, `A` and `B`.
    InjectionOffRelation,
    /// Unjudged: the written subsort relation has a cycle. kk:t401-inj-ctor-distinct's scope
    /// leaves out a pair `S' < S` with `S` below or equal to `S'`, so its apartness facts are
    /// not stated along the cycle. The reason's symbols are the sorts on cycles.
    SubsortCycle,
    /// Unjudged: two subsorts `S1`, `S2` of a sort `S` have a common lower sort, and `S1` has
    /// elements no production in kk:t401-inj-ctor-distinct's scope builds (a hooked sort's, or
    /// a symbol's that the scope leaves out). Whether `inj{S1, S}` and `inj{S2, S}` meet at
    /// those elements is not ruled (kk:t831-inj-ctor-common-lower (2)). The reason's symbols
    /// are `S`, `S1` and `S2`.
    InjectionsMeetUnruled,
    /// Unjudged: a written no-junk axiom of a sort leaves out a subsort the written relation
    /// puts below it, and no listed injection's sort is above that subsort. The injected
    /// elements of the subsort are apart from the listed constructors (kk:t401-inj-ctor-distinct),
    /// so the two contradict where the subsort is inhabited, which is not read here. The
    /// reason's symbols are the sort, then the subsorts left out.
    NoJunkOmitsSubsort,
    /// Unjudged: a fact of an evaluated anywhere symbol (one heading an anywhere equation) is
    /// neither written nor stated. A step relies on it only at arguments the symbol's equations
    /// leave, where its application is a value; whether a run reaches one is a property of the
    /// start and the run. The reason's symbols are the symbol and, for [`Fact::Apart`], the
    /// symbols or injections (`inj{S', S}`) it is not seen apart from.
    EvaluatedFactUnstated(Fact),
    /// Unjudged: an equation of an evaluated symbol has a right side that may denote several
    /// elements by its form (an `\or`, `\exists`, `\top`, set variable or fixpoint at a term
    /// position). With the symbol's at-most-one bound (`function{}()`, kk:t244-eq-many-valued-no-
    /// functional) it is a contradiction only where the alternatives are different elements,
    /// which is not read here. The reason's symbols are the head, and the form.
    ManyValuedRightSide,
    /// Unjudged: the main module is not in the definition.
    MainModuleAbsent,
    /// Unjudged: a module of the scope imports a module the definition does not hold.
    ImportAbsent,
}

impl Clause {
    /// Whether the clause is a failure of the boundary (else a limit of the checker).
    #[must_use]
    pub fn is_outside(&self) -> bool {
        matches!(
            self,
            Self::UnstatedFact(_)
                | Self::EquatedConstructor
                | Self::OverloadVsNoConfusion
                | Self::RecursiveAliasApplied
        )
    }

    /// The clause's name in reports.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::UnstatedFact(_) => "unstated-fact",
            Self::EquatedConstructor => "equated-constructor",
            Self::OverloadVsNoConfusion => OVERLOAD_VS_NO_CONFUSION,
            Self::RecursiveAliasApplied => "recursive-alias-applied",
            Self::AliasExpansionUnread => "alias-expansion-unread",
            Self::UnreadAxiom { .. } => "unread-axiom",
            Self::FactInUnreadAxiom(_) => "fact-in-unread-axiom",
            Self::OneValueAtSomeInstances => "one-value-at-some-instances",
            Self::LawOnConstructor => "law-on-constructor",
            Self::UnitShapeOpen => "unit-shape-open",
            Self::VariantBesideUnitLaw => "variant-beside-unit-law",
            Self::OverloadMemberFact(_) => "overload-member-fact",
            Self::NoJunkUnstated => "no-junk-unstated",
            Self::NoJunkOmitsConstructor => "no-junk-omits-constructor",
            Self::InjectionNotUnique => "injection-not-unique",
            Self::SubsortAxiomNotInjection => "subsort-axiom-not-injection",
            Self::InjectionOffRelation => "injection-off-relation",
            Self::SubsortCycle => "subsort-cycle",
            Self::InjectionsMeetUnruled => "injections-meet-unruled",
            Self::NoJunkOmitsSubsort => "no-junk-omits-subsort",
            Self::EvaluatedFactUnstated(_) => "evaluated-fact-unstated",
            Self::ManyValuedRightSide => "many-valued-right-side",
            Self::MainModuleAbsent => "main-module-absent",
            Self::ImportAbsent => "import-absent",
        }
    }

    /// The fact the clause is about, if any.
    #[must_use]
    pub fn fact(&self) -> Option<Fact> {
        match self {
            Self::UnstatedFact(fact)
            | Self::FactInUnreadAxiom(fact)
            | Self::OverloadMemberFact(fact)
            | Self::EvaluatedFactUnstated(fact) => Some(*fact),
            _ => None,
        }
    }

    /// The unread axiom's form, for [`Self::UnreadAxiom`].
    #[must_use]
    pub fn form(&self) -> Option<&str> {
        match self {
            Self::UnreadAxiom { form } => Some(form),
            _ => None,
        }
    }
}

/// One reason for a verdict: the sentence it is at and the clause.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Reason {
    /// The module of the sentence.
    pub module: String,
    /// The sentence's position among its module's sentences, from 0, every kind counted; `None`
    /// only for [`Clause::MainModuleAbsent`]. For a fact, the symbol's declaration.
    pub sentence: Option<usize>,
    pub clause: Clause,
    /// The symbols the reason is about: the symbol and, for [`Fact::Apart`], the others of its
    /// sort it is not seen apart from; the equated constructor; the overload's `f` and `g`.
    pub symbols: Vec<String>,
}

/// A sentence set aside as a repair: it states nothing the boundary reads, and contradicts
/// nothing.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Repair {
    /// A compiler erratum [`super::errata::matching_in`] names (t35, t100, t446), read as its
    /// aliases expand it.
    Erratum(Erratum),
    /// A held-open sentence [`super::errata::held_open`] names (kk:t207-hook-result-sort (3)):
    /// held out of the text's theory, each reading adding back what it states.
    HeldOpen(HeldOpen),
    /// The named pattern of t493 at same-head anywhere equations (k-rust-a8, 2026-12-09, after
    /// Q21): an anywhere equation whose two sides are headed by the same anywhere symbol, or
    /// whose right side is a bare element variable (DEEPREVIEW Q8 (a), 2026-12-11: such an
    /// equation equates the symbol's applications with other terms as much as a same-head one,
    /// as at t491's kompiled `idx(X0, X1) = VarE`). There, `injective{}()` on the left side's
    /// symbol states nothing, so the injectivity it would state does not meet the equation. The
    /// repair is listed at the equation.
    SameHeadAnywhereInjective,
}

impl Repair {
    /// The erratum's catalogue id, or `t493-same-head-anywhere` for the named pattern.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::Erratum(erratum) => erratum.id(),
            Self::HeldOpen(held) => held.id(),
            Self::SameHeadAnywhereInjective => "t493-same-head-anywhere",
        }
    }
}

/// What [`boundary_reading`] found in a text's scope.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BoundaryReading {
    /// The modules of the scope, in the order the definition writes them.
    pub scope: Vec<String>,
    /// The Outside reasons, in module and sentence order.
    pub outside: Vec<Reason>,
    /// The Unjudged reasons, in module and sentence order.
    pub unjudged: Vec<Reason>,
    /// Each sentence set aside as a repair: its module, position and repair.
    pub repairs: Vec<(String, usize, Repair)>,
    /// The pairs of the written subsort relation, closed under transitivity: at each, the
    /// injection's one way is stated by kk:t399-inj-coherence-convention alone.
    pub subsort_pairs: usize,
    /// The pairs of a constructor-like symbol and a subsort of its sort that
    /// kk:t401-inj-ctor-distinct (1) alone states apart.
    pub apart_by_t401: usize,
    /// The overload members' facts that kk:t407-overload-uncovered's decided default alone
    /// states, at the families its closure test reads as closed under meets (overload-equal):
    /// a member's one way, its being apart from another member of its family or from a
    /// constructor outside every family, and, at a member no written overload equation names, from
    /// an injected subsort's elements.
    pub stated_by_t407: usize,
    /// The facts of evaluated anywhere symbols that kk:t818-kore-anywhere-apart's decided
    /// default (congruence-apart) alone states.
    pub t818: T818Counts,
}

/// What kk:t818-kore-anywhere-apart's decided default alone states in a text, counted.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct T818Counts {
    /// The pairs of an evaluated anywhere symbol and a constructor of its sort or an injected
    /// subsort whose root heads are in different classes of the anywhere equations.
    pub apart_by_class: usize,
    /// The pairs of such a symbol and a constructor of its root class, ruled by the
    /// congruence the anywhere equations generate (every equation in t818 (7)'s first scope).
    pub apart_by_congruence: usize,
    /// The symbols whose one way the congruence rules so.
    pub one_way: usize,
}

impl BoundaryReading {
    /// The verdict: Outside where any Outside reason is found, else Unjudged where any
    /// Unjudged reason is, else Inside.
    #[must_use]
    pub fn verdict(&self) -> Verdict {
        if !self.outside.is_empty() {
            Verdict::Outside(self.outside.clone())
        } else if !self.unjudged.is_empty() {
            Verdict::Unjudged(self.unjudged.clone())
        } else {
            Verdict::Inside
        }
    }
}

/// The verdict on the part of `definition` reached from `main_module` by its imports
/// ([`boundary_reading`]'s verdict; see the module documentation).
#[must_use]
pub fn kompile_boundary(definition: &Definition, main_module: &str) -> Verdict {
    boundary_reading(definition, main_module).verdict()
}

const FUNCTION: &str = "function";
const CONSTRUCTOR: &str = "constructor";
const FUNCTIONAL: &str = "functional";
const INJECTIVE: &str = "injective";
const ANYWHERE: &str = "anywhere";
const SIMPLIFICATION: &str = "simplification";
const SYMBOL_OVERLOAD: &str = "symbol-overload";
const UNIT: &str = "unit";
const SORT_INJECTION: &str = "sortInjection";
const SUBSORT: &str = "subsort";
/// The sort of K sequences, which kk:t401-inj-ctor-distinct's scope leaves out.
const SORT_K: &str = "SortK";
/// The hooked Boolean sort, whose two literals a conditional right side tests.
const SORT_BOOL: &str = "SortBool";
/// Marks of a symbol that is no constructor: its applications are evaluated (a hook, an
/// injection, a macro or an alias).
const NOT_CONSTRUCTOR_MARKS: [&str; 7] = [
    "hook",
    "sortInjection",
    "macro",
    "macro-rec",
    "alias",
    "alias-rec",
    FUNCTION,
];
/// Laws of kk:t406-ctor-algebraic-attribute that equate a symbol's applications.
const LAW_MARKS: [&str; 3] = ["assoc", "comm", "idem"];

/// The modules of `definition` reached from `main_module` by imports, with a reason for each
/// import of a module the definition does not hold.
fn import_closure<'d>(
    definition: &'d Definition,
    main_module: &str,
    unjudged: &mut Vec<Reason>,
) -> Vec<&'d Module> {
    let by_name: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let Some(main) = by_name.get(main_module) else {
        unjudged.push(Reason {
            module: main_module.to_owned(),
            sentence: None,
            clause: Clause::MainModuleAbsent,
            symbols: Vec::new(),
        });
        return Vec::new();
    };
    let mut reached = BTreeSet::from([main.name.as_str()]);
    let mut pending = vec![*main];
    while let Some(module) = pending.pop() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Import { module: target, .. } = sentence else {
                continue;
            };
            match by_name.get(target.as_str()) {
                Some(imported) => {
                    if reached.insert(target.as_str()) {
                        pending.push(imported);
                    }
                }
                None => unjudged.push(Reason {
                    module: module.name.clone(),
                    sentence: Some(index),
                    clause: Clause::ImportAbsent,
                    symbols: vec![target.clone()],
                }),
            }
        }
    }
    definition
        .modules
        .iter()
        .filter(|module| reached.contains(module.name.as_str()))
        .collect()
}

/// The `\equals` on `pattern`'s spine, each as its two operands: the operands of `\and` and
/// the right side of `\implies`, as [`equated_sites`] walks it.
fn spine_equations(pattern: &Pattern) -> Vec<(&Pattern, &Pattern)> {
    let mut equations = Vec::new();
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, right, .. } => equations.push((&**left, &**right)),
            _ => {}
        }
    }
    equations
}

/// The left operands' heads of the `\equals` on `pattern`'s spine ([`spine_equations`]).
fn equation_heads(pattern: &Pattern) -> Vec<&str> {
    spine_equations(pattern)
        .into_iter()
        .filter_map(|(left, _)| head(left))
        .collect()
}

/// The symbol heading `pattern`: an application's, or that of the one operand of an `\and`
/// whose other operands are all `\top`.
fn head(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        Pattern::And { arguments, .. } => {
            let mut rest = arguments
                .iter()
                .filter(|operand| !matches!(operand, Pattern::Top { .. }));
            match (rest.next(), rest.next()) {
                (Some(only), None) if arguments.len() > 1 => head(only),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether `pattern` is a bare element variable: the variable itself, or the one operand of an
/// `\and` whose other operands are all `\top`, read as [`head`] reads a side.
fn bare_variable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Variable(variable) => variable.kind == VariableKind::Element,
        Pattern::And { arguments, .. } => {
            let mut rest = arguments
                .iter()
                .filter(|operand| !matches!(operand, Pattern::Top { .. }));
            match (rest.next(), rest.next()) {
                (Some(only), None) if arguments.len() > 1 => bare_variable(only),
                _ => false,
            }
        }
        _ => false,
    }
}

/// The symbols a fact names.
fn fact_symbols(fact: &StatedFact) -> Vec<&str> {
    match fact {
        StatedFact::OneValue(symbol)
        | StatedFact::OneWay(symbol)
        | StatedFact::OneValueAt { symbol, .. } => vec![symbol.as_str()],
        StatedFact::Apart(f, g) => vec![f.as_str(), g.as_str()],
    }
}

/// One generator a no-junk axiom lists.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Generator {
    /// The applications of a symbol of the sort, to every argument.
    Symbol(String),
    /// The injections of a subsort.
    Injection(Sort),
}

/// What one no-junk axiom of a sort states.
enum NoJunk {
    /// Every element is one of these generators' applications.
    Listed(BTreeSet<Generator>),
    /// A `\top` disjunct: every element is an element, which states nothing.
    Vacuous,
}

/// The sort and the generators of `sentence` when it is a no-junk axiom as kompile writes one:
/// `axiom{} \or{S}(G1, ..., Gn)`, each `Gi` `\bottom{S}()`, `\top{S}()` (then nothing is
/// stated) or a generator: `\exists{S}(X1:S1, ... \exists{S}(Xm:Sm, g(X1, ..., Xm)))`, every
/// bound variable an element variable, pairwise different, each an argument once, `g` either a
/// symbol declared once without sort parameters at result sort `S`, or the sort injection
/// (declared `sortInjection{}()`) applied at `{Sub, S}`. It states that every element of `S` is
/// an application of one of the generators (introduction-to-matching-logic.tex:987-1027): the
/// `\exists` makes each disjunct the image of its generator.
fn no_junk_of<'s>(
    declarations: &Declarations<'_>,
    sentence: &'s Sentence,
) -> Option<(&'s Sort, NoJunk)> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let Pattern::Or { sort, arguments } = pattern.as_ref() else {
        return None;
    };
    if !parameters.is_empty() || !matches!(sort, Sort::Application { .. }) {
        return None;
    }
    let mut generators = BTreeSet::new();
    let mut vacuous = false;
    for disjunct in arguments {
        match disjunct {
            Pattern::Bottom { sort: at } if at == sort => {}
            Pattern::Top { sort: at } if at == sort => vacuous = true,
            _ => {
                generators.insert(generator(declarations, sort, disjunct)?);
            }
        }
    }
    Some((
        sort,
        if vacuous {
            NoJunk::Vacuous
        } else {
            NoJunk::Listed(generators)
        },
    ))
}

/// The generator `disjunct` of a no-junk axiom at `sort` is ([`no_junk_of`]).
fn generator(
    declarations: &Declarations<'_>,
    sort: &Sort,
    disjunct: &Pattern,
) -> Option<Generator> {
    let mut bound = BTreeSet::new();
    let mut node = disjunct;
    while let Pattern::Exists {
        sort: at,
        variable,
        body,
    } = node
    {
        if at != sort || variable.kind != VariableKind::Element || !bound.insert(&variable.name) {
            return None;
        }
        node = body;
    }
    let Pattern::Application { symbol, arguments } = node else {
        return None;
    };
    let mut used = BTreeSet::new();
    let exact = arguments.len() == bound.len()
        && arguments.iter().all(|argument| {
            matches!(argument, Pattern::Variable(variable)
                if variable.kind == VariableKind::Element
                    && bound.contains(&variable.name)
                    && used.insert(&variable.name))
        });
    if !exact {
        return None;
    }
    let (declared, result_sort, attributes) = declarations.sole(&symbol.name)?;
    match symbol.sort_parameters.as_slice() {
        [] if declared.sort_parameters.is_empty() && result_sort == sort => {
            Some(Generator::Symbol(symbol.name.clone()))
        }
        [sub, target] if target == sort && has(attributes, "sortInjection") => {
            Some(Generator::Injection(sub.clone()))
        }
        _ => None,
    }
}

/// An unread axiom's form: the connective at its top and, where its spine (as
/// [`equation_heads`] walks it) reaches an `\equals`, the connective of that equation's left
/// operand, as `implies>equals(ceil)`.
fn unread_form(pattern: &Pattern) -> String {
    let top = connective(pattern);
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, .. } => {
                return format!("{top}>equals({})", connective(left));
            }
            _ => {}
        }
    }
    top.to_owned()
}

/// The name of the connective at `pattern`'s top.
fn connective(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::String(_) => "string",
        Pattern::Variable(_) => "variable",
        Pattern::Application { .. } | Pattern::AssociativeApplication { .. } => "application",
        Pattern::Top { .. } => "top",
        Pattern::Bottom { .. } => "bottom",
        Pattern::And { .. } => "and",
        Pattern::Or { .. } => "or",
        Pattern::Not { .. } => "not",
        Pattern::Next { .. } => "next",
        Pattern::Implies { .. } => "implies",
        Pattern::Iff { .. } => "iff",
        Pattern::Rewrites { .. } => "rewrites",
        Pattern::Exists { .. } => "exists",
        Pattern::Forall { .. } => "forall",
        Pattern::Mu { .. } => "mu",
        Pattern::Nu { .. } => "nu",
        Pattern::Ceil { .. } => "ceil",
        Pattern::Floor { .. } => "floor",
        Pattern::Equals { .. } => "equals",
        Pattern::In { .. } => "in",
        Pattern::DomainValue { .. } => "dv",
    }
}

fn has(attributes: &Attributes, key: &str) -> bool {
    attribute(attributes, key).is_some()
}

/// The symbol names an overload attribute `symbol-overload{}(f(), g())` writes, `f` first.
fn overload_pair(attributes: &Attributes) -> Option<(&str, &str)> {
    let Some(Pattern::Application { arguments, .. }) = attribute(attributes, SYMBOL_OVERLOAD)
    else {
        return None;
    };
    match arguments.as_slice() {
        [
            Pattern::Application { symbol: f, .. },
            Pattern::Application { symbol: g, .. },
        ] => Some((f.name.as_str(), g.name.as_str())),
        _ => None,
    }
}

/// What an overload axiom (an axiom carrying `symbol-overload{}()`) is read as.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OverloadAxiom {
    /// Kompile's overload equation `f(…) = g(…)`, up to the names of its variables: a written
    /// fact linking the pair at the arguments its left side covers.
    Equation,
    /// `\top{S}()` naming one family of two constructor-like members: states nothing.
    Top,
    /// Another pattern or attribute form: not read.
    Unread,
}

/// Whether an overload attribute, on a `\top` axiom, names one family the checker reads: the one
/// overload attribute of its axiom, with two arguments `f{}()` and `g{}()` (no sort argument, no
/// argument), `f` not `g`, each declared once in the scope by a `symbol` sentence, with no
/// `function{}()`, hook, injection, macro or alias mark, of one result sort. Such a pair is
/// kk:t407-overload-uncovered's subject: two constructor productions of one family
/// ([ruling.kore] (2): the members are the attribute's arguments whatever the pattern applies,
/// and coverage is what the axiom's left side writes, so a `\top` axiom covers nothing). Another
/// form (an argument with a sort argument, a function member, members of two sorts) is left
/// unread.
fn top_overload_family(attributes: &Attributes, symbols: &[Declared<'_>]) -> bool {
    let Some(Pattern::Application { arguments, .. }) = attribute(attributes, SYMBOL_OVERLOAD)
    else {
        return false;
    };
    let member = |argument: &Pattern| match argument {
        Pattern::Application { symbol, arguments }
            if symbol.sort_parameters.is_empty() && arguments.is_empty() =>
        {
            let mut declared = symbols
                .iter()
                .filter(|declared| declared.name == symbol.name);
            match (declared.next(), declared.next()) {
                (Some(declared), None)
                    if !NOT_CONSTRUCTOR_MARKS
                        .iter()
                        .any(|mark| has(declared.attributes, mark)) =>
                {
                    Some(declared)
                }
                _ => None,
            }
        }
        _ => None,
    };
    match arguments.as_slice() {
        [f, g] => match (member(f), member(g)) {
            (Some(f), Some(g)) => f.name != g.name && f.result_sort == g.result_sort,
            _ => false,
        },
        _ => false,
    }
}

/// The representative of `name`'s class in a union of overload pairs (`name` where it has none).
fn family_root<'a>(family: &BTreeMap<&'a str, &'a str>, name: &'a str) -> &'a str {
    let mut name = name;
    while let Some(&up) = family.get(name).filter(|&&up| up != name) {
        name = up;
    }
    name
}

/// The meet of two sorts in the written subsort relation, as kk:t407-overload-uncovered's
/// closure test reads it ([`meet_closed`]).
enum SortMeet<'s> {
    /// The two sorts are one, or one is below the other: the lower.
    Sort(&'s Sort),
    /// The two are incomparable and have no common lower sort: no element is injected from both
    /// (kk:t401-inj-ctor-distinct (2), two injections apart where their subsorts have no common
    /// lower sort), so no argument is at both.
    Empty,
    /// The two are incomparable with a common lower sort: the entry does not say what the meet
    /// of such sorts is, and whether their elements meet outside the lower sorts' images is
    /// kk:t831-inj-ctor-common-lower (2)'s unruled point.
    Open,
}

fn sort_meet<'s>(relation: &SubsortRelation<'_>, a: &'s Sort, b: &'s Sort) -> SortMeet<'s> {
    if a == b || relation.holds(a, b) {
        SortMeet::Sort(a)
    } else if relation.holds(b, a) {
        SortMeet::Sort(b)
    } else if relation.below(a).any(|lower| relation.holds(lower, b)) {
        SortMeet::Open
    } else {
        SortMeet::Empty
    }
}

/// Whether kk:t407-overload-uncovered's decided default (registry row
/// overload-uncovered-arguments, policy meet-closed-family) reads the family of `members`, each a
/// member's result sort and argument sorts, as closed under meets, its pick then overload-equal;
/// `false` where the family is not closed (the pick overload-equal-covered-only, which states
/// nothing) and where the entry leaves open a point the test turns on.
///
/// The test reads sorts alone (the entry's [default] reason). A production is a more specific
/// overload of another where its sort tuple, result and arguments, is below the other's
/// ([ruling] (1)), and in a family closed under meets every term at arguments no more specific
/// overload covers has one most specific production, which overload-equal's distinctness rests
/// on (the [default] reason, against Q(Exp, Exp) beside L(Int, Exp) and R(Exp, Int) with no
/// production at (Int, Int)). So for every two members the meet of their sort tuples, taken at
/// each position, must be the tuple of a member: at a position where one sort is below or equal
/// to the other, the lower. Where the two are incomparable with no common lower sort at some
/// position, nothing is at both (kk:t401-inj-ctor-distinct (2)), and the pair needs no member.
/// Left open, and so not read as closed:
///
/// - two incomparable sorts with a common lower sort at a position ([`SortMeet::Open`]);
/// - members of different arities;
/// - two members at one tuple with a member strictly above that tuple: by the restriction the
///   upper member's term at an argument of the lower tuple is the term of each, so neither is
///   the one most specific production there, and overload-equal's distinctness of the two
///   would misdescribe the family, as at the [default] reason's example.
///
/// Two members at one tuple with nothing above it are closed at their one tuple (K175: neither is
/// a more specific overload of the other, `below` being strict, so every argument of each is
/// uncovered).
fn meet_closed(relation: &SubsortRelation<'_>, members: &[(&Sort, &[Sort])]) -> bool {
    let tuples: Vec<Vec<&Sort>> = members
        .iter()
        .map(|(result, arguments)| std::iter::once(*result).chain(arguments.iter()).collect())
        .collect();
    let below_or_equal = |lower: &[&Sort], upper: &[&Sort]| {
        lower
            .iter()
            .zip(upper)
            .all(|(l, u)| l == u || relation.holds(l, u))
    };
    for (i, p) in tuples.iter().enumerate() {
        for q in &tuples[i + 1..] {
            if p.len() != q.len() {
                return false;
            }
            if p == q {
                if tuples
                    .iter()
                    .any(|upper| upper != p && below_or_equal(p, upper))
                {
                    return false;
                }
                continue;
            }
            let meets: Vec<SortMeet<'_>> = p
                .iter()
                .zip(q)
                .map(|(a, b)| sort_meet(relation, a, b))
                .collect();
            if meets.iter().any(|meet| matches!(meet, SortMeet::Empty)) {
                continue;
            }
            let Some(meet) = meets
                .iter()
                .map(|meet| match meet {
                    SortMeet::Sort(sort) => Some(*sort),
                    _ => None,
                })
                .collect::<Option<Vec<&Sort>>>()
            else {
                return false;
            };
            if !tuples.contains(&meet) {
                return false;
            }
        }
    }
    true
}

/// A symbol declaration of the scope, as the requirements read it.
struct Declared<'d> {
    module: &'d str,
    sentence: usize,
    name: &'d str,
    arity: usize,
    result_sort: &'d Sort,
    attributes: &'d Attributes,
}

/// How an axiom of the scope is read.
enum Read {
    /// Set aside, or read: a repair, a claim, a fact, a rule or an equation.
    Judged,
    /// Not read, with its form.
    Unread(String),
}

/// What [`kompile_boundary`] reads in the part of `definition` reached from `main_module`, with
/// every reason found, Outside and Unjudged both (see the module documentation).
#[must_use]
pub fn boundary_reading(definition: &Definition, main_module: &str) -> BoundaryReading {
    let mut reading = BoundaryReading::default();
    let scope = import_closure(definition, main_module, &mut reading.unjudged);
    reading.scope = scope.iter().map(|module| module.name.clone()).collect();
    if scope.is_empty() {
        return reading;
    }
    let declarations = Declarations::indexed(definition)
        .with_subsort_scope(scope.iter().map(|module| module.name.clone()));

    // The symbol declarations of the scope.
    let mut symbols: Vec<Declared<'_>> = Vec::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            if let Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort,
                attributes,
            } = sentence
            {
                // A `hooked-symbol` is evaluated by its hook: read as a function.
                if *hooked {
                    continue;
                }
                symbols.push(Declared {
                    module: module.name.as_str(),
                    sentence: index,
                    name: symbol.name.as_str(),
                    arity: argument_sorts.len(),
                    result_sort,
                    attributes,
                });
            }
        }
    }
    let marked_constructor: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, CONSTRUCTOR) && !is_function(declared))
        .map(|declared| declared.name)
        .collect();
    let anywhere: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, ANYWHERE) && !is_function(declared))
        .map(|declared| declared.name)
        .collect();
    let function: BTreeSet<&str> = declarations_in_scope(&scope)
        .filter(|(hooked, attributes, _)| *hooked || has(attributes, FUNCTION))
        .map(|(_, _, name)| name)
        .collect();
    // The function symbols that carry `anywhere{}()`. With `injective{}()` they are in
    // kk:t493-injective-attribute-alone's scope ((9) Key), which states their one way except at
    // rule 5's named patterns; without it they are in no entry's scope. No other entry states it
    // (kk:t801-injective-function-symbol (2) leaves anywhere symbols out,
    // kk:t818-kore-anywhere-apart (7) function symbols).
    let function_anywhere: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, ANYWHERE) && is_function(declared))
        .map(|declared| declared.name)
        .collect();

    // First pass over the axioms: claims, repairs, facts and overloads.
    let facts_reading = stated_facts_of(&declarations, scope.iter().copied());
    // The facts of the sentences at kk:t833-erratum-parametric-variant's variant, which
    // [`stated_facts_of`] passes, read beside the others after the first pass.
    let mut variant_facts: Vec<StatedFact> = Vec::new();
    let mut set_aside: BTreeSet<(&str, usize)> = BTreeSet::new();
    let mut overloads: Vec<(&str, usize, &str, &str, OverloadAxiom)> = Vec::new();
    let mut parametric_one_ways: BTreeSet<String> = BTreeSet::new();
    let mut no_junk: BTreeMap<&Sort, Vec<(&str, usize, NoJunk)>> = BTreeMap::new();
    let mut anywhere_evaluated: BTreeSet<&str> = BTreeSet::new();
    // Claims and repairs: no sentences of the theory.
    let mut not_theory: BTreeSet<(&str, usize)> = BTreeSet::new();
    // The anywhere symbols a same-head anywhere equation repairs, and those an equation with a
    // `\top` premise evaluates at every argument.
    let mut same_head: BTreeSet<&str> = BTreeSet::new();
    // The function+anywhere symbols at t493's pattern (b): each heads both sides of an anywhere
    // equation (an equation on an axiom that carries the axiom attribute `anywhere{}()`, t493's
    // own definition), or the left side of one whose right side is a bare element variable. The
    // equation stays a function's equation, read in the second pass.
    let mut function_same_head: BTreeSet<&str> = BTreeSet::new();
    let mut evaluated_everywhere: BTreeSet<&str> = BTreeSet::new();
    // The equations of evaluated symbols, as their head and right side, with their position.
    let mut evaluations: Vec<(&str, usize, &str, &Pattern)> = Vec::new();
    // kk:t818-kore-anywhere-apart: the anywhere symbols heading the left side of an equation
    // that carries the axiom attribute `anywhere{}()`; each anywhere equation axiom, with
    // whether it carries that attribute; the root heads of the two sides of each anywhere
    // equation, the right `None` where it has no head; and those of each overload equation
    // kompile writes, which join the root classes.
    let mut t818_keyed: BTreeSet<&str> = BTreeSet::new();
    let mut anywhere_axioms: Vec<(&Pattern, bool)> = Vec::new();
    let mut anywhere_sides: Vec<(&str, Option<&str>)> = Vec::new();
    let mut overload_edges: Vec<(Option<&str>, Option<&str>)> = Vec::new();
    // Each anywhere equation axiom's position, with the symbols heading its equations' left sides.
    let mut anywhere_heads: BTreeMap<(&str, usize), BTreeSet<&str>> = BTreeMap::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let attributes = sentence_attributes(sentence);
            let position = (module.name.as_str(), index);
            if has(attributes, SIMPLIFICATION) {
                set_aside.insert(position);
                not_theory.insert(position);
            } else if let Some(erratum) = {
                let (erratum, stop) = matching_with_stop(&declarations, sentence);
                if let Some(stop) = stop {
                    let (clause, symbols) = match stop {
                        Stop::Recursive(alias) => (Clause::RecursiveAliasApplied, vec![alias]),
                        Stop::Unread { alias, construct } => (
                            Clause::AliasExpansionUnread,
                            [alias, construct]
                                .into_iter()
                                .filter(|s| !s.is_empty())
                                .collect(),
                        ),
                    };
                    let reason = Reason {
                        module: module.name.clone(),
                        sentence: Some(index),
                        clause,
                        symbols,
                    };
                    if reason.clause.is_outside() {
                        reading.outside.push(reason);
                    } else {
                        reading.unjudged.push(reason);
                    }
                }
                erratum
            } {
                reading
                    .repairs
                    .push((module.name.clone(), index, Repair::Erratum(erratum)));
                set_aside.insert(position);
                not_theory.insert(position);
            } else if let Some(held) = held_open(&declarations, sentence) {
                reading
                    .repairs
                    .push((module.name.clone(), index, Repair::HeldOpen(held)));
                set_aside.insert(position);
                not_theory.insert(position);
            } else if let Some(fact) = variant_fact(&declarations, sentence) {
                // kk:t833-erratum-parametric-variant (2), (3): the sentence states its pattern, a
                // fact of the text. Beside the unit law of its symbol, (5): the text has no model
                // where the steps there have an element, which is not read here.
                let law = fact_symbols(&fact).into_iter().find(|symbol| {
                    matches!(
                        unit_shape(&declarations, symbol),
                        Some(UnitShape::Law { .. })
                    )
                });
                if let Some(symbol) = law {
                    reading.unjudged.push(Reason {
                        module: module.name.clone(),
                        sentence: Some(index),
                        clause: Clause::VariantBesideUnitLaw,
                        symbols: vec![symbol.to_owned()],
                    });
                }
                variant_facts.push(fact);
                set_aside.insert(position);
            } else if stated_fact(&declarations, sentence).is_some() {
                set_aside.insert(position);
            } else if let Some(symbol) = parametric_one_way(&declarations, sentence) {
                parametric_one_ways.insert(symbol);
                set_aside.insert(position);
            } else if let Some((sort, stated)) = no_junk_of(&declarations, sentence) {
                no_junk
                    .entry(sort)
                    .or_default()
                    .push((module.name.as_str(), index, stated));
                set_aside.insert(position);
            } else if has(attributes, SYMBOL_OVERLOAD) {
                // One overload attribute: with two, the members of the second would go unrecorded.
                let single = attributes
                    .0
                    .iter()
                    .filter(|attribute| {
                        matches!(attribute, Pattern::Application { symbol, .. }
                            if symbol.name == SYMBOL_OVERLOAD)
                    })
                    .count()
                    == 1;
                let pair = overload_pair(attributes).filter(|_| single);
                // Kompile's overload equation for `f` and `g`, up to an injective renaming of its
                // element variables: the axiom holds at every valuation, so the names of its
                // variables are no part of what it states.
                let is_equation = pair.is_some_and(|(f, g)| {
                    let declared = |name: &str| {
                        declarations
                            .sole(name)
                            .and_then(|(symbol, result_sort, _)| {
                                if !symbol.sort_parameters.is_empty() {
                                    return None;
                                }
                                argument_sorts_of(definition, name)
                                    .map(|sorts| (sorts, result_sort))
                            })
                    };
                    overload_equation_declared(declared, f, g).is_some_and(
                        |(parameters, equation)| {
                            matches!(sentence, Sentence::Axiom { parameters: written, .. }
                                if *written == parameters)
                                && renamed_by_first_occurrence(pattern, &BTreeSet::new())
                                    == renamed_by_first_occurrence(&equation, &BTreeSet::new())
                        },
                    )
                });
                // `\top{S}()` [symbol-overload{}(f{}(), g{}())]: the pattern states nothing, and the
                // attribute names the family (kk:t407-overload-uncovered [ruling.kore] (2)).
                let is_top = single
                    && !is_equation
                    && matches!(pattern.as_ref(), Pattern::Top { .. })
                    && top_overload_family(attributes, &symbols)
                    && pair.is_some_and(|(f, g)| !function.contains(f) && !function.contains(g));
                let kind = if is_equation {
                    OverloadAxiom::Equation
                } else if is_top {
                    OverloadAxiom::Top
                } else {
                    OverloadAxiom::Unread
                };
                if let Some((f, g)) = overload_pair(attributes) {
                    overloads.push((module.name.as_str(), index, f, g, kind));
                }
                if is_equation {
                    for (left, right) in spine_equations(pattern) {
                        overload_edges.push((head(left), head(right)));
                    }
                }
                // The overload equation kompile writes is a written fact (Q21(a): it has a model
                // beside the written facts); a contradiction with an apart statement is checked
                // below. A `\top` overload axiom states nothing and contradicts nothing.
                if is_equation || is_top {
                    set_aside.insert(position);
                }
            } else if !matches!(pattern.as_ref(), Pattern::Rewrites { .. }) {
                if has(attributes, ANYWHERE) {
                    for (left, right) in spine_equations(pattern) {
                        if let Some(symbol) = head(left).filter(|h| function_anywhere.contains(h))
                            && (head(right) == Some(symbol) || bare_variable(right))
                        {
                            function_same_head.insert(symbol);
                        }
                    }
                }
                // An anywhere equation evaluates its head, as a function's equation does.
                let equations: Vec<(&Pattern, &Pattern)> = spine_equations(pattern)
                    .into_iter()
                    .filter(|(left, _)| head(left).is_some_and(|h| anywhere.contains(h)))
                    .collect();
                if !equations.is_empty() {
                    set_aside.insert(position);
                    let unconditional = match pattern.as_ref() {
                        Pattern::Implies { left, .. } => all_top(left),
                        _ => false,
                    };
                    let keyed = has(attributes, ANYWHERE);
                    anywhere_axioms.push((pattern, keyed));
                    for (left, right) in &equations {
                        let Some(symbol) = head(left) else { continue };
                        if keyed {
                            t818_keyed.insert(symbol);
                        }
                        anywhere_sides.push((symbol, head(right)));
                        anywhere_evaluated.insert(symbol);
                        anywhere_heads.entry(position).or_default().insert(symbol);
                        evaluations.push((module.name.as_str(), index, symbol, right));
                        if unconditional {
                            evaluated_everywhere.insert(symbol);
                        }
                    }
                    let mut repaired = false;
                    for (left, right) in &equations {
                        if head(left).is_some()
                            && (head(left) == head(right) || bare_variable(right))
                        {
                            same_head.extend(head(left));
                            repaired = true;
                        }
                    }
                    if repaired {
                        reading.repairs.push((
                            module.name.clone(),
                            index,
                            Repair::SameHeadAnywhereInjective,
                        ));
                    }
                }
            }
        }
    }
    let mut all_facts = facts_reading.facts.clone();
    for fact in variant_facts {
        all_facts.record(fact);
    }
    let facts: &StatedFacts = &all_facts;
    // The pairs a written overload equation links: no step relies on their being apart at the
    // arguments it covers (an unread overload axiom's pair alike, its verdict being Unjudged on
    // the axiom). A `\top` overload axiom links no pair: it equates no terms.
    let overload_linked: BTreeSet<(&str, &str)> = overloads
        .iter()
        .filter(|(_, _, _, _, kind)| *kind != OverloadAxiom::Top)
        .flat_map(|(_, _, f, g, _)| [(*f, *g), (*g, *f)])
        .collect();

    // Second pass: what each remaining axiom is.
    let mut unread_by_symbol: BTreeMap<&str, (&str, usize)> = BTreeMap::new();
    let mut unread_positions: BTreeSet<(&str, usize)> = BTreeSet::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let position = (module.name.as_str(), index);
            let read = if set_aside.contains(&position) {
                Read::Judged
            } else if passed_silence(&declarations, sentence).is_some() {
                // A variant whose pattern is of no fact form read here (its (4)(a) at `c` with
                // itself, say): it states its pattern (t833 (2)), which is not read.
                Read::Unread("parametric-variant".to_owned())
            } else if matches!(pattern.as_ref(), Pattern::Rewrites { .. }) {
                Read::Judged
            } else if has(sentence_attributes(sentence), SYMBOL_OVERLOAD) {
                Read::Unread("overload".to_owned())
            } else {
                let heads = equation_heads(pattern);
                if heads
                    .iter()
                    .any(|head| function.contains(head) || marked_constructor.contains(head))
                {
                    for (left, right) in spine_equations(pattern) {
                        if let Some(symbol) = head(left).filter(|h| function.contains(h)) {
                            evaluations.push((module.name.as_str(), index, symbol, right));
                        }
                    }
                    Read::Judged
                } else if !heads.is_empty() {
                    Read::Unread("unmarked-equation".to_owned())
                } else {
                    Read::Unread(unread_form(pattern))
                }
            };
            if let Read::Unread(form) = read {
                unread_positions.insert(position);
                for name in applied_symbols(pattern) {
                    unread_by_symbol.entry(name).or_insert(position);
                }
                reading.unjudged.push(Reason {
                    module: module.name.clone(),
                    sentence: Some(index),
                    clause: Clause::UnreadAxiom { form },
                    symbols: Vec::new(),
                });
            }
        }
    }

    // The overload members: the symbols an overload attribute names. kk:t396-ctor-attribute-alone
    // states the no confusion of none of them, whether or not it carries `constructor{}()`
    // (its [ruling.kore] (4) and the decided reading's statement): what holds of a family's
    // terms is kk:t407-overload-uncovered's point.
    let overload_arguments: BTreeSet<&str> = overloads
        .iter()
        .flat_map(|(_, _, f, g, _)| [*f, *g])
        .collect();
    // The members a written overload equation names (or an unread overload axiom, Unjudged).
    let equation_members: BTreeSet<&str> = overloads
        .iter()
        .filter(|(_, _, _, _, kind)| *kind != OverloadAxiom::Top)
        .flat_map(|(_, _, f, g, _)| [*f, *g])
        .collect();
    // At every member, kk:t407-overload-uncovered's decided default is the reading that may state
    // the facts the constructor attribute does not (t396 [ruling.kore] (4)), of the member whether
    // or not it carries `constructor{}()` (the entry's subject is a family's constructor
    // productions, marked or not): overload-equal, the pick at a family closed under meets, states
    // each member one way and apart, at the arguments no more specific overload covers, from the
    // other members of its family and from the constructors of its sort outside every family
    // (k-rust-a8, 2026-12-12, on K233's report). Which pick the default makes is not read here, so
    // such a fact, unwritten, is an overload member fact, never unstated. The families: the
    // classes of the pairs the overload attributes name.
    let mut family: BTreeMap<&str, &str> = BTreeMap::new();
    for &(_, _, f, g, _) in &overloads {
        let (rf, rg) = (family_root(&family, f), family_root(&family, g));
        family.entry(rf).or_insert(rf);
        family.insert(rg, rf);
    }
    let family_of = |name: &str| family_root(&family, name).to_owned();
    let same_family = |a: &str, b: &str| {
        overload_arguments.contains(a)
            && overload_arguments.contains(b)
            && family_of(a) == family_of(b)
    };

    // Overload equations beside a written statement that their symbols are apart. The
    // constructor attribute states no member apart, so only a written sentence does.
    for &(module, index, f, g, kind) in &overloads {
        if kind == OverloadAxiom::Equation && facts.apart(f, g) {
            reading.outside.push(Reason {
                module: module.to_owned(),
                sentence: Some(index),
                clause: Clause::OverloadVsNoConfusion,
                symbols: vec![f.to_owned(), g.to_owned()],
            });
        }
    }

    // What each symbol's `unit{}()` attributes state (kk:t100-ctor-unit [ruling.kore] (2)), at a
    // symbol with no law of t406 (which [`Clause::LawOnConstructor`] takes first): at (2)'s form
    // the law holds, and the symbol is the unit cell t100's repair is about; at a (2) (i) shape
    // the attribute states nothing, and the symbol is read as one with no unit attribute (a8's
    // ruling of 2026-12-11, Q4); at every other shape the law is open ([`Clause::UnitShapeOpen`]).
    let unit_shape_at = |declared: &Declared<'_>| {
        if LAW_MARKS.iter().any(|law| has(declared.attributes, law)) {
            return None;
        }
        unit_shape(&declarations, declared.name)
    };
    // A unit attribute withholds t396's and t493's facts unless its shape is (2) (i)'s (it
    // states nothing, and the facts stand) or another than the law's ((2) (ii)'s open point,
    // `unit_open`). A unit attribute naming only undeclared symbols is of a (2) (i) shape
    // (k-rust-a8's ruling of 2026-12-11 on BOUNDALIAS2): it marks nothing, no erratum is read
    // there, and the facts stand.
    let unit_repaired = |declared: &Declared<'_>| {
        has(declared.attributes, UNIT)
            && !matches!(
                unit_shape_at(declared),
                Some(UnitShape::Void | UnitShape::Other)
            )
    };
    let unit_open =
        |declared: &Declared<'_>| matches!(unit_shape_at(declared), Some(UnitShape::Other));
    // Whether `constructor{}()` states the symbol's facts: kk:t396-ctor-attribute-alone's decided
    // reading, constructors-unless-equated, under rule 5 (k-rust-a8, 2026-12-09, Q23): at a
    // symbol carrying the attribute, its injectivity and its being apart from each other such
    // symbol of its sort, except at a unit cell (a), a law cell (c) (an `assoc`, `comm` or `idem`
    // law, or a unit attribute of a (2) (ii) shape) and an overload member. A symbol heading a
    // written equation keeps both facts, an anywhere equation among them; pattern (b), an anywhere
    // symbol at its own anywhere equation, withholds `injective{}()`'s fact alone
    // (kk:t493-injective-attribute-alone).
    let t396_reaches = |declared: &Declared<'_>| {
        has(declared.attributes, CONSTRUCTOR)
            && !is_function(declared)
            && !overload_arguments.contains(declared.name)
            && !LAW_MARKS.iter().any(|law| has(declared.attributes, law))
            && !unit_repaired(declared)
            && !unit_open(declared)
    };
    // Equations of the theory equating a symbol whose `constructor{}()` states its no confusion.
    let equated_marked: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| t396_reaches(declared))
        .map(|declared| declared.name)
        .collect();
    // An anywhere equation is about its head's value, unless its head is such a symbol: there it
    // equates the symbol's term with another pattern, as any equation does.
    let function_heads = &function;
    for site in equated_sites(
        scope.iter().copied(),
        |name| equated_marked.contains(name),
        |name| {
            function_heads.contains(name)
                || (anywhere_evaluated.contains(name) && !equated_marked.contains(name))
        },
        |module, index| {
            let marked_anywhere = anywhere_heads
                .get(&(module, index))
                .is_some_and(|heads| heads.iter().any(|head| equated_marked.contains(head)));
            (set_aside.contains(&(module, index)) && !marked_anywhere)
                || unread_positions.contains(&(module, index))
        },
    ) {
        reading.outside.push(Reason {
            module: site.module.to_owned(),
            sentence: Some(site.sentence),
            clause: Clause::EquatedConstructor,
            symbols: vec![site.symbol.to_owned()],
        });
    }
    // The overload members a written equation of the theory equates with another pattern, beside
    // the overload equations kompile writes (set aside, read as facts): where t407's
    // overload-equal states a member's facts, such an equation may disagree with them, which is
    // not read here, so the member's family is not read as closed (below).
    let equated_members: BTreeSet<&str> = equated_sites(
        scope.iter().copied(),
        |name| overload_arguments.contains(name),
        |name| {
            function_heads.contains(name)
                || (anywhere_evaluated.contains(name) && !equated_marked.contains(name))
        },
        |module, index| {
            set_aside.contains(&(module, index)) || unread_positions.contains(&(module, index))
        },
    )
    .into_iter()
    .map(|site| site.symbol)
    .collect();

    // The injection and its subsort relation (kk:t399-inj-coherence-convention [ruling.kore]
    // (4)): the pairs the `subsort{A, B}()` attributes of the scope's axioms name, closed under
    // transitivity, and the one symbol declared `sortInjection{}()`.
    let injections: Vec<&Declared<'_>> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, SORT_INJECTION))
        .collect();
    let injection_names: BTreeSet<&str> = injections.iter().map(|declared| declared.name).collect();
    if let [_, second, ..] = injections.as_slice() {
        reading.unjudged.push(Reason {
            module: second.module.to_owned(),
            sentence: Some(second.sentence),
            clause: Clause::InjectionNotUnique,
            symbols: injection_names
                .iter()
                .map(|name| (*name).to_owned())
                .collect(),
        });
    }
    let mut written_below: BTreeMap<&Sort, BTreeSet<&Sort>> = BTreeMap::new();
    let mut subsort_at: BTreeMap<(&Sort, &Sort), (&str, usize)> = BTreeMap::new();
    let mut first_subsort: Option<(&str, usize)> = None;
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Some((sub, sup)) = subsort_pair(sentence_attributes(sentence)) else {
                continue;
            };
            first_subsort.get_or_insert((module.name.as_str(), index));
            if !injection_one_value(&injection_names, pattern, sub, sup) {
                reading.unjudged.push(Reason {
                    module: module.name.clone(),
                    sentence: Some(index),
                    clause: Clause::SubsortAxiomNotInjection,
                    symbols: vec![sub.to_string(), sup.to_string()],
                });
            }
            written_below.entry(sup).or_default().insert(sub);
            subsort_at
                .entry((sub, sup))
                .or_insert((module.name.as_str(), index));
        }
    }
    let relation = SubsortRelation::closing(&written_below);
    reading.subsort_pairs = relation.lower.values().map(BTreeSet::len).sum();
    let on_cycle: Vec<String> = relation
        .lower
        .keys()
        .filter(|sort| relation.holds(sort, sort))
        .map(ToString::to_string)
        .collect();
    // The cycle's reason is at the subsort axiom of a pair on it.
    let cycle_at = subsort_at
        .iter()
        .filter(|((sub, sup), _)| relation.holds(sup, sub))
        .map(|(_, at)| *at)
        .min_by_key(|(_, index)| *index);
    if let (Some((module, index)), false) = (cycle_at, on_cycle.is_empty()) {
        reading.unjudged.push(Reason {
            module: module.to_owned(),
            sentence: Some(index),
            clause: Clause::SubsortCycle,
            symbols: on_cycle,
        });
    }
    // Each injection a sentence of the theory applies at a pair of concrete sorts, first site.
    let mut off_relation: BTreeMap<(&Sort, &Sort), (&str, usize, &str)> = BTreeMap::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let position = (module.name.as_str(), index);
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if not_theory.contains(&position) || unread_positions.contains(&position) {
                continue;
            }
            let mut work = vec![pattern.as_ref()];
            while let Some(node) = work.pop() {
                if let Pattern::Application { symbol, .. } = node
                    && injection_names.contains(symbol.name.as_str())
                    && let [sub, sup] = symbol.sort_parameters.as_slice()
                    && concrete(sub)
                    && concrete(sup)
                    && !relation.holds(sub, sup)
                {
                    off_relation.entry((sub, sup)).or_insert((
                        module.name.as_str(),
                        index,
                        symbol.name.as_str(),
                    ));
                }
                work.extend(super::walk::children(node));
            }
        }
    }
    for ((sub, sup), (module, index, injection)) in off_relation {
        reading.unjudged.push(Reason {
            module: module.to_owned(),
            sentence: Some(index),
            clause: Clause::InjectionOffRelation,
            symbols: vec![injection.to_owned(), sub.to_string(), sup.to_string()],
        });
    }
    let injection_name = injections.first().map_or("inj", |declared| declared.name);
    // The facts each constructor-like symbol needs.
    let hooked_sorts = hooked_sorts(definition);
    let constructor_like: Vec<&Declared<'_>> = symbols
        .iter()
        .filter(|declared| {
            !is_function(declared)
                && !anywhere_evaluated.contains(declared.name)
                && !NOT_CONSTRUCTOR_MARKS
                    .iter()
                    .any(|mark| has(declared.attributes, mark))
                && !(!has(declared.attributes, CONSTRUCTOR)
                    && !anywhere.contains(declared.name)
                    && sort_is_hooked(&hooked_sorts, declared.result_sort))
        })
        .collect();
    // The families kk:t407-overload-uncovered's decided default reads as closed under meets
    // ([`meet_closed`]), where its pick is overload-equal and the facts it states of a member are
    // stated. The test is read only where every axiom naming the family is read and every member
    // is a constructor-like symbol declared once with no sort parameter, carrying no law or unit
    // (the entry's subject is a family of constructor productions; a law or unit equates its
    // terms otherwise), at sorts on no cycle of the relation, and no member is equated by a
    // written equation other than its overload equations; elsewhere the family is not read
    // as closed, and its members' facts stay overload member facts.
    let unread_families: BTreeSet<String> = overloads
        .iter()
        .filter(|(_, _, _, _, kind)| *kind == OverloadAxiom::Unread)
        .map(|(_, _, f, _, _)| family_of(f))
        .collect();
    let mut families: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for &member in &overload_arguments {
        families.entry(family_of(member)).or_default().push(member);
    }
    let closed_families: BTreeSet<String> = families
        .into_iter()
        .filter(|(root, members)| {
            if unread_families.contains(root)
                || members
                    .iter()
                    .any(|member| equated_members.contains(member))
            {
                return false;
            }
            let sorts: Option<Vec<(&Sort, &[Sort])>> = members
                .iter()
                .map(|member| {
                    let declared = constructor_like
                        .iter()
                        .find(|declared| declared.name == *member)?;
                    if LAW_MARKS
                        .iter()
                        .chain(&[UNIT])
                        .any(|mark| has(declared.attributes, mark))
                    {
                        return None;
                    }
                    let ((symbol, result, _), arguments) =
                        declarations.sole_with_arguments(member)?;
                    (symbol.sort_parameters.is_empty()
                        && std::iter::once(result)
                            .chain(arguments)
                            .all(|sort| !relation.holds(sort, sort)))
                    .then_some((result, arguments))
                })
                .collect();
            sorts.is_some_and(|sorts| meet_closed(&relation, &sorts))
        })
        .map(|(root, _)| root)
        .collect();
    let closed = |name: &str| {
        overload_arguments.contains(name) && closed_families.contains(&family_of(name))
    };
    let mut stated_by_t407 = 0;
    // `others` are named in the reason. An unread axiom applying the symbol, one of the others
    // or `extra` (the injection, whose image a reason names printed at its sorts) downgrades it.
    let mut missing =
        |declared: &Declared<'_>, fact: Fact, others: Vec<&str>, extra: Option<&str>| {
            let unread = std::iter::once(declared.name)
                .chain(others.iter().copied())
                .chain(extra)
                .find_map(|name| unread_by_symbol.get(name));
            let mut names: Vec<String> = std::iter::once(declared.name)
                .chain(others.iter().copied())
                .map(str::to_owned)
                .collect();
            let reason = |clause| Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause,
                symbols: Vec::new(),
            };
            match unread {
                Some((module, index)) => {
                    names.push(format!("{module}#{index}"));
                    reading.unjudged.push(Reason {
                        symbols: names,
                        ..reason(Clause::FactInUnreadAxiom(fact))
                    });
                }
                None => reading.outside.push(Reason {
                    symbols: names,
                    ..reason(Clause::UnstatedFact(fact))
                }),
            }
        };
    let mut laws: Vec<Reason> = Vec::new();
    let mut instances: Vec<Reason> = Vec::new();
    let mut member_facts: Vec<Reason> = Vec::new();
    let member_reason = |declared: &Declared<'_>, fact: Fact, other: Option<&str>| Reason {
        module: declared.module.to_owned(),
        sentence: Some(declared.sentence),
        clause: Clause::OverloadMemberFact(fact),
        symbols: std::iter::once(declared.name)
            .chain(other)
            .map(str::to_owned)
            .collect(),
    };
    let mut apart_by_t401 = 0;
    for (position, declared) in constructor_like.iter().enumerate() {
        let attributes = declared.attributes;
        if LAW_MARKS.iter().any(|law| has(attributes, law)) {
            laws.push(Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: Clause::LawOnConstructor,
                symbols: vec![declared.name.to_owned()],
            });
            continue;
        }
        // One value.
        if !(facts.one_value(declared.name) || has(attributes, FUNCTIONAL)) {
            if facts.one_value_instances(declared.name).next().is_some() {
                instances.push(Reason {
                    module: declared.module.to_owned(),
                    sentence: Some(declared.sentence),
                    clause: Clause::OneValueAtSomeInstances,
                    symbols: vec![declared.name.to_owned()],
                });
            } else {
                missing(declared, Fact::OneValue, Vec::new(), None);
            }
        }
        if unit_repaired(declared) {
            continue;
        }
        if unit_open(declared) {
            laws.push(Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: Clause::UnitShapeOpen,
                symbols: vec![declared.name.to_owned()],
            });
            continue;
        }
        // One way. At an overload member, an unwritten fact is one kk:t407-overload-uncovered's
        // decided default may state: overload-equal states it at a family closed under meets
        // (#overload-equal: "In a family closed under meets this makes each member injective at
        // every argument"); elsewhere the pick states nothing, or the test is not read.
        let member = overload_arguments.contains(declared.name);
        if declared.arity > 0
            && !(facts.one_way(declared.name)
                || parametric_one_ways.contains(declared.name)
                || t396_reaches(declared)
                || has(attributes, INJECTIVE))
        {
            if member && closed(declared.name) {
                stated_by_t407 += 1;
            } else if member {
                member_facts.push(member_reason(declared, Fact::OneWay, None));
            } else {
                missing(declared, Fact::OneWay, Vec::new(), None);
            }
        }
        // Apart from the later constructor-like symbols of its sort.
        let unapart: Vec<&str> = constructor_like[position + 1..]
            .iter()
            .filter(|other| {
                other.result_sort == declared.result_sort
                    && !unit_repaired(other)
                    && !unit_open(other)
                    && !LAW_MARKS.iter().any(|law| has(other.attributes, law))
                    && !overload_linked.contains(&(declared.name, other.name))
                    && !facts.apart(declared.name, other.name)
                    && !(t396_reaches(declared) && t396_reaches(other))
            })
            .map(|other| other.name)
            .collect();
        // One reason per partner, so that each pair is downgraded on its own unread axiom.
        for other in unapart {
            let marked = |name: &str| {
                constructor_like
                    .iter()
                    .any(|symbol| symbol.name == name && has(symbol.attributes, CONSTRUCTOR))
            };
            // At a family closed under meets, overload-equal states a member apart, at the
            // arguments no more specific overload covers, from another member of its family (a
            // pair a written overload equation links is not required apart, above) and from a
            // constructor of its sort outside every family in kk:t228-ctor-distinct's scope. A
            // member of another family is neither: that pair stays an overload member fact. t228's
            // scope ((4)) is read as a symbol marked `constructor{}()` with no `anywhere{}()` (a
            // law or unit marked one has no apartness required here).
            let in_t228 = |name: &str| {
                !overload_arguments.contains(name)
                    && constructor_like.iter().any(|symbol| {
                        symbol.name == name
                            && has(symbol.attributes, CONSTRUCTOR)
                            && !has(symbol.attributes, ANYWHERE)
                    })
            };
            let stated_by_family = (same_family(declared.name, other) && closed(declared.name))
                || (member && closed(declared.name) && in_t228(other))
                || (in_t228(declared.name) && closed(other));
            if stated_by_family {
                stated_by_t407 += 1;
            } else if (member || overload_arguments.contains(other))
                && ((has(attributes, CONSTRUCTOR) && marked(other))
                    || same_family(declared.name, other)
                    || (member && marked(other) && !overload_arguments.contains(other))
                    || (!member && has(attributes, CONSTRUCTOR)))
            {
                member_facts.push(member_reason(declared, Fact::Apart, Some(other)));
            } else {
                missing(declared, Fact::Apart, vec![other], None);
            }
        }
        // Apart from the injected elements of each subsort of its sort: stated by
        // kk:t401-inj-ctor-distinct (1) within its scope (no `anywhere{}()`, no overload
        // argument, no unit or idem law, its sort not `SortK` and not below or equal to the
        // subsort); an overload argument is linked to an injection by its written overload
        // equation, which t401 (3) leaves unruled and Q21(a) found consistent. A member that no
        // written overload equation names (a `\top` overload axiom's) is linked to no injection:
        // t401's scope leaves it out (its [ruling.kore] (4) reads the attribute's arguments
        // alone), and what holds of it against an injection into its sort is
        // kk:t407-overload-uncovered's point, whose decided default is not read here.
        if equation_members.contains(declared.name) {
            continue;
        }
        let sort = declared.result_sort;
        for sub in relation.below(sort) {
            // A pair on a cycle of the relation is the cycle's matter (SubsortCycle).
            if sub == sort || relation.holds(sort, sub) {
                continue;
            }
            if member && !is_sort_k(sort) {
                // t407's overload-equal, the pick at a family closed under meets, states it at
                // a sort that is not `SortK` (every argument of a member no written overload
                // equation names being uncovered); overload-equal-covered-only states nothing.
                if closed(declared.name) {
                    stated_by_t407 += 1;
                } else if !facts.apart(declared.name, injection_name) {
                    let image = injection_at(injection_name, sub, sort);
                    member_facts.push(member_reason(declared, Fact::Apart, Some(&image)));
                }
            } else if !member && !has(attributes, ANYWHERE) && !is_sort_k(sort) {
                apart_by_t401 += 1;
            } else if !facts.apart(declared.name, injection_name) {
                let image = injection_at(injection_name, sub, sort);
                missing(
                    declared,
                    Fact::Apart,
                    vec![image.as_str()],
                    Some(injection_name),
                );
            }
        }
    }
    reading.unjudged.extend(laws);
    reading.unjudged.extend(instances);
    reading.unjudged.extend(member_facts);
    reading.apart_by_t401 = apart_by_t401;
    reading.stated_by_t407 = stated_by_t407;

    // No junk, for each sort of a constructor-like symbol.
    let mut sorts: Vec<&Sort> = Vec::new();
    for declared in &constructor_like {
        if matches!(declared.result_sort, Sort::Application { .. })
            && !sorts.contains(&declared.result_sort)
        {
            sorts.push(declared.result_sort);
        }
    }
    for sort in sorts {
        let of_sort: Vec<&&Declared<'_>> = constructor_like
            .iter()
            .filter(|declared| declared.result_sort == sort)
            .collect();
        let listed: Vec<(&str, usize, &BTreeSet<Generator>)> = no_junk
            .get(sort)
            .into_iter()
            .flatten()
            .filter_map(|(module, index, stated)| match stated {
                NoJunk::Listed(generators) => Some((*module, *index, generators)),
                NoJunk::Vacuous => None,
            })
            .collect();
        if !listed.is_empty() {
            for (module, index, generators) in listed {
                let omitted: Vec<String> = of_sort
                    .iter()
                    .filter(|declared| {
                        has(declared.attributes, CONSTRUCTOR)
                            && !generators.contains(&Generator::Symbol(declared.name.to_owned()))
                    })
                    .map(|declared| declared.name.to_owned())
                    .collect();
                if !omitted.is_empty() {
                    reading.unjudged.push(Reason {
                        module: module.to_owned(),
                        sentence: Some(index),
                        clause: Clause::NoJunkOmitsConstructor,
                        symbols: omitted,
                    });
                }
            }
        } else if of_sort
            .iter()
            .any(|declared| !has(declared.attributes, CONSTRUCTOR))
        {
            let first = of_sort[0];
            reading.unjudged.push(Reason {
                module: first.module.to_owned(),
                sentence: Some(first.sentence),
                clause: Clause::NoJunkUnstated,
                symbols: std::iter::once(sort.to_string())
                    .chain(
                        of_sort
                            .iter()
                            .filter(|declared| !has(declared.attributes, CONSTRUCTOR))
                            .map(|declared| declared.name.to_owned()),
                    )
                    .collect(),
            });
        }
    }
    // Injections whose images t831 (2) leaves unruled. By the triangle, an element of a subsort
    // of `S` injected into `S` is the injection of an element native to some sort below `S`
    // (built at that sort, not injected into it). Two native elements of incomparable sorts `X1`
    // and `X2` below `S` are apart where `X1` and `X2` have no common lower sort (t401 (2)), or
    // where either is built in t401's scope (t831 (1)); otherwise t831 (2) leaves them unruled.
    // So the reason is at each such pair of sorts, both of which have native elements built
    // out of t401's scope, once for the first `S` above both.
    let unscoped_sorts: BTreeSet<&Sort> = symbols
        .iter()
        .filter(|declared| {
            anywhere_evaluated.contains(declared.name)
                || (constructor_like
                    .iter()
                    .any(|like| like.name == declared.name)
                    && (has(declared.attributes, ANYWHERE)
                        || overload_arguments.contains(declared.name)
                        || has(declared.attributes, UNIT)
                        || LAW_MARKS.iter().any(|law| has(declared.attributes, law))))
        })
        .map(|declared| declared.result_sort)
        .collect();
    // A sort of a function's values whose no junk nothing states (no written no-junk axiom
    // lists its generators, and not every constructor-like symbol of it carries
    // `constructor{}()`, or it has none): t831 (2) names "a function's value" first among the
    // elements no production in t401's scope builds, and where no junk is stated, every element
    // is a generator's (DEEPREVIEW I01-06).
    let no_junk_stated = |sort: &Sort| {
        no_junk.get(sort).is_some_and(|stated| {
            stated
                .iter()
                .any(|(_, _, stated)| matches!(stated, NoJunk::Listed(_)))
        }) || {
            let mut of_sort = constructor_like
                .iter()
                .filter(|declared| declared.result_sort == sort)
                .peekable();
            of_sort.peek().is_some()
                && of_sort.all(|declared| has(declared.attributes, CONSTRUCTOR))
        }
    };
    let function_sorts: BTreeSet<&Sort> = scope
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                result_sort,
                attributes,
                ..
            } if *hooked || has(attributes, FUNCTION) => Some(result_sort),
            _ => None,
        })
        .filter(|sort| !no_junk_stated(sort))
        .collect();
    let unscoped = |sort: &Sort| {
        unscoped_sorts.contains(sort)
            || function_sorts.contains(sort)
            || sort_is_hooked(&hooked_sorts, sort)
    };
    let mut met: BTreeSet<(&Sort, &Sort)> = BTreeSet::new();
    if let Some(fallback) = first_subsort {
        for (sort, subs) in &relation.lower {
            for (first, s1) in subs.iter().enumerate() {
                for s2 in subs.iter().skip(first + 1) {
                    if relation.holds(s1, s2) || relation.holds(s2, s1) {
                        continue;
                    }
                    let common = relation.below(s1).any(|d| relation.holds(d, s2));
                    if common && unscoped(s1) && unscoped(s2) && met.insert((s1, s2)) {
                        let (module, index) =
                            subsort_at.get(&(*s1, *sort)).copied().unwrap_or(fallback);
                        reading.unjudged.push(Reason {
                            module: module.to_owned(),
                            sentence: Some(index),
                            clause: Clause::InjectionsMeetUnruled,
                            symbols: vec![sort.to_string(), s1.to_string(), s2.to_string()],
                        });
                    }
                }
            }
        }
    }

    // A written no-junk axiom that leaves out a subsort of its sort.
    for (sort, stated) in &no_junk {
        for (module, index, stated) in stated {
            let NoJunk::Listed(generators) = stated else {
                continue;
            };
            let listed: Vec<&Sort> = generators
                .iter()
                .filter_map(|generator| match generator {
                    Generator::Injection(sub) => Some(sub),
                    Generator::Symbol(_) => None,
                })
                .collect();
            let omitted: Vec<String> = relation
                .below(sort)
                .filter(|sub| {
                    *sub != *sort
                        && !listed
                            .iter()
                            .any(|above| above == sub || relation.holds(sub, above))
                })
                .map(ToString::to_string)
                .collect();
            if !omitted.is_empty() {
                reading.unjudged.push(Reason {
                    module: (*module).to_owned(),
                    sentence: Some(*index),
                    clause: Clause::NoJunkOmitsSubsort,
                    symbols: std::iter::once(sort.to_string()).chain(omitted).collect(),
                });
            }
        }
    }

    // kk:t818-kore-anywhere-apart under its decided default, congruence-apart: at a symbol with
    // neither `function{}()` nor `constructor{}()` heading the left side of an equation that
    // carries `anywhere{}()`, two ground terms built from it and its sort's constructors are one
    // element where the congruence the anywhere equations generate relates them, and share no
    // element where it does not. So the default states the symbol's one way and its apartness
    // from each constructor wherever t818 (7) rules the pair, in two ways:
    //   - by root class. The congruence changes a term's root head only by an equation applied
    //     at the root, so a term's class holds only terms whose root head is in R, the closure
    //     of its own head under "the other side's root, of an equation one side of which has
    //     this root"; terms whose root heads are in different classes are apart, whatever
    //     functions below the roots compute. R is unbounded, and no pair is apart by it, where
    //     some anywhere side may be any term: one with no head (a variable, a connective), or
    //     one rooted at a function, hooked, macro or alias symbol, at an overloaded symbol, or
    //     at a symbol carrying `unit` or `idem`, whose laws take the head away. The written
    //     overload equations join the closure (t818 (7)); with them, and with every anywhere
    //     equation keyed or not, R can only grow, so a disjoint pair stays apart. An
    //     injection's image is apart from the symbol's class where the injection is in it not
    //     (t818 (7), Q3, with kk:t401-inj-ctor-distinct: the sort is not `SortK`, the pair is on
    //     no cycle);
    //   - by the congruence itself, where every anywhere equation carries `anywhere{}()` and is
    //     built, its premise's `\in` patterns included, from variables, domain values and the
    //     scope's symbols alone (t818 (7)'s first scope: no function, hooked, overloaded or
    //     law-carrying symbol below or at a root, and no requires): then which terms the
    //     congruence relates is fixed by the equations alone, so every pair of the symbol's
    //     terms (its one way) and every pair with a constructor's term is ruled, the pairs of
    //     one root class included. Whether kore.k decides a pair the congruence's word problem
    //     leaves hard is kore.k's matter, not the text's.
    // Two evaluated anywhere symbols are not read as partners: the convention speaks of terms
    // built from one such symbol and the constructors.
    let declared_of = |name: &str| symbols.iter().find(|declared| declared.name == name);
    let unbounded_root = |root: Option<&str>| match root {
        None => true,
        Some(name) => {
            function.contains(name)
                || overload_arguments.contains(name)
                || declared_of(name).is_some_and(|declared| {
                    has(declared.attributes, UNIT)
                        || has(declared.attributes, "idem")
                        || NOT_CONSTRUCTOR_MARKS
                            .iter()
                            .filter(|mark| **mark != SORT_INJECTION)
                            .any(|mark| has(declared.attributes, mark))
                })
        }
    };
    let t818_bounded = !anywhere_sides
        .iter()
        .any(|(left, right)| unbounded_root(Some(left)) || unbounded_root(*right));
    let root_edges: Vec<(Option<&str>, Option<&str>)> = anywhere_sides
        .iter()
        .map(|(left, right)| (Some(*left), *right))
        .chain(overload_edges.iter().copied())
        .collect();
    let in_t818_scope = |declared: &Declared<'_>| {
        t818_keyed.contains(declared.name) && !has(declared.attributes, CONSTRUCTOR)
    };
    // A partner of the symbol in t818's scope: one of its sort's constructors (marked
    // `constructor{}()`, heading no anywhere equation), with no `unit` or `idem` law and no
    // overload.
    let t818_partner = |other: &Declared<'_>| {
        has(other.attributes, CONSTRUCTOR)
            && !anywhere_evaluated.contains(other.name)
            && !has(other.attributes, UNIT)
            && !has(other.attributes, "idem")
            && !overload_arguments.contains(other.name)
    };
    // The symbols an equation t818 (7)'s first scope rules is built from: the partners with
    // no law at all, and the symbols in t818's scope.
    let scope_symbols: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| {
            (t818_partner(declared) && !LAW_MARKS.iter().any(|law| has(declared.attributes, law)))
                || (in_t818_scope(declared)
                    && !LAW_MARKS.iter().any(|law| has(declared.attributes, law))
                    && !has(declared.attributes, UNIT)
                    && !overload_arguments.contains(declared.name))
        })
        .map(|declared| declared.name)
        .collect();
    let t818_ruled = !anywhere_axioms.is_empty()
        && anywhere_axioms
            .iter()
            .all(|(pattern, keyed)| *keyed && congruence_ruled(pattern, &scope_symbols));
    let (mut apart_by_t818_class, mut apart_by_t818_congruence, mut one_way_by_t818) = (0, 0, 0);

    // The facts of an evaluated anywhere symbol, at the arguments its equations leave.
    let evaluated: Vec<&Declared<'_>> = symbols
        .iter()
        .filter(|declared| {
            anywhere_evaluated.contains(declared.name)
                && !(declared.arity == 0 && evaluated_everywhere.contains(declared.name))
        })
        .collect();
    for declared in &evaluated {
        let attributes = declared.attributes;
        let mut unstated = |fact: Fact, others: Vec<String>| {
            reading.unjudged.push(Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: Clause::EvaluatedFactUnstated(fact),
                symbols: std::iter::once(declared.name.to_owned())
                    .chain(others)
                    .collect(),
            });
        };
        if !(facts.one_value(declared.name) || has(attributes, FUNCTIONAL)) {
            unstated(Fact::OneValue, Vec::new());
        }
        // `injective{}()` states one way unless a same-head anywhere equation repairs it
        // (kk:t493-injective-attribute-alone, pattern (b)); `constructor{}()` states it, and the
        // symbol's being apart from its sort's other symbols that carry it, at every symbol rule 5
        // does not name, its own anywhere equations notwithstanding (kk:t396-ctor-attribute-alone:
        // "a constructor that heads a written equation and is no such cell keeps both facts"). An
        // equation of the symbol's that contradicts them is [`Clause::EquatedConstructor`].
        let t818_here = in_t818_scope(declared);
        if declared.arity > 0
            && !(facts.one_way(declared.name)
                || parametric_one_ways.contains(declared.name)
                || t396_reaches(declared)
                || (has(attributes, INJECTIVE) && !same_head.contains(declared.name)))
        {
            if t818_here && t818_ruled {
                one_way_by_t818 += 1;
            } else {
                unstated(Fact::OneWay, Vec::new());
            }
        }
        let sort = declared.result_sort;
        let class = (t818_here && t818_bounded).then(|| root_class(&root_edges, declared.name));
        let mut unapart: Vec<String> = Vec::new();
        for other in constructor_like.iter().copied().chain(
            evaluated
                .iter()
                .copied()
                .skip_while(|other| other.name != declared.name)
                .skip(1),
        ) {
            if !same_sort(&symbols, declared.name, other.name)
                || overload_linked.contains(&(declared.name, other.name))
                || facts.apart(declared.name, other.name)
                || (t396_reaches(declared) && t396_reaches(other))
            {
                continue;
            }
            if t818_here && t818_partner(other) {
                if class
                    .as_ref()
                    .is_some_and(|class| !class.contains(other.name))
                {
                    apart_by_t818_class += 1;
                    continue;
                }
                if t818_ruled && scope_symbols.contains(other.name) {
                    apart_by_t818_congruence += 1;
                    continue;
                }
            }
            unapart.push(other.name.to_owned());
        }
        if !facts.apart(declared.name, injection_name) {
            for sub in relation.below(sort) {
                let on_cycle = sub == sort || relation.holds(sort, sub);
                if !on_cycle
                    && !is_sort_k(sort)
                    && class
                        .as_ref()
                        .is_some_and(|class| !class.contains(injection_name))
                {
                    apart_by_t818_class += 1;
                    continue;
                }
                unapart.push(injection_at(injection_name, sub, sort));
            }
        }
        if !unapart.is_empty() {
            unstated(Fact::Apart, unapart);
        }
    }

    // The one way of a function+anywhere symbol. It is evaluated, so its one way is a fact a
    // step relies on only where the run leaves an application of it unevaluated and asks whether
    // two of them share an element (a variable met twice, say): a missing fact of an evaluated
    // symbol, [`Clause::EvaluatedFactUnstated`] (Unjudged), as at an evaluated anywhere symbol
    // above. What states it: a written F3 sentence (also at a sort-parametric symbol), or
    // `injective{}()` under kk:t493-injective-attribute-alone's default injectivity-unless-equated
    // ((9) Key brings a symbol carrying it into that entry's scope), except at pattern (b), where the
    // symbol's own anywhere equation equates its terms and the attribute states nothing. No other
    // default reaches it: kk:t801-injective-function-symbol (2) leaves anywhere symbols out,
    // kk:t818-kore-anywhere-apart (7) leaves function symbols out ("a function symbol is not
    // among them"), so nothing here is credited to t818, and `constructor{}()` on a function
    // symbol is not read as a constructor's.
    for declared in symbols
        .iter()
        .filter(|declared| function_anywhere.contains(declared.name) && declared.arity > 0)
    {
        if !(facts.one_way(declared.name)
            || parametric_one_ways.contains(declared.name)
            || (has(declared.attributes, INJECTIVE) && !function_same_head.contains(declared.name)))
        {
            reading.unjudged.push(Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: Clause::EvaluatedFactUnstated(Fact::OneWay),
                symbols: vec![declared.name.to_owned()],
            });
        }
    }

    reading.t818 = T818Counts {
        apart_by_class: apart_by_t818_class,
        apart_by_congruence: apart_by_t818_congruence,
        one_way: one_way_by_t818,
    };

    // The right sides of evaluated symbols' equations.
    let mut many_valued: BTreeSet<(&str, usize)> = BTreeSet::new();
    for &(module, index, symbol, right) in &evaluations {
        if let Err(form) = one_valued_by_form(right)
            && many_valued.insert((module, index))
        {
            reading.unjudged.push(Reason {
                module: module.to_owned(),
                sentence: Some(index),
                clause: Clause::ManyValuedRightSide,
                symbols: vec![symbol.to_owned(), form.to_owned()],
            });
        }
    }

    let order = |reasons: &mut Vec<Reason>| {
        let module_order: BTreeMap<&str, usize> = definition
            .modules
            .iter()
            .enumerate()
            .map(|(order, module)| (module.name.as_str(), order))
            .collect();
        reasons.sort_by(|a, b| {
            (
                module_order.get(a.module.as_str()),
                a.sentence,
                &a.clause,
                &a.symbols,
            )
                .cmp(&(
                    module_order.get(b.module.as_str()),
                    b.sentence,
                    &b.clause,
                    &b.symbols,
                ))
        });
    };
    order(&mut reading.outside);
    order(&mut reading.unjudged);
    reading
}

/// Whether an anywhere equation axiom is in kk:t818-kore-anywhere-apart (7)'s first scope: its
/// sides, and the patterns its premise's `\in` conjuncts match, are built from variables,
/// domain values and `scope` symbols alone (an `\and` with `\top` read as its other operand),
/// and its premise is `\top`, `\in` conjuncts and `\and`s of them (no requires).
fn congruence_ruled(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
    fn term(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::Variable(variable) => variable.kind == VariableKind::Element,
            Pattern::DomainValue { .. } => true,
            Pattern::Application { symbol, arguments } => {
                symbol.sort_parameters.is_empty()
                    && scope.contains(symbol.name.as_str())
                    && arguments.iter().all(|argument| term(argument, scope))
            }
            Pattern::And { arguments, .. } => {
                let mut rest = arguments
                    .iter()
                    .filter(|operand| !matches!(operand, Pattern::Top { .. }));
                matches!((rest.next(), rest.next()), (Some(only), None) if term(only, scope))
            }
            _ => false,
        }
    }
    fn premise(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::Top { .. } => true,
            Pattern::And { arguments, .. } => {
                arguments.iter().all(|operand| premise(operand, scope))
            }
            Pattern::In { left, right, .. } => {
                matches!(left.as_ref(), Pattern::Variable(variable) if variable.kind == VariableKind::Element)
                    && term(right, scope)
            }
            _ => false,
        }
    }
    fn conclusion(pattern: &Pattern, scope: &BTreeSet<&str>) -> bool {
        match pattern {
            Pattern::Top { .. } => true,
            Pattern::And { arguments, .. } => {
                arguments.iter().all(|operand| conclusion(operand, scope))
            }
            Pattern::Equals { left, right, .. } => term(left, scope) && term(right, scope),
            _ => false,
        }
    }
    match pattern {
        Pattern::Implies { left, right, .. } => premise(left, scope) && conclusion(right, scope),
        other => conclusion(other, scope),
    }
}

/// The root class of `root` (kk:t818-kore-anywhere-apart (7)): `root`, and with each head in
/// the class the root of the other side of each equation in `edges` one side of which has
/// that root.
fn root_class<'a>(
    edges: &[(Option<&'a str>, Option<&'a str>)],
    root: &'a str,
) -> BTreeSet<&'a str> {
    let mut class = BTreeSet::from([root]);
    let mut work = vec![root];
    while let Some(name) = work.pop() {
        for (left, right) in edges {
            let (Some(left), Some(right)) = (*left, *right) else {
                continue;
            };
            for (from, to) in [(left, right), (right, left)] {
                if from == name && class.insert(to) {
                    work.push(to);
                }
            }
        }
    }
    class
}

/// Whether `pattern` is `\top`, or an `\and` of `\top`s: a premise that holds everywhere.
fn all_top(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Top { .. } => true,
        Pattern::And { arguments, .. } => arguments.iter().all(all_top),
        _ => false,
    }
}

/// Whether `pattern` is a predicate by its form: built from `\top`, `\bottom`, `\equals`,
/// `\in`, `\ceil` and `\floor` by the propositional connectives and quantifiers. A predicate
/// denotes the whole carrier or nothing, so it only restricts a term it is conjoined with.
fn is_predicate(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::Equals { .. }
        | Pattern::In { .. }
        | Pattern::Ceil { .. }
        | Pattern::Floor { .. } => true,
        Pattern::Not { argument, .. } => is_predicate(argument),
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
            arguments.iter().all(is_predicate)
        }
        Pattern::Implies { left, right, .. } | Pattern::Iff { left, right, .. } => {
            is_predicate(left) && is_predicate(right)
        }
        Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => is_predicate(body),
        _ => false,
    }
}

/// Whether a right side denotes at most one element at each valuation by its form, given that
/// each symbol it applies does: element variables, domain values, `\bottom` and applications
/// of such, and an `\and` of such a term with predicates or other terms. Otherwise the
/// connective that may give several elements.
fn one_valued_by_form(pattern: &Pattern) -> Result<(), &'static str> {
    match pattern {
        Pattern::Variable(variable) => match variable.kind {
            VariableKind::Element => Ok(()),
            VariableKind::Set => Err("set-variable"),
        },
        Pattern::DomainValue { .. } | Pattern::String(_) | Pattern::Bottom { .. } => Ok(()),
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => {
            arguments.iter().try_for_each(one_valued_by_form)
        }
        Pattern::And { arguments, .. } => {
            let mut terms = arguments.iter().filter(|operand| !is_predicate(operand));
            let Some(first) = terms.next() else {
                return Err("top");
            };
            let first = one_valued_by_form(first);
            if first.is_ok() || terms.any(|term| one_valued_by_form(term).is_ok()) {
                Ok(())
            } else {
                first
            }
        }
        Pattern::Or { arguments, .. } if exclusive_alternatives(arguments) => Ok(()),
        other => Err(connective(other)),
    }
}

/// Whether the disjuncts of an `\or` each denote at most one element and at most one of them
/// any element at each valuation: each is `\and(\equals(v, c), t)` (in either order), with
/// one condition `c` for all of them, each `v` a different one of the Boolean literals
/// `\dv{SortBool{}}("true")` and `\dv{SortBool{}}("false")`, and each `t` one-valued by its
/// form. This is the form a conditional right side takes (an `#if` lowered to its two guarded
/// branches). The two literals are two different elements of the hooked Boolean sort, so `c`,
/// at most one element at each valuation (one-valued by its form), equals at most one of them:
/// at most one disjunct is not empty.
fn exclusive_alternatives(disjuncts: &[Pattern]) -> bool {
    let mut condition: Option<&Pattern> = None;
    let mut values: Vec<&Pattern> = Vec::new();
    for disjunct in disjuncts {
        let Pattern::And { arguments, .. } = disjunct else {
            return false;
        };
        let [first, second] = arguments.as_slice() else {
            return false;
        };
        let (guard, term) = if is_predicate(first) {
            (first, second)
        } else {
            (second, first)
        };
        let Pattern::Equals { left, right, .. } = guard else {
            return false;
        };
        let (value, tested) = match (left.as_ref(), right.as_ref()) {
            (value @ Pattern::DomainValue { .. }, tested) => (value, tested),
            (tested, value @ Pattern::DomainValue { .. }) => (value, tested),
            _ => return false,
        };
        let boolean = matches!(value, Pattern::DomainValue { sort, value }
            if matches!(sort, Sort::Application { name, arguments }
                if name == SORT_BOOL && arguments.is_empty())
                && matches!(value.as_utf8(), Ok("true" | "false")));
        if !boolean {
            return false;
        }
        if one_valued_by_form(term).is_err() || one_valued_by_form(tested).is_err() {
            return false;
        }
        match condition {
            None => condition = Some(tested),
            Some(seen) if seen == tested => {}
            Some(_) => return false,
        }
        if values.contains(&value) {
            return false;
        }
        values.push(value);
    }
    !values.is_empty()
}

/// The pair `(A, B)` an axiom's `subsort{A, B}()` attribute names.
fn subsort_pair(attributes: &Attributes) -> Option<(&Sort, &Sort)> {
    let Some(Pattern::Application { symbol, .. }) = attribute(attributes, SUBSORT) else {
        return None;
    };
    match symbol.sort_parameters.as_slice() {
        [sub, sup] => Some((sub, sup)),
        _ => None,
    }
}

/// Whether `pattern` is the one-value sentence of an injection at `sub, sup`:
/// `\exists{R}(V:sup, \equals{sup, R}(V:sup, inj{sub, sup}(X:sub)))`, `X` an element variable.
fn injection_one_value(
    injections: &BTreeSet<&str>,
    pattern: &Pattern,
    sub: &Sort,
    sup: &Sort,
) -> bool {
    let Pattern::Exists { variable, body, .. } = pattern else {
        return false;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return false;
    };
    let bound = matches!(left.as_ref(), Pattern::Variable(value)
        if value.name == variable.name && value.sort == *sup && variable.sort == *sup);
    let applied = matches!(right.as_ref(), Pattern::Application { symbol, arguments }
        if injections.contains(symbol.name.as_str())
            && symbol.sort_parameters.len() == 2
            && symbol.sort_parameters[0] == *sub
            && symbol.sort_parameters[1] == *sup
            && matches!(arguments.as_slice(), [Pattern::Variable(argument)]
                if argument.kind == VariableKind::Element && argument.sort == *sub));
    bound && applied
}

/// Whether `sort` holds no sort variable.
fn concrete(sort: &Sort) -> bool {
    match sort {
        Sort::Variable(_) => false,
        Sort::Application { arguments, .. } => arguments.iter().all(concrete),
    }
}

/// The written subsort relation, closed under transitivity: for each sort, the sorts below it.
struct SubsortRelation<'d> {
    lower: BTreeMap<&'d Sort, BTreeSet<&'d Sort>>,
}

impl<'d> SubsortRelation<'d> {
    fn closing(written_below: &BTreeMap<&'d Sort, BTreeSet<&'d Sort>>) -> Self {
        let mut lower = BTreeMap::new();
        for (sup, subs) in written_below {
            let mut seen: BTreeSet<&Sort> = BTreeSet::new();
            let mut work: Vec<&Sort> = subs.iter().copied().collect();
            while let Some(sub) = work.pop() {
                if seen.insert(sub)
                    && let Some(next) = written_below.get(sub)
                {
                    work.extend(next.iter().copied());
                }
            }
            lower.insert(*sup, seen);
        }
        Self { lower }
    }

    /// Whether `sub < sup` in the relation.
    fn holds(&self, sub: &Sort, sup: &Sort) -> bool {
        self.lower.get(sup).is_some_and(|below| below.contains(sub))
    }

    /// The sorts below `sup`.
    fn below<'r>(&'r self, sup: &Sort) -> impl Iterator<Item = &'d Sort> + 'r {
        self.lower.get(sup).into_iter().flatten().copied()
    }
}

/// Whether `sort` is `SortK`, the sort of K sequences.
fn is_sort_k(sort: &Sort) -> bool {
    matches!(sort, Sort::Application { name, arguments } if name == SORT_K && arguments.is_empty())
}

/// The injection `injection` at `sub, sup`, printed, as a reason names it.
fn injection_at(injection: &str, sub: &Sort, sup: &Sort) -> String {
    Symbol {
        name: injection.to_owned(),
        sort_parameters: vec![sub.clone(), sup.clone()],
    }
    .to_string()
}

/// Whether a declaration is a function's: marked `function{}()`.
fn is_function(declared: &Declared<'_>) -> bool {
    has(declared.attributes, FUNCTION)
}

/// Each `(hooked, attributes, name)` of the symbol declarations of `scope`.
fn declarations_in_scope<'d>(
    scope: &[&'d Module],
) -> impl Iterator<Item = (bool, &'d Attributes, &'d str)> {
    scope
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                attributes,
                ..
            } => Some((*hooked, attributes, symbol.name.as_str())),
            _ => None,
        })
}

/// The argument sorts of the symbol `name`'s one declaration in `definition`.
fn argument_sorts_of<'d>(definition: &'d Definition, name: &str) -> Option<&'d [Sort]> {
    let mut found = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                ..
            } if symbol.name == name => Some(argument_sorts.as_slice()),
            _ => None,
        });
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

/// Whether `f` and `g` are declared at one result sort among `symbols`.
fn same_sort(symbols: &[Declared<'_>], f: &str, g: &str) -> bool {
    let sort = |name: &str| {
        symbols
            .iter()
            .find(|declared| declared.name == name)
            .map(|declared| declared.result_sort)
    };
    matches!((sort(f), sort(g)), (Some(a), Some(b)) if a == b)
}

/// The names of the sorts `definition` declares `hooked-sort` or with a `hook` attribute.
fn hooked_sorts(definition: &Definition) -> BTreeSet<&str> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                attributes,
                ..
            } if *hooked || has(attributes, "hook") => Some(name.as_str()),
            _ => None,
        })
        .collect()
}

fn sort_is_hooked(hooked: &BTreeSet<&str>, sort: &Sort) -> bool {
    matches!(sort, Sort::Application { name, .. } if hooked.contains(name.as_str()))
}
