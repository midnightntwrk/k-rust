//! The form rewrites of a KORE definition's text (`kore::form_rewrites`), as the JSON the
//! binding returns: `{ text, applied }`.
//!
//! - `wrapRewriteSides`: each side `φ` of each rewrite axiom becomes `\and{S}(\top{S}(), φ)`, `S`
//!   the rewrite's sort, which denotes what `φ` denotes in every model; except a left side
//!   `\and{S}(L, Q)` holding a requires clause `Q` (`\equals{T,S}(c, \dv{T}("true"))`), which
//!   becomes `\and{S}(Q, L)`, of the same denotation since `\and` is commutative.
//! - `addHasDomainValues`: `hasDomainValues{}()` is added to each sort declaration that carries a
//!   `hook` attribute and lacks it; a hookless sort is never touched.
//! - `addKPrelude`: the emitted prelude's `SortK`, `SortKItem` and `inj` declarations and `inj`'s
//!   `simplification` axiom open a one-module case (`k_rust::llvm_wrap::add_k_prelude`), except
//!   those the case already holds identically, which are reported `reused`.
//! - `markFreeConstructors`: those of `constructor{}()`, `functional{}()` and `injective{}()` it
//!   lacks are added to each symbol declaration marked neither function nor constructor whose own
//!   marks show no evaluation, other than one whose result sort carries a sort hook.
//!   This one takes a named hypothesis, "every non-function symbol is a
//!   free constructor", of which all three marks are statements, and reports it
//!   (`{ text, hypothesis, applied, left }`).
//! - `kompileShape`: a conversion, not a rewrite: it writes the control kompile writes for the
//!   same declarations as far as their constructors go (marks, functional, injectivity,
//!   no-confusion and no-junk axioms), which states them itself and takes no hypothesis beyond
//!   the t397 default reading, recorded in `readings`: for a symbol it leaves at a hooked sort it
//!   writes only the functional axiom its own `functional{}()` states, read by that default
//!   (`{ text, applied, skipped, left, contradictions, readings }`).
//!
//! Every byte outside the change is kept, and the text written is parsed again and checked.
//!
//! The module uses no Node-API item, so `tests/form_rewrites.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use k_rust::kore::form_rewrites::{
    self, ConstructorMarked, DomainValuesAdded, IdentityApplied, NoJunkSkipped, RewriteWrap,
    SentenceAdded, ShapeAdded, ShapeContradiction, SymbolLeft,
};
use serde_json::{Value, json};

/// [`form_rewrites::wrap_rewrite_sides`] as JSON: `text`, and `applied`, one object per rewrite
/// reached, in module and sentence order: `module`, `sentence` (its index among the module's
/// sentences, every kind counted), `rewrite` (its index among the axiom's rewrites, 0 for an axiom
/// that is one rewrite), `sort` (the rewrite's sort as KORE writes it), and `left` and `right`,
/// each `"wrapped"` or `"already-wrapped"`; `left` may also be `"requires-moved-first"` (its
/// requires clause written first) or `"requires-first"` (already so, left as is).
///
/// # Errors
///
/// A text that does not parse; an axiom holding a `\rewrites` off its spine, refused with a
/// reason naming the module and sentence; and a text written that does not read back as asked.
pub fn wrap_rewrite_sides(text: &str) -> Result<String, String> {
    let rewritten = form_rewrites::wrap_rewrite_sides(text).map_err(|error| error.to_string())?;
    let applied: Vec<Value> = rewritten.applied.iter().map(wrap_json).collect();
    Ok(json!({ "text": rewritten.text, "applied": applied }).to_string())
}

/// [`form_rewrites::add_has_domain_values`] as JSON: `text`, and `applied`, one object per sort
/// declaration given the attribute, in module and sentence order: `module`, `sentence` (its index
/// among the module's sentences, every kind counted), and `sort` (the sort's name).
///
/// # Errors
///
/// A text that does not parse, and a text written that does not read back as asked.
pub fn add_has_domain_values(text: &str) -> Result<String, String> {
    let rewritten =
        form_rewrites::add_has_domain_values(text).map_err(|error| error.to_string())?;
    let applied: Vec<Value> = rewritten.applied.iter().map(added_json).collect();
    Ok(json!({ "text": rewritten.text, "applied": applied }).to_string())
}

/// [`k_rust::llvm_wrap::add_k_prelude`] as JSON: `text`, and `applied`, one object per sentence
/// written, in the order written, then one per sentence of the case equal to one it would have
/// written, in sentence order: `module`, `sentence` (its index among the module's sentences in
/// the text written), `kind` (`sort`, `symbol` or `axiom` for a sentence written, `reused` for one
/// the case held) and `name` (the name it declares, or `null` for the axiom).
///
/// # Errors
///
/// A text that does not parse; one with other than one module; one declaring `inj`, `kseq`,
/// `dotk`, `SortK` or `SortKItem` other than by one sentence equal to the prelude's, refused
/// naming each with its sentences; and a text written that does not read back as asked.
pub fn add_k_prelude(text: &str) -> Result<String, String> {
    let rewritten = k_rust::llvm_wrap::add_k_prelude(text).map_err(|error| error.to_string())?;
    let applied: Vec<Value> = rewritten.applied.iter().map(sentence_json).collect();
    Ok(json!({ "text": rewritten.text, "applied": applied }).to_string())
}

/// [`form_rewrites::mark_free_constructors`] as JSON. Unlike the rewrites above it does not keep
/// the text's meaning: it takes the hypothesis `"every-non-function-symbol-is-a-free-constructor"`.
/// The object holds:
///
/// - `text`;
/// - `hypothesis`: that hypothesis's name exactly when `applied` is not empty, so an answer on
///   `text` holds under it, and `null` where nothing was marked and `text` is the input;
/// - `applied`: one object per symbol declaration marked a free constructor, in module and
///   sentence order: `module`, `sentence` (its index among the module's sentences, every kind
///   counted), `symbol` (its name), `marks` (the attributes added, in the order written: those of
///   `constructor`, `functional` and `injective` it lacked) and `hypothesis` (the name above);
/// - `left`: one object per declaration marked neither function nor constructor and left so:
///   `module`, `sentence`, `symbol`, `mark` and `reason` (in words, naming the symbol). `mark` is
///   `hooked-symbol` or the name of an attribute of its own (`hook`, `sortInjection`, `anywhere`,
///   ...), which shows it evaluated, or `result-sort-hook`: no mark of its own shows it
///   evaluated, and its result sort carries a `hook` attribute, which fixes that sort's elements,
///   whatever other attributes it carries.
///
/// # Errors
///
/// A text that does not parse; an unmarked declaration carrying an attribute the classification
/// does not know, or a symbol it would mark that heads an operand of an `\equals` on an axiom's
/// spine, refused for the whole text with a reason naming the module and sentence; and a text
/// written that does not read back as asked.
pub fn mark_free_constructors(text: &str) -> Result<String, String> {
    let rewritten =
        form_rewrites::mark_free_constructors(text).map_err(|error| error.to_string())?;
    let applied: Vec<Value> = rewritten.applied.iter().map(marked_json).collect();
    let left: Vec<Value> = rewritten.left.iter().map(left_json).collect();
    Ok(json!({
        "text": rewritten.text,
        "hypothesis": rewritten.hypothesis,
        "applied": applied,
        "left": left,
    })
    .to_string())
}

/// [`form_rewrites::kompile_shape`] as JSON. A conversion, not a rewrite of the input: the text
/// written is a new control, the one kompile writes for the same declarations as far as their
/// constructors and total functions go, and it states the marks and axioms added itself, so no
/// hypothesis is taken.
/// The object holds:
///
/// - `text`;
/// - `applied`: one object per mark or axiom added, marks and attributes in sentence order, then
///   the new axioms in the order written: `module`, `sentence` (its index among the module's
///   sentences in the text written), `symbol` (the constructor, `inj` for the injection
///   composition axiom, `null` for a no-junk axiom), `other` (the other constructor of a
///   no-confusion axiom, else `null`), `sort`, and `added`: `constructor-mark`,
///   `functional-mark`, `injective-mark`, `functional-axiom`, `injectivity-axiom`,
///   `no-confusion-axiom`, `no-junk-axiom`, `injection-composition-axiom`, `assoc-axiom`,
///   `idem-axiom`, `unit-axiom` (a function's law its mark states), or `functional-attribute` /
///   `constructor-attribute` / `simplification-attribute` / `assoc-attribute` /
///   `idem-attribute` / `unit-attribute` for an axiom the text already stated, given kompile's
///   attribute;
/// - `skipped`: one object per sort with constructors or subsorts given no no-junk axiom:
///   `module`, `sort`, and `reason` (`domain-values`, `dv-in-text` or `not-declared`);
/// - `left`: one object per symbol declaration marked neither function nor constructor whose
///   result sort carries a `hook` attribute, left unmarked, as `markFreeConstructors` leaves it,
///   and per anywhere symbol at such a sort (`markFreeConstructors` leaves it for its `anywhere`
///   mark): `module`, `sentence`, `symbol`, `mark` (`result-sort-hook`) and `reason`. No axiom is
///   written for such a symbol but its functional axiom where its declaration carries
///   `functional{}()` (listed in `applied` as `functional-axiom`, or `functional-attribute`
///   where the text already states it), and no mark is added to it;
/// - `readings`: the readings of the input's attributes taken in what was added, each a catalogue
///   reading id: `["kk:t397-functional-attribute-alone#functional-axiom"]` (functional{}() read
///   as its functional axiom (t397 default), the entry's default reading) exactly when `applied`
///   names a symbol of `left`, else `[]`;
/// - `contradictions`: one object per pair of axioms of the control written that deny each other
///   where the sorts they quantify over are inhabited, in sentence order: `module`, `sentence`
///   (the overload equation's index, the same in input and output), `symbol` (`f`, the anywhere
///   symbol), `other` (`g`, its overload), `sort` (`f`'s, as KORE writes it), and `kind`
///   (`overload-vs-no-confusion`: `g` is a constructor of `f`'s sort, so the control holds both
///   their overload equation and their no-confusion axiom). Inhabitation is not tested. Reported
///   on every run, a run on the function's own output included, where `applied` is empty.
///
/// # Errors
///
/// A text that does not parse; one with other than one module; a symbol of another class than
/// function, constructor, kompile's sort injection or an anywhere symbol as kompile declares one
/// (it gets a constructor's axioms and no mark, except at a hooked sort, where it is left), an axiom whose `symbol-overload` attribute names
/// an anywhere symbol and is not kompile's overload equation, a symbol with an attribute the
/// classification does not know, a constructor with sort parameters, a symbol left at a hooked
/// sort that carries `functional{}()` with a sort parameter that is no sort variable (one named
/// `R` is no obstacle: its axiom binds its result sort with a fresh name), an axiom equating a
/// constructor's
/// applications, or a subsort relation kompile's axioms would not state (a `subsort` attribute
/// off kompile's subsort axiom, a cycle, `inj` applied outside the closure, a constructor named
/// as an overloading symbol), refused with a reason naming the module and sentence; and a text
/// written that does not read back as asked.
pub fn kompile_shape(text: &str) -> Result<String, String> {
    let shaped = form_rewrites::kompile_shape(text).map_err(|error| error.to_string())?;
    let applied: Vec<Value> = shaped.applied.iter().map(shape_json).collect();
    let skipped: Vec<Value> = shaped.skipped.iter().map(skipped_json).collect();
    let left: Vec<Value> = shaped.left.iter().map(left_json).collect();
    let contradictions: Vec<Value> = shaped
        .contradictions
        .iter()
        .map(contradiction_json)
        .collect();
    Ok(json!({
        "text": shaped.text,
        "applied": applied,
        "skipped": skipped,
        "left": left,
        "contradictions": contradictions,
        "readings": shaped.readings,
    })
    .to_string())
}

fn contradiction_json(contradiction: &ShapeContradiction) -> Value {
    json!({
        "module": contradiction.module,
        "sentence": contradiction.sentence,
        "symbol": contradiction.symbol,
        "other": contradiction.other,
        "sort": contradiction.sort,
        "kind": contradiction.kind,
    })
}

fn shape_json(added: &ShapeAdded) -> Value {
    json!({
        "module": added.module,
        "sentence": added.sentence,
        "symbol": added.symbol,
        "other": added.other,
        "sort": added.sort,
        "added": added.added.as_str(),
    })
}

fn skipped_json(skipped: &NoJunkSkipped) -> Value {
    json!({
        "module": skipped.module,
        "sort": skipped.sort,
        "reason": skipped.reason,
    })
}

fn marked_json(marked: &ConstructorMarked) -> Value {
    json!({
        "module": marked.module,
        "sentence": marked.sentence,
        "symbol": marked.symbol,
        "marks": marked.marks,
        "hypothesis": marked.hypothesis,
    })
}

fn left_json(left: &SymbolLeft) -> Value {
    json!({
        "module": left.module,
        "sentence": left.sentence,
        "symbol": left.symbol,
        "mark": left.mark,
        "reason": left.reason,
    })
}

fn sentence_json(added: &SentenceAdded) -> Value {
    json!({
        "module": added.module,
        "sentence": added.sentence,
        "kind": added.kind,
        "name": added.name,
    })
}

fn wrap_json(wrap: &RewriteWrap) -> Value {
    json!({
        "module": wrap.module,
        "sentence": wrap.sentence,
        "rewrite": wrap.rewrite,
        "sort": wrap.sort,
        "left": wrap.left.as_str(),
        "right": wrap.right.as_str(),
    })
}

fn added_json(added: &DomainValuesAdded) -> Value {
    json!({
        "module": added.module,
        "sentence": added.sentence,
        "sort": added.sort,
    })
}

// The named identities (`kore::form_rewrites::Identity`): each rewrite's JSON is `{ text, applied }`,
// one `applied` object per place an identity was applied, in module and sentence order:
// `module`, `sentence` (its index among the module's sentences in the input, every kind counted),
// `identity` (the identity's name), `statement` (the identity as an equation), `sort` (the sort at
// which it applied, as KORE writes it) and `name` (the variable written, the alias dropped, or
// `null`).

/// [`form_rewrites::name_left_side_tops`] as JSON: `top-argument-fresh-variable`,
/// `and-top-left-unit` and `and-top-right-unit` at application arguments on rules' left sides.
///
/// # Errors
///
/// A text that does not parse, and a text written that does not read back as asked.
pub fn name_left_side_tops(text: &str) -> Result<String, String> {
    identity_rewrite(form_rewrites::name_left_side_tops(text))
}

/// [`form_rewrites::terminate_equation_arguments`] as JSON: `and-top-right-unit`, read right to
/// left, at the bare `\in` that ends an equation's argument conjunction.
///
/// # Errors
///
/// A text that does not parse, and a text written that does not read back as asked.
pub fn terminate_equation_arguments(text: &str) -> Result<String, String> {
    identity_rewrite(form_rewrites::terminate_equation_arguments(text))
}

/// [`form_rewrites::bind_membership_variables`] as JSON: `membership-as-pattern` at each `\in`
/// conjunct of an equation's arguments whose variable is named on its right or in its requires.
///
/// # Errors
///
/// A text that does not parse, and a text written that does not read back as asked.
pub fn bind_membership_variables(text: &str) -> Result<String, String> {
    identity_rewrite(form_rewrites::bind_membership_variables(text))
}

/// [`form_rewrites::drop_unapplied_aliases`] as JSON: `unapplied-alias-dropped` for each alias
/// holding a `\mu`, `\nu` or `\next` that no pattern of the text or of `also` applies.
///
/// # Errors
///
/// A text that does not parse, a pattern of `also` that does not parse, and a text written that
/// does not read back as asked.
pub fn drop_unapplied_aliases(text: &str, also: &[&str]) -> Result<String, String> {
    identity_rewrite(form_rewrites::drop_unapplied_aliases(text, also))
}

fn identity_rewrite(
    rewritten: Result<form_rewrites::Rewritten<IdentityApplied>, form_rewrites::FormRewriteError>,
) -> Result<String, String> {
    let rewritten = rewritten.map_err(|error| error.to_string())?;
    let applied: Vec<Value> = rewritten.applied.iter().map(identity_json).collect();
    Ok(json!({ "text": rewritten.text, "applied": applied }).to_string())
}

fn identity_json(applied: &IdentityApplied) -> Value {
    json!({
        "module": applied.module,
        "sentence": applied.sentence,
        "identity": applied.identity.as_str(),
        "statement": applied.identity.statement(),
        "sort": applied.sort,
        "name": applied.name,
    })
}
