//! The form rewrites of a KORE definition's text (`kore::form_rewrites`), as the JSON the
//! binding returns: `{ text, applied }`.
//!
//! - `wrapRewriteSides`: each side `φ` of each rewrite axiom becomes `\and{S}(\top{S}(), φ)`, `S`
//!   the rewrite's sort, which denotes what `φ` denotes in every model.
//! - `addHasDomainValues`: `hasDomainValues{}()` is added to each sort declaration that carries a
//!   `hook` attribute and lacks it; a hookless sort is never touched.
//! - `addKPrelude`: the emitted prelude's `SortK`, `SortKItem` and `inj` declarations and `inj`'s
//!   `simplification` axiom open a one-module case (`k_rust::llvm_wrap::add_k_prelude`), except
//!   those the case already holds identically, which are reported `reused`.
//! - `markFreeConstructors`: those of `constructor{}()`, `functional{}()` and `injective{}()` it
//!   lacks are added to each symbol declaration marked neither function nor constructor whose own
//!   marks show no evaluation. This one takes a named hypothesis, "every non-function symbol is a
//!   free constructor", of which all three marks are statements, and reports it
//!   (`{ text, hypothesis, applied, left }`).
//!
//! Every byte outside the change is kept, and the text written is parsed again and checked.
//!
//! The module uses no Node-API item, so `tests/form_rewrites.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use k_rust::kore::form_rewrites::{
    self, ConstructorMarked, DomainValuesAdded, RewriteWrap, SentenceAdded, SymbolLeft,
};
use serde_json::{Value, json};

/// [`form_rewrites::wrap_rewrite_sides`] as JSON: `text`, and `applied`, one object per rewrite
/// reached, in module and sentence order: `module`, `sentence` (its index among the module's
/// sentences, every kind counted), `rewrite` (its index among the axiom's rewrites, 0 for an axiom
/// that is one rewrite), `sort` (the rewrite's sort as KORE writes it), and `left` and `right`,
/// each `"wrapped"` or `"already-wrapped"`.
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
/// - `left`: one object per declaration marked neither function nor constructor and left so,
///   because a mark of its own shows it evaluated: `module`, `sentence`, `symbol`, and `mark`
///   (`hooked-symbol`, or the attribute's name: `hook`, `sortInjection`, `anywhere`, ...).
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
