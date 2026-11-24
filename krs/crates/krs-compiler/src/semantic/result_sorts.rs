//! The sort of an equation's, a simplification's and an `anywhere` rule's result
//! (`krs::analysis::invalid-term`).
//!
//! An equation or a simplification states that the application its subject writes equals its
//! result: an application of a function whose result sort is `S` has, wherever it has one, a
//! value of `S`. So the result's sort must be `S` or a sort below it. A result of another sort
//! (a `Stmt` for an `Int` function) states an equality no value satisfies: no value of the
//! result's sort is a value of the application's, so the sentence is ill-sorted, whatever sort
//! the author's signature writes around it.
//!
//! An `anywhere` rule replaces a term its subject matches wherever the term stands, inside any
//! other term, and a term of the subject's sort `S` stands where only a term of `S` may (a field
//! of sort `S`). So its result's sort must be `S` or a sort below it too: a result of another
//! sort would put, where the subject stood as such a field, a term that is no term there.

use krs_ir::SentenceKind;
use krs_ir_levels::{IrSortRef, SemanticModule, definedness::Sorts};

use super::error::DescriptorLoweringError;
use super::overload::sort_name;

/// Refuses the first equation, term simplification or `anywhere` rule whose result's sort is not
/// below its subject's ([module docs](self)).
///
/// # Errors
///
/// Returns [`DescriptorLoweringError::InvalidTerm`] for the first such sentence.
pub(super) fn check_result_sorts(
    modules: &[SemanticModule],
) -> Result<(), DescriptorLoweringError> {
    let sorts = Sorts::of_modules(modules);
    for rule in modules.iter().flat_map(SemanticModule::rules) {
        let what = match rule.kind() {
            SentenceKind::Equation => "equation",
            SentenceKind::Simplification => "simplification",
            SentenceKind::Transition if rule.anywhere().is_some() => "anywhere rule",
            _ => continue,
        };
        let Some(body) = rule.body() else {
            continue;
        };
        if body.local_term().is_some() {
            continue;
        }
        let (subject, result) = (body.from().sort(), body.to().sort());
        // A sort parameter is the signature's own, which no term has.
        // Every sort is below `K`, a sequence of items.
        if matches!(subject, IrSortRef::Builtin(krs_ir::BuiltinSort::KSequence))
            || matches!(subject, IrSortRef::Parameter(_))
            || matches!(result, IrSortRef::Parameter(_))
            || sorts.is_subsort(result, subject)
        {
            continue;
        }
        let (subject, result) = (sort_name(subject), sort_name(result));
        let name = rule.id().item_name();
        let detail = if rule.kind() == SentenceKind::Transition {
            format!(
                "the result of {what} `{name}` has sort `{result}`, which is not below `{subject}`, the sort of its subject: an `anywhere` rule replaces the term its subject matches where that term stands, inside any other term, and where it stands as a field of sort `{subject}` a term of sort `{result}` is no term; write a result of sort `{subject}`, or of a sort below it, or drop `anywhere` for a step that replaces the computation's first item"
            )
        } else {
            format!(
                "the result of {what} `{name}` has sort `{result}`, which is not below `{subject}`, the sort of the application its subject writes: the {what} states that the application equals its result, and no term of sort `{result}` is a value of sort `{subject}`; write a result of sort `{subject}`, or of a sort below it",
            )
        };
        return Err(DescriptorLoweringError::InvalidTerm {
            id: Box::new(rule.id().clone()),
            detail,
            range: body
                .to()
                .origin()
                .origin()
                .exact_authored_range()
                .map(Box::new),
        });
    }
    Ok(())
}
