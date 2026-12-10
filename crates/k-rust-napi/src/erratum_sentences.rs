//! The erratum sentences of a KORE text: each sentence of a module and of every module it
//! imports, transitively, that k-rust-kore's errata matcher (`kore::errata::matching`) names, with
//! the entry that rules it, and each held-open sentence (`kore::errata::held_open`,
//! kk:t207-hook-result-sort (3)), with the entry that holds it open: the sentences a reader of the
//! text's theory holds out of it, as kore.k's `erratumOf` names them.
//!
//! The errata matcher is the one function krust's emission calls to leave a sentence out of the
//! text it writes, so the errata reported are the ones krust's emission leaves out (a held-open
//! sentence it writes); a sentence the matcher learns to name is reported without any change
//! here. Each sentence is read in the whole text, as the backend reads a text it loads.
//!
//! The module uses no Node-API item, so `tests/erratum_sentences.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::collections::BTreeSet;

use k_rust::kore::{
    ast::{Definition, Sentence},
    errata,
    parser::parse_definition,
    printer::Printer,
};

/// One sentence the errata matcher names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Found {
    /// The id of the catalogue entry that rules the erratum (`Erratum::id`).
    pub entry: &'static str,
    /// The module that writes the sentence.
    pub module: String,
    /// The sentence's position among its module's sentences, from 0, every kind counted.
    pub sentence_index: usize,
    /// The sentence as `printer` prints it.
    pub text: String,
}

/// The erratum sentences of the module `module_name` of the KORE definition `text` and of every
/// module it imports, transitively, in the order the text writes the modules and, within one, the
/// sentences. A text that does not parse, a module name the text does not declare, and an import
/// of a module the text does not declare are errors.
pub fn erratum_sentences(
    text: &str,
    module_name: &str,
    printer: Printer,
) -> Result<Vec<Found>, String> {
    let definition =
        parse_definition(text).map_err(|error| format!("not a KORE definition: {error}"))?;
    let imported = import_closure(&definition, module_name)?;
    let declarations = errata::Declarations::indexed(&definition)
        .with_subsort_scope(imported.iter().map(|name| name.to_string()));
    Ok(definition
        .modules
        .iter()
        .filter(|module| imported.contains(module.name.as_str()))
        .flat_map(|module| {
            let declarations = &declarations;
            module
                .sentences
                .iter()
                .enumerate()
                .filter_map(move |(sentence_index, sentence)| {
                    let entry = errata::matching_in(declarations, sentence)
                        .map(errata::Erratum::id)
                        .or_else(|| {
                            errata::held_open(declarations, sentence).map(errata::HeldOpen::id)
                        })?;
                    Some(Found {
                        entry,
                        module: module.name.clone(),
                        sentence_index,
                        text: printer.print_sentence(sentence),
                    })
                })
        })
        .collect())
}

/// The names of `module_name` and of every module it imports, transitively.
fn import_closure<'a>(
    definition: &'a Definition,
    module_name: &'a str,
) -> Result<BTreeSet<&'a str>, String> {
    let declared = |name: &str| definition.modules.iter().find(|module| module.name == name);
    let Some(named) = declared(module_name) else {
        return Err(format!("no module {module_name:?} in the KORE definition"));
    };
    let mut reached = BTreeSet::from([module_name]);
    let mut pending = vec![named];
    while let Some(module) = pending.pop() {
        for sentence in &module.sentences {
            let Sentence::Import { module: target, .. } = sentence else {
                continue;
            };
            let Some(imported) = declared(target) else {
                return Err(format!(
                    "module {:?} imports {target:?}, which is not in the KORE definition",
                    module.name
                ));
            };
            if reached.insert(target.as_str()) {
                pending.push(imported);
            }
        }
    }
    Ok(reached)
}
