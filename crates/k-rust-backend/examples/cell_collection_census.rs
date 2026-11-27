//! Report the cell collections a compiled definition's load reads, and where an instance's
//! injection into its collection can be kept (registry row `cell-below-its-collection`,
//! kk:t260, decided `one-cell-collection`).
//!
//! ```text
//! cell_collection_census LABEL DEFINITION.kore MAIN-MODULE [LABEL DEFINITION.kore MAIN-MODULE ...]
//! ```
//!
//! A MAIN-MODULE of `-` names the definition's last module, where krust's `kcompile` writes the
//! main one.
//!
//! Each definition is loaded with [`BackendDefinition::internalize`], and every sort the load
//! marks as a cell collection is reported: its collection hook and, at a `MAP.Map` one, the key
//! equations the load found ([`BackendDefinition::cell_collection_key_equations`]) and the
//! number of instance cells (`query::cell_collection_parts`). A Map collection with zero or
//! several key equations keeps the injection of every instance; one with exactly one keeps it for
//! every instance that is not an application of the equation's cell (a variable, a function
//! application, another instance cell). Collection sorts with a collection cell or an instance cell
//! whose parts the reader test refuses are named too, as `refused` (a library `Map` that a cell
//! holds, say): the load reads them as no cell collection.
//!
//! One line per definition is printed: `LABEL<TAB>status<TAB>details`, where status is
//! `none` (no cell collection), `set/list` (only Set or List cell collections, whose one-instance
//! form is always built), `keyed` (every Map collection has exactly one key equation and
//! one instance cell), `partial` (exactly one key equation but several instance cells) or `kept`
//! (some Map collection has zero or several key equations).
//!
//! `cargo run -p k-rust-backend --example cell_collection_census -- ...`

use std::process::ExitCode;

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::term::Sort;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{self, CellCollectionHook};

fn census(label: &str, path: &str, main_module: &str) -> Result<String, String> {
    let text = std::fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let syntax = parse_definition(&text).map_err(|error| format!("parse: {error}"))?;
    let main_module = match main_module {
        "-" => syntax
            .modules
            .last()
            .map(|module| module.name.clone())
            .ok_or("no module")?,
        name => name.to_owned(),
    };
    let definition = BackendDefinition::internalize(&syntax, &main_module)
        .map_err(|error| format!("load {main_module}: {error}"))?;
    let mut details = Vec::new();
    let mut status = "none";
    for name in definition.sorts().keys() {
        let sort = Sort::simple(name.clone());
        let Some(equations) = definition.cell_collection_key_equations(&sort) else {
            if let Some(parts) = query::cell_collection_parts(&syntax, name)
                && !parts.passes()
                && !(parts.collection_cells.is_empty() && parts.instances.is_empty())
            {
                details.push(format!("{name}:refused"));
            }
            continue;
        };
        let parts = query::cell_collection_parts(&syntax, name);
        let instances = parts.as_ref().map_or(0, |parts| parts.instances.len());
        match parts.map(|parts| parts.hook) {
            Some(CellCollectionHook::Map) => {
                let keys = equations
                    .iter()
                    .map(|(function, cell, position)| format!("{function}({cell})#{position}"))
                    .collect::<Vec<_>>();
                let verdict = match (equations.len(), instances) {
                    (1, 1) => "keyed",
                    (1, _) => "partial",
                    _ => "kept",
                };
                status = match (status, verdict) {
                    (_, "kept") | ("kept", _) => "kept",
                    (_, "partial") | ("partial", _) => "partial",
                    _ => "keyed",
                };
                details.push(format!(
                    "{name}:Map instances={instances} key-equations={} [{}] {verdict}",
                    equations.len(),
                    keys.join(", ")
                ));
            }
            Some(CellCollectionHook::Set) => {
                if status == "none" {
                    status = "set/list";
                }
                details.push(format!("{name}:Set instances={instances}"));
            }
            Some(CellCollectionHook::List) => {
                if status == "none" {
                    status = "set/list";
                }
                details.push(format!("{name}:List instances={instances}"));
            }
            None => details.push(format!("{name}:unreadable-parts")),
        }
    }
    Ok(format!("{label}\t{status}\t{}", details.join("; ")))
}

fn main() -> ExitCode {
    let arguments = std::env::args().skip(1).collect::<Vec<_>>();
    if arguments.is_empty() || arguments.len() % 3 != 0 {
        eprintln!(
            "usage: cell_collection_census LABEL DEFINITION.kore MAIN-MODULE [LABEL DEFINITION.kore MAIN-MODULE ...]"
        );
        return ExitCode::from(2);
    }
    let mut failed = false;
    for triple in arguments.chunks(3) {
        match census(&triple[0], &triple[1], &triple[2]) {
            Ok(line) => println!("{line}"),
            Err(error) => {
                failed = true;
                println!("{}\terror\t{error}", triple[0]);
            }
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
