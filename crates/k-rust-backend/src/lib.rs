//! In-process concrete and symbolic execution for KORE definitions.

mod alias;
mod collection_role;
mod default_hooks;
mod instance_normal;
mod ite;
pub mod nesting;
mod observation;
mod owise_premise;
mod priority_conjunct;
mod verify;

pub mod allowance;
pub mod builtin;
pub mod choice_sampling;
pub mod claim;
pub mod condition;
pub mod confluence;
pub mod coverage;
pub mod data_term;
pub mod deferred;
pub mod definedness;
pub mod definition;
pub mod describe;
pub mod diagnostic;
pub mod end_writer;
pub mod evaluation;
pub mod externalize;
pub mod fresh;
pub mod hook_laws;
pub mod hook_table;
pub(crate) mod hookless;
pub mod ill_formed;
pub mod implication;
pub mod literal;
pub mod matching;
pub mod model;
pub mod open_point;
pub mod path_facts;
pub mod proof;
pub mod provided_hooks;
pub mod registry_rows;
pub mod rewrite;
pub mod rule;
pub(crate) mod rule_order;
pub mod search;
pub mod session;
pub mod short_circuit;
pub mod simplify;
pub mod smt;
pub mod stop;
pub mod substitution;
pub mod term;
pub mod timeout;
pub mod transition;
pub mod unification;

#[cfg(test)]
mod counted;
#[cfg(test)]
mod peak_memory;
#[cfg(test)]
mod tests;
