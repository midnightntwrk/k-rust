//! KORE syntax, parsing, printing, and serialization.

pub mod alias_expansion;
pub mod associate;
pub mod ast;
pub mod binary;
pub mod boundary;
pub mod canonical;
pub mod codec;
pub mod definition_json;
pub mod end_form;
pub mod errata;
pub mod form_rewrites;
pub mod json;
pub mod lexer;
pub mod lexical;
pub mod no_base;
pub mod node;
pub mod normalize;
pub mod parser;
pub mod printer;
pub mod query;
pub mod search_result;
pub mod silence;
pub mod splice;
pub mod stated_facts;
pub mod string;
pub mod unit_law;
pub mod validity;
pub mod walk;

#[cfg(test)]
mod deep;
