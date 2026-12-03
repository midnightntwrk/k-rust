//! What kompile writes beside a definition's declarations, for the lib tests' hand-written
//! fixtures that stand for kompiled texts.

use k_rust_kore::kore::ast::{
    Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use k_rust_kore::kore::query::attribute;

/// `definition` with, in each module, the sentences kompile writes for the free constructors the
/// module declares (`constructor{}()`, no sort parameters, not hooked; `kseq` and `dotk`
/// excepted, for which kompile writes none), each tagged `constructor{}()`: form F2,
/// `\not(\and(c(X̄), d(Ȳ)))`, for every two constructors of one sort, and form F3,
/// `\implies(\and(c(X̄), c(Ȳ)), c(\and(X1, Y1), ..))`, for every constructor that takes an
/// argument.
///
/// A fixture whose subject is not kk:t396-ctor-attribute-alone states with them what a kompiled
/// text states, so its constructors are apart and injective by written sentences and no reading
/// of kk:t396 is taken. A fixture written to test bare KORE keeps its text instead.
pub(crate) fn with_constructor_axioms(mut definition: Definition) -> Definition {
    let variable = |prefix: &str, index: usize, sort: &Sort| {
        Pattern::Variable(Variable {
            kind: VariableKind::Element,
            name: format!("{prefix}{index}"),
            sort: sort.clone(),
        })
    };
    let symbol = |name: &str| Symbol {
        name: name.to_owned(),
        sort_parameters: Vec::new(),
    };
    let application = |name: &str, sorts: &[Sort], prefix: &str| Pattern::Application {
        symbol: symbol(name),
        arguments: sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| variable(prefix, index, sort))
            .collect(),
    };
    let axiom = |pattern: Pattern| Sentence::Axiom {
        parameters: Vec::new(),
        pattern: Box::new(pattern),
        attributes: Attributes(vec![Pattern::Application {
            symbol: symbol("constructor"),
            arguments: Vec::new(),
        }]),
    };
    for module in &mut definition.modules {
        let constructors: Vec<(String, Vec<Sort>, Sort)> = module
            .sentences
            .iter()
            .filter_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    hooked: false,
                    symbol,
                    argument_sorts,
                    result_sort,
                    attributes,
                } if symbol.sort_parameters.is_empty()
                    && attribute(attributes, "constructor").is_some()
                    && !matches!(symbol.name.as_str(), "kseq" | "dotk") =>
                {
                    Some((
                        symbol.name.clone(),
                        argument_sorts.clone(),
                        result_sort.clone(),
                    ))
                }
                _ => None,
            })
            .collect();
        let mut sentences = Vec::new();
        for (index, (name, arguments, sort)) in constructors.iter().enumerate() {
            for (other, other_arguments, other_sort) in &constructors[index + 1..] {
                if other_sort == sort {
                    sentences.push(axiom(Pattern::Not {
                        sort: sort.clone(),
                        argument: Box::new(Pattern::And {
                            sort: sort.clone(),
                            arguments: vec![
                                application(name, arguments, "X"),
                                application(other, other_arguments, "Y"),
                            ],
                        }),
                    }));
                }
            }
            if !arguments.is_empty() {
                sentences.push(axiom(Pattern::Implies {
                    sort: sort.clone(),
                    left: Box::new(Pattern::And {
                        sort: sort.clone(),
                        arguments: vec![
                            application(name, arguments, "X"),
                            application(name, arguments, "Y"),
                        ],
                    }),
                    right: Box::new(Pattern::Application {
                        symbol: symbol(name),
                        arguments: arguments
                            .iter()
                            .enumerate()
                            .map(|(index, argument)| Pattern::And {
                                sort: argument.clone(),
                                arguments: vec![
                                    variable("X", index, argument),
                                    variable("Y", index, argument),
                                ],
                            })
                            .collect(),
                    }),
                }));
            }
        }
        module.sentences.extend(sentences);
    }
    definition
}
