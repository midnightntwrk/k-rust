//! Explicit semantic normalization for consumers such as KORE-to-KAST conversion.

use super::ast::{Associativity, Pattern};

/// Converts syntax-preserving KORE into the shape expected at the KAST boundary.
///
/// An empty conjunction becomes its unit `\top` and an empty disjunction its
/// unit `\bottom`; a unary one becomes its argument, which it denotes. Associative
/// wrappers become binary application trees, nested to the left or to the right
/// as the wrapper says, and keep the symbol's sort parameters. A wrapper with no
/// operand stands for no pattern (kk:t691-assoc-chain (1)(f)) and is left as
/// written, for the consumer to refuse.
pub fn for_kast(pattern: &Pattern) -> Pattern {
    use Pattern::*;
    super::walk::rebuild(pattern, |pattern, arguments| match pattern {
        And { sort, .. } => match arguments.len() {
            0 => Top { sort: sort.clone() },
            1 => arguments
                .into_iter()
                .next()
                .expect("one normalized conjunction argument is present"),
            _ => And {
                sort: sort.clone(),
                arguments,
            },
        },
        Or { sort, .. } => match arguments.len() {
            0 => Bottom { sort: sort.clone() },
            1 => arguments
                .into_iter()
                .next()
                .expect("one normalized disjunction argument is present"),
            _ => Or {
                sort: sort.clone(),
                arguments,
            },
        },
        AssociativeApplication { .. } if arguments.is_empty() => {
            super::walk::clone_node(pattern, arguments)
        }
        AssociativeApplication {
            associativity,
            symbol,
            ..
        } => match associativity {
            Associativity::Left => {
                let mut arguments = arguments.into_iter();
                let first = arguments
                    .next()
                    .expect("associative patterns are non-empty");
                arguments.fold(first, |left, right| Application {
                    symbol: symbol.clone(),
                    arguments: vec![left, right],
                })
            }
            Associativity::Right => {
                let mut arguments = arguments.into_iter().rev();
                let last = arguments
                    .next()
                    .expect("associative patterns are non-empty");
                arguments.fold(last, |right, left| Application {
                    symbol: symbol.clone(),
                    arguments: vec![left, right],
                })
            }
        },
        _ => super::walk::clone_node(pattern, arguments),
    })
}

#[cfg(test)]
mod tests {
    use crate::kore::parser::parse_pattern;

    use super::for_kast;

    #[test]
    fn collapses_connectives_only_when_requested() {
        let nullary = parse_pattern(r"\and{S}()").unwrap();
        let unary = parse_pattern(r"\or{S}(a{}())").unwrap();
        assert_eq!(for_kast(&nullary).to_string(), r"\top{S}()");
        assert_eq!(for_kast(&unary).to_string(), "a{}()");
    }

    #[test]
    fn expands_associative_nodes_and_preserves_sorts() {
        let left = parse_pattern(r"\left-assoc{}(f{S}(a{}(), b{}(), c{}()))").unwrap();
        let right = parse_pattern(r"\right-assoc{}(f{S}(a{}(), b{}(), c{}()))").unwrap();
        assert_eq!(
            for_kast(&left).to_string(),
            "f{S}(f{S}(a{}(), b{}()), c{}())"
        );
        assert_eq!(
            for_kast(&right).to_string(),
            "f{S}(a{}(), f{S}(b{}(), c{}()))"
        );
    }

    #[test]
    fn normalization_is_recursive_and_idempotent() {
        let pattern = parse_pattern(r"g{}(\and{S}(), \right-assoc{}(f{}(a{}(), b{}())))").unwrap();
        let normalized = for_kast(&pattern);
        assert_eq!(for_kast(&normalized), normalized);
    }
}
