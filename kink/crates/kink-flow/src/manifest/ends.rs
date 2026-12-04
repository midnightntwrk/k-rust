//! `[[end]]`: the ends a K flow's definition declares, each by a K function the definition
//! defines (README, "Declared ends of a K flow").
//!
//! Decoding checks the declaration's shape only: each entry is `{class, function, reason,
//! incomplete}`, `class` `finished` or `refused`, `function` the K label of the end's `Bool`
//! function of the configuration, `reason` (a `refused` end only) the K label of its reason
//! function, `incomplete` (a `refused` end only, with a `reason`, which gives the end's ticket)
//! whether a run that ends there states that the definition gives the program no value yet, and
//! no function is the end function of two entries. `facts` (either class) names further
//! functions of the configuration by free names (`[a-z_][a-z0-9_]*`), each evaluated where the
//! end holds and reported beside the class, as a reason is; no verdict reads them.
//!
//! `incomplete` is a fact about the end, stated once on it, so every reader reads it alike: a
//! subject that ends there gives no value of a projection, so it splits no `[[check]]`
//! (`crate::compare::claims`) and differs under no view (`crate::compare::silence`), and a
//! program whose run ends there covers no obligation of `coverage` (`crate::results::covers`).
//! It changes no run, so it is in no digest or key. Whether the labels name functions of the
//! definition, with the configuration as their one parameter, is admission's
//! (`crate::admit`, stage `ends`), which needs the compiled definition.

use super::{ManifestError, join, known_keys, optional_string, required_string, table};
use k_rust::kast::Label;
use k_rust::kompile::encode_kore_label;
use std::collections::{BTreeMap, BTreeSet};
use toml::Value;

/// The class of a declared end ([`EndDeclaration::class`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndClass {
    /// The computation completed.
    Finished,
    /// The definition refuses to continue, for a reason its reason function may give.
    Refused,
}

impl EndClass {
    /// The word `class` writes.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Finished => "finished",
            Self::Refused => "refused",
        }
    }
}

/// One `[[end]]` entry, as written: a declared end of a K flow's definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndDeclaration {
    /// `class`.
    pub class: EndClass,
    /// `function`: the K label of the end's `Bool` function of the configuration, true exactly
    /// on the end. It names the end wherever a summary does (`declared_by`).
    pub function: String,
    /// `reason`: the K label of a `refused` end's reason function of the configuration; `None`
    /// for an end without one, and for every `finished` end.
    pub reason: Option<String>,
    /// `incomplete`: a `refused` end at which the definition gives the program no value yet
    /// (`unsupported`), its reason the ticket of the work that would; false by default, and for
    /// every `finished` end. Read by the checks between subjects, the views and `coverage`, never
    /// by a run.
    pub incomplete: bool,
    /// `facts`: further functions of the configuration, each by a free name of the flow's
    /// (`[a-z_][a-z0-9_]*`) and its K label, evaluated where the end holds and reported beside the
    /// class (`facts` of an end summary), as a reason is; empty by default. A fact is reported,
    /// never compared: no verdict, lock or digest reads it.
    pub facts: BTreeMap<String, String>,
}

/// `[[end]]`, in the order written.
pub(super) fn ends(value: &Value) -> Result<Vec<EndDeclaration>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new("end", "expected [[end]] tables"));
    };
    let mut declared: Vec<EndDeclaration> = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("end[{index}]");
        let entry = table(entry, &prefix)?;
        known_keys(
            entry,
            &prefix,
            &["class", "function", "reason", "incomplete", "facts"],
        )?;
        let class = match required_string(entry, &prefix, "class")?.as_str() {
            "finished" => EndClass::Finished,
            "refused" => EndClass::Refused,
            other => {
                return Err(ManifestError::new(
                    join(&prefix, "class"),
                    format!("`{other}` is no class of an end: `finished` or `refused`"),
                ));
            }
        };
        let function = required_string(entry, &prefix, "function")?;
        let reason = optional_string(entry, &prefix, "reason")?;
        if class == EndClass::Finished && reason.is_some() {
            return Err(ManifestError::new(
                join(&prefix, "reason"),
                "a `finished` end has no reason: only a `refused` end states why it refuses",
            ));
        }
        let incomplete = match entry.get("incomplete") {
            None => false,
            Some(Value::Boolean(incomplete)) => *incomplete,
            Some(_) => {
                return Err(ManifestError::new(
                    join(&prefix, "incomplete"),
                    "expected a boolean",
                ));
            }
        };
        if class == EndClass::Finished && incomplete {
            return Err(ManifestError::new(
                join(&prefix, "incomplete"),
                "a `finished` end is no incomplete one: `incomplete` marks a refusal that says the \
                 definition gives the program no value yet",
            ));
        }
        // A run that ends at an incomplete end names the work that would give the program a
        // value (its ticket), and only the end's reason function can state it: without one,
        // every such run would be silent with no ticket, which nothing could ever close.
        if incomplete && reason.is_none() {
            return Err(ManifestError::new(
                join(&prefix, "reason"),
                "an incomplete end names its ticket: `reason` must name the function that gives \
                 it, since a run that ends there states that the definition gives the program no \
                 value yet, and says which work would",
            ));
        }
        let facts = match entry.get("facts") {
            None => BTreeMap::new(),
            Some(value) => facts(value, &prefix)?,
        };
        if let Some(first) = declared.iter().position(|end| end.function == function) {
            return Err(ManifestError::new(
                join(&prefix, "function"),
                format!(
                    "`{function}` is the function of end[{first}] already: an end is the set of \
                     states its function holds at, so two entries of one function are one end"
                ),
            ));
        }
        declared.push(EndDeclaration {
            class,
            function,
            reason,
            incomplete,
            facts,
        });
    }
    Ok(declared)
}

/// `end[..].facts`: a table of free names, each the K label of a function (a non-empty string).
/// A name is the member of the summary's `facts` that reports the function's value, so it is a
/// word a reader can write unquoted: a lower-case letter or `_`, then lower-case letters, digits
/// and `_`.
fn facts(value: &Value, prefix: &str) -> Result<BTreeMap<String, String>, ManifestError> {
    let at = join(prefix, "facts");
    let Value::Table(entries) = value else {
        return Err(ManifestError::new(
            at,
            "expected a table of names, each the K label of a function of the configuration",
        ));
    };
    let mut facts = BTreeMap::new();
    for (name, label) in entries {
        let named = join(&at, name);
        let mut characters = name.chars();
        let free = characters
            .next()
            .is_some_and(|first| first.is_ascii_lowercase() || first == '_')
            && characters.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
        if !free {
            return Err(ManifestError::new(
                named,
                "a fact's name is a lower-case letter or `_`, then lower-case letters, digits and \
                 `_`",
            ));
        }
        match label {
            Value::String(label) if !label.is_empty() => {
                facts.insert(name.clone(), label.clone());
            }
            _ => {
                return Err(ManifestError::new(
                    named,
                    "expected the K label of a function of the configuration, a non-empty string",
                ));
            }
        }
    }
    Ok(facts)
}

/// The KORE symbols of every function `ends` names, each end's function, its reason's and its
/// facts'.
pub(super) fn functions(ends: &[EndDeclaration]) -> BTreeSet<String> {
    ends.iter()
        .flat_map(|end| {
            std::iter::once(&end.function)
                .chain(&end.reason)
                .chain(end.facts.values())
        })
        .map(|label| symbol(label))
        .collect()
}

/// The KORE symbol of the K label `label`.
#[must_use]
pub fn symbol(label: &str) -> String {
    encode_kore_label(&Label::new(label)).name
}

#[cfg(test)]
mod tests {
    use super::{EndClass, EndDeclaration, ends};
    use std::collections::BTreeMap;

    fn decoded(text: &str) -> Result<Vec<EndDeclaration>, String> {
        let top: toml::Table = toml::from_str(text).unwrap();
        ends(&top["end"]).map_err(|error| error.to_string())
    }

    /// Each entry is a class, a function and, for a refused end, an optional reason, in the
    /// order written; every other shape is refused at its key.
    #[test]
    fn an_end_is_a_class_a_function_and_a_refused_end_s_reason() {
        assert_eq!(
            decoded(
                "[[end]]\nclass = \"finished\"\nfunction = \"isDone\"\n\
                 [[end]]\nclass = \"refused\"\nfunction = \"isStuck\"\nreason = \"why\"\n\
                 [[end]]\nclass = \"refused\"\nfunction = \"isOut\"\nreason = \"ticket\"\n\
                 incomplete = true\n"
            ),
            Ok(vec![
                EndDeclaration {
                    class: EndClass::Finished,
                    function: "isDone".into(),
                    reason: None,
                    incomplete: false,
                    facts: BTreeMap::new(),
                },
                EndDeclaration {
                    class: EndClass::Refused,
                    function: "isStuck".into(),
                    reason: Some("why".into()),
                    incomplete: false,
                    facts: BTreeMap::new(),
                },
                EndDeclaration {
                    class: EndClass::Refused,
                    function: "isOut".into(),
                    reason: Some("ticket".into()),
                    incomplete: true,
                    facts: BTreeMap::new(),
                },
            ])
        );
        let refused = |text: &str, key: &str| {
            let error = decoded(text).unwrap_err();
            assert!(error.starts_with(key), "{error}");
        };
        refused(
            "[[end]]\nclass = \"done\"\nfunction = \"f\"\n",
            "end[0].class",
        );
        refused("[[end]]\nclass = \"finished\"\n", "end[0].function");
        refused(
            "[[end]]\nclass = \"finished\"\nfunction = \"f\"\nreason = \"r\"\n",
            "end[0].reason",
        );
        refused(
            "[[end]]\nclass = \"finished\"\nfunction = \"f\"\nwhen = \"r\"\n",
            "end[0].when",
        );
        refused(
            "[[end]]\nclass = \"finished\"\nfunction = \"f\"\n\
             [[end]]\nclass = \"refused\"\nfunction = \"f\"\n",
            "end[1].function",
        );
        refused(
            "[[end]]\nclass = \"finished\"\nfunction = \"f\"\nincomplete = true\n",
            "end[0].incomplete",
        );
        refused(
            "[[end]]\nclass = \"refused\"\nfunction = \"f\"\nincomplete = \"yes\"\n",
            "end[0].incomplete",
        );
        refused(
            "[[end]]\nclass = \"refused\"\nfunction = \"f\"\nincomplete = true\n",
            "end[0].reason",
        );
        refused("end = 1\n", "end");
    }

    /// `facts`, on an end of either class, names functions by free names; a name that is no
    /// such word, a label that is no non-empty string, and a `facts` that is no table are
    /// refused at their key.
    #[test]
    fn facts_name_functions_by_free_names() {
        let written = decoded(
            "[[end]]\nclass = \"finished\"\nfunction = \"isDone\"\n\
             facts = { kind = \"answerKind\", final_count2 = \"answerCount\" }\n",
        )
        .unwrap();
        assert_eq!(
            written[0].facts,
            BTreeMap::from([
                ("final_count2".to_owned(), "answerCount".to_owned()),
                ("kind".to_owned(), "answerKind".to_owned()),
            ])
        );
        let refused = |facts: &str, key: &str| {
            let error = decoded(&format!(
                "[[end]]\nclass = \"refused\"\nfunction = \"f\"\nfacts = {facts}\n"
            ))
            .unwrap_err();
            assert!(error.starts_with(key), "{error}");
        };
        refused("{ Kind = \"k\" }", "end[0].facts.Kind");
        refused("{ 2kind = \"k\" }", "end[0].facts.2kind");
        refused("{ kind = \"\" }", "end[0].facts.kind");
        refused("{ kind = 1 }", "end[0].facts.kind");
        refused("\"kind\"", "end[0].facts");
    }
}
