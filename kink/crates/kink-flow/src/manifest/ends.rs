//! `[[end]]`: the ends a K flow's definition declares, each by a K function the definition
//! defines (README, "Declared ends of a K flow").
//!
//! Decoding checks the declaration's shape only: each entry is `{class, function, reason}`,
//! `class` `finished` or `refused`, `function` the K label of the end's `Bool` function of the
//! configuration, `reason` (a `refused` end only) the K label of its reason function, and no
//! function is the end function of two entries. Whether the labels name functions of the
//! definition, with the configuration as their one parameter, is admission's
//! (`crate::admit`, stage `ends`), which needs the compiled definition.

use super::{ManifestError, join, known_keys, optional_string, required_string, table};
use k_rust::kast::Label;
use k_rust::kompile::encode_kore_label;
use std::collections::BTreeSet;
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
        known_keys(entry, &prefix, &["class", "function", "reason"])?;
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
        });
    }
    Ok(declared)
}

/// The KORE symbols of every function `ends` names, each end's function and its reason's.
pub(super) fn functions(ends: &[EndDeclaration]) -> BTreeSet<String> {
    ends.iter()
        .flat_map(|end| std::iter::once(&end.function).chain(&end.reason))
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
                 [[end]]\nclass = \"refused\"\nfunction = \"isOut\"\n"
            ),
            Ok(vec![
                EndDeclaration {
                    class: EndClass::Finished,
                    function: "isDone".into(),
                    reason: None,
                },
                EndDeclaration {
                    class: EndClass::Refused,
                    function: "isStuck".into(),
                    reason: Some("why".into()),
                },
                EndDeclaration {
                    class: EndClass::Refused,
                    function: "isOut".into(),
                    reason: None,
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
        refused("end = 1\n", "end");
    }
}
