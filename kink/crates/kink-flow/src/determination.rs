//! One determination for every check kink-flow's documents answer: the table
//! `reference/checks.toml`, which names each check's proposition, oracle and member, the
//! determination each of its words carries, the status of a word that says the check did not
//! run, and the check's stake in each command that answers it. A command's exit status joins its
//! checks' statuses ([`status`]), and those statuses come from the table, so a word, its meaning
//! and its exit status are stated once.
//!
//! The rule ([`exit_status`]) is the table's header:
//! - an asserted check exits [`EXIT_NO`] where it does not hold and [`EXIT_UNANSWERED`] where it
//!   is inconclusive;
//! - an asked check, whose answer the command is run to give, exits [`EXIT_UNANSWERED`] where it
//!   is inconclusive;
//! - a measured check, which the command only reports, moves nothing.
//!
//! A check that holds, or does not hold under a waiver the author wrote, moves nothing. A check
//! that did not run gives the table's status for its word under every stake: [`EXIT_UNASKED`]
//! for the author's error, [`EXIT_YES`] where nothing was asked.

use std::{collections::BTreeMap, sync::OnceLock};

use crate::cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_YES};

/// The table: kink-flow's `reference/checks.toml`.
pub const REFERENCE: &str = include_str!("../reference/checks.toml");

/// What a check's word says of its proposition (kink/terminology.toml, "determination").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Determination {
    Holds,
    DoesNotHold,
    Inconclusive,
    /// It does not hold, and a waiver the author wrote covers it (`[[waiver]]`: of an
    /// expectation, an obligation, a view or a mutation, or of a `[[check]]` of the flow).
    Waived,
}

impl Determination {
    /// The determination's name in documents.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Holds => "holds",
            Self::DoesNotHold => "does-not-hold",
            Self::Inconclusive => "inconclusive",
            Self::Waived => "waived",
        }
    }
}

/// A check's stake in a command ([`exit_status`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stake {
    Asserted,
    Asked,
    Measured,
}

/// One check's row of the table.
#[derive(Debug)]
pub struct Check {
    pub words: BTreeMap<String, Determination>,
    pub not_run: BTreeMap<String, u8>,
    pub stakes: BTreeMap<String, Stake>,
}

/// The status a determination gives under a stake.
#[must_use]
pub const fn exit_status(stake: Stake, determination: Determination) -> u8 {
    match (stake, determination) {
        (Stake::Asserted, Determination::DoesNotHold) => EXIT_NO,
        (Stake::Asserted | Stake::Asked, Determination::Inconclusive) => EXIT_UNANSWERED,
        _ => EXIT_YES,
    }
}

/// The table's checks by name.
///
/// # Panics
///
/// When the table does not decode as the header describes it, which tests/all/reference.rs rules
/// out.
pub fn checks() -> &'static BTreeMap<String, Check> {
    static CHECKS: OnceLock<BTreeMap<String, Check>> = OnceLock::new();
    CHECKS.get_or_init(|| decode(REFERENCE).unwrap_or_else(|error| panic!("{error}")))
}

/// The checks of a table, or why it is not one.
///
/// # Errors
///
/// A check with no name, a word whose determination or not-run status is not one the header
/// names, a stake that is not one, or a check named twice.
pub fn decode(text: &str) -> Result<BTreeMap<String, Check>, String> {
    let table: toml::Table = toml::from_str(text).map_err(|error| error.to_string())?;
    let mut checks = BTreeMap::new();
    for check in table
        .get("check")
        .and_then(toml::Value::as_array)
        .ok_or("the table has no [[check]]")?
    {
        let name = check
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or("a check has no name")?;
        let entries = |key: &str| {
            check
                .get(key)
                .and_then(toml::Value::as_table)
                .into_iter()
                .flatten()
        };
        let words = entries("words")
            .map(|(word, value)| {
                let determination = match value.as_str() {
                    Some("holds") => Determination::Holds,
                    Some("does-not-hold") => Determination::DoesNotHold,
                    Some("inconclusive") => Determination::Inconclusive,
                    Some("waived") => Determination::Waived,
                    _ => return Err(format!("check {name}: word {word} has no determination")),
                };
                Ok((word.clone(), determination))
            })
            .collect::<Result<_, String>>()?;
        let not_run = entries("not_run")
            .map(|(word, value)| {
                value
                    .as_integer()
                    .and_then(|status| u8::try_from(status).ok())
                    .filter(|status| *status <= EXIT_UNANSWERED)
                    .map(|status| (word.clone(), status))
                    .ok_or_else(|| format!("check {name}: not-run word {word} has no status"))
            })
            .collect::<Result<_, String>>()?;
        let stakes = entries("stake")
            .map(|(command, value)| {
                let stake = match value.as_str() {
                    Some("asserted") => Stake::Asserted,
                    Some("asked") => Stake::Asked,
                    Some("measured") => Stake::Measured,
                    _ => return Err(format!("check {name}: command {command} has no stake")),
                };
                Ok((command.clone(), stake))
            })
            .collect::<Result<_, String>>()?;
        let check = Check {
            words,
            not_run,
            stakes,
        };
        if checks.insert(name.to_owned(), check).is_some() {
            return Err(format!("check {name} is named twice"));
        }
    }
    Ok(checks)
}

/// The status `word`, an answer of the check `check`, gives in `command`: its determination's
/// under the check's stake there, or its not-run status. `None` for a word the table does not
/// list for the check, or a command that does not answer it.
#[must_use]
pub fn status(check: &str, command: &str, word: &str) -> Option<u8> {
    let check = checks().get(check)?;
    if let Some(status) = check.not_run.get(word) {
        return Some(*status);
    }
    Some(exit_status(
        *check.stakes.get(command)?,
        *check.words.get(word)?,
    ))
}

/// The determination the word at `key` of `object` carries as an answer of `check`, written
/// beside it as `determination`. A not-run word, or one the table does not list, carries none.
fn array(value: Option<&mut serde_json::Value>) -> impl Iterator<Item = &mut serde_json::Value> {
    value
        .and_then(serde_json::Value::as_array_mut)
        .into_iter()
        .flatten()
}

fn mark(object: &mut serde_json::Value, check: &str, key: &str) {
    let determination = object
        .get(key)
        .and_then(serde_json::Value::as_str)
        .and_then(|word| checks().get(check)?.words.get(word).copied());
    if let (Some(determination), Some(object)) = (determination, object.as_object_mut()) {
        object.insert("determination".to_owned(), determination.as_str().into());
    }
}

/// `document` with `determination` beside each word of a check whose words carry more than a
/// determination (`rename = false` in the table), in the object that holds the word:
/// - `programs[]`, beside `class` (the baseline check), and `programs[].declared_end`;
/// - `mutations[]`, beside `status` (the kill check);
/// - `families.<family>.items[]`, beside `status`: the flip check in `flips`, the obligation
///   check elsewhere;
/// - `rows[]`, beside a pattern's `answer`, and `rows[].views[]`, beside `verdict`;
/// - `lock`, beside `status`.
///
/// A view's `agree-up-to` holds where its status is [`EXIT_YES`] (the definition limits every
/// horizon) and is inconclusive where the implementation limits one; a `different` a view
/// waiver covers (`waiver.outcome = "waived"`) is waived. The lock records the words, which the table maps, and no
/// determination.
#[must_use]
pub fn annotated(document: &serde_json::Value) -> serde_json::Value {
    let mut document = document.clone();
    annotate(&mut document);
    document
}

/// Annotate `document` in place with `determination` beside each richer word ([`annotated`]).
pub fn annotate(document: &mut serde_json::Value) {
    for program in array(document.get_mut("programs")) {
        mark(program, "baseline", "class");
        if let Some(end) = program
            .get_mut("declared_end")
            .filter(|end| end.is_object())
        {
            mark(end, "declared-end", "finding");
        }
    }
    for mutation in array(document.get_mut("mutations")) {
        mark(mutation, "kill", "status");
    }
    if let Some(families) = document
        .get_mut("families")
        .and_then(serde_json::Value::as_object_mut)
    {
        for (name, family) in families {
            let check = if name == "flips" {
                "flip"
            } else {
                "obligation"
            };
            for item in array(family.get_mut("items")) {
                mark(item, check, "status");
            }
        }
    }
    for row in array(document.get_mut("rows")) {
        if row.get("answer").is_some() {
            mark(row, "pattern", "answer");
        }
        for view in array(row.get_mut("views")) {
            mark(view, "view", "verdict");
            let determination = match view["verdict"].as_str() {
                Some("agree-up-to") => Some(if view["status"] == EXIT_YES {
                    Determination::Holds
                } else {
                    Determination::Inconclusive
                }),
                Some("different")
                    if view["waiver"]["outcome"]
                        == crate::manifest::WaiverOutcome::Waived.as_str() =>
                {
                    Some(Determination::Waived)
                }
                _ => None,
            };
            if let (Some(determination), Some(view)) = (determination, view.as_object_mut()) {
                view.insert("determination".to_owned(), determination.as_str().into());
            }
        }
    }
    if let Some(lock) = document.get_mut("lock").filter(|lock| lock.is_object()) {
        mark(lock, "lock", "status");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::EXIT_UNASKED;

    #[test]
    fn a_determination_sits_beside_each_richer_word_and_nowhere_else() {
        use serde_json::json;
        let document = json!({
            "programs": [{"class": "timeout", "declared_end": {"finding": "undeclared-end"}},
                         {"class": "rejected", "declared_end": null}],
            "mutations": [{"status": "killed"}, {"status": "invalid-mutation"}],
            "families": {"rules": {"items": [{"status": "waived"}]},
                         "flips": {"items": [{"status": "distinguished"}]},
                         "windows": null},
            "rows": [{"answer": "no", "views": [
                {"verdict": "agree-up-to", "status": EXIT_YES},
                {"verdict": "agree-up-to", "status": EXIT_UNANSWERED},
                {"verdict": "different", "waiver": {"outcome": "waived"}},
                {"verdict": "not-compared", "status": EXIT_UNASKED}]}],
            "lock": {"status": "stale"},
        });
        let marked = annotated(&document);
        let at = |pointer: &str| marked.pointer(pointer).cloned();
        assert_eq!(at("/programs/0/determination"), Some(json!("inconclusive")));
        assert_eq!(
            at("/programs/0/declared_end/determination"),
            Some(json!("does-not-hold"))
        );
        assert_eq!(at("/programs/1/determination"), None, "a not-run word");
        assert_eq!(at("/programs/1/declared_end"), Some(json!(null)));
        assert_eq!(
            at("/mutations/0/determination"),
            Some(json!("does-not-hold"))
        );
        assert_eq!(at("/mutations/1/determination"), None);
        assert_eq!(
            at("/families/rules/items/0/determination"),
            Some(json!("waived"))
        );
        assert_eq!(
            at("/families/flips/items/0/determination"),
            Some(json!("does-not-hold"))
        );
        assert_eq!(at("/families/windows"), Some(json!(null)));
        assert_eq!(at("/rows/0/determination"), Some(json!("does-not-hold")));
        let views = ["holds", "inconclusive", "waived"].map(|word| Some(json!(word)));
        for (index, view) in views.into_iter().enumerate() {
            assert_eq!(at(&format!("/rows/0/views/{index}/determination")), view);
        }
        assert_eq!(at("/rows/0/views/3/determination"), None);
        assert_eq!(at("/lock/determination"), Some(json!("does-not-hold")));
        let bare = json!({"schema": "x"});
        assert_eq!(
            annotated(&bare),
            bare,
            "no member is added where the document has none"
        );
    }

    #[test]
    fn the_rule_is_the_tables_header() {
        use Determination as D;
        use Stake as S;
        for (stake, determination, status) in [
            (S::Asserted, D::Holds, EXIT_YES),
            (S::Asserted, D::DoesNotHold, EXIT_NO),
            (S::Asserted, D::Inconclusive, EXIT_UNANSWERED),
            (S::Asserted, D::Waived, EXIT_YES),
            (S::Asked, D::Holds, EXIT_YES),
            (S::Asked, D::DoesNotHold, EXIT_YES),
            (S::Asked, D::Inconclusive, EXIT_UNANSWERED),
            (S::Asked, D::Waived, EXIT_YES),
            (S::Measured, D::Holds, EXIT_YES),
            (S::Measured, D::DoesNotHold, EXIT_YES),
            (S::Measured, D::Inconclusive, EXIT_YES),
            (S::Measured, D::Waived, EXIT_YES),
        ] {
            assert_eq!(
                exit_status(stake, determination),
                status,
                "{stake:?} {determination:?}"
            );
        }
    }

    #[test]
    fn the_table_decodes_and_a_not_run_word_has_its_status_under_every_stake() {
        assert!(checks().len() >= 15);
        assert_eq!(
            status("baseline", "coverage", "refused"),
            Some(EXIT_UNASKED)
        );
        assert_eq!(status("baseline", "run", "refused"), Some(EXIT_UNASKED));
        assert_eq!(status("baseline", "run", "unknown"), Some(EXIT_YES));
        assert_eq!(
            status("baseline", "coverage", "unknown"),
            Some(EXIT_UNANSWERED)
        );
        assert_eq!(status("kill", "run", "killed"), Some(EXIT_YES));
        assert_eq!(status("kill", "run", "unknown"), Some(EXIT_UNANSWERED));
        assert_eq!(status("flip", "coverage", "unknown"), Some(EXIT_YES));
        assert_eq!(status("kill", "coverage", "killed"), None);
        assert_eq!(status("kill", "run", "no-such-word"), None);
    }

    #[test]
    fn a_malformed_table_is_refused_naming_what() {
        for (text, error) in [
            ("", "no [[check]]"),
            ("[[check]]\nwords = {}\n", "no name"),
            (
                "[[check]]\nname = \"c\"\nwords = { w = \"maybe\" }\n",
                "word w",
            ),
            (
                "[[check]]\nname = \"c\"\nnot_run = { w = 7 }\n",
                "not-run word w",
            ),
            (
                "[[check]]\nname = \"c\"\nstake = { run = \"loud\" }\n",
                "command run",
            ),
            (
                "[[check]]\nname = \"c\"\n[[check]]\nname = \"c\"\n",
                "named twice",
            ),
        ] {
            let refusal = decode(text).unwrap_err();
            assert!(refusal.contains(error), "{text:?}: {refusal}");
        }
    }
}
