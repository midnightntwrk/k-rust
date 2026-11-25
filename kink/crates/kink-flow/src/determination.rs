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
    /// It does not hold, and a waiver the author wrote covers it (`[[spec.gap]]`, an argued
    /// item, an expected difference).
    Waived,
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
/// When the table does not decode as the header describes it, which tests/reference.rs rules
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::EXIT_UNASKED;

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
