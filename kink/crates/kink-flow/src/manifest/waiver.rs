//! `[[waiver]]`: a recorded, reasoned acceptance of one determination that does not hold
//! (kink/terminology.toml, "waiver"), and `[citations]`, the form every waiver's `cites` takes.
//!
//! A waiver names the check whose determination it accepts (`check`) and that determination's
//! key:
//! - `expectation`: `program`, a program of the flow that states an expectation, and `reaches`,
//!   what the specification reaches today, written as an expectation is (`ends` on a K flow);
//! - `obligation`: `item`, a coverage obligation's id, and optionally `invariant`, the
//!   `[[coverage.invariant]]` its reason rests on;
//! - `view`: `implementation`, `program` and `view`, a view's verdict on one program;
//! - `mutation`: `mutation`, the row id `run` gives a mutation the corpus does not kill yet. The
//!   list is `run`'s, not the flow's, so `run` checks the id against it
//!   ([`crate::mutation::MutationList::check_waivers`]); and optionally `while_waived`, the
//!   programs whose waived expectations the survival rests on, which `run` reads against the
//!   flow's expectation waivers on every run ([`super::MutationWaiver::while_waived`]);
//! - the name of a `[[check]]` of the flow: `program`, a program of the flow, and `apart`, the
//!   check's implementation subjects that give one value there while its other subjects give
//!   another: one two-class partition, its one spelling the side without the specification, which
//!   `apart` never names, so that no waiver accepts the specification standing alone against
//!   every implementation (`specification-apart`).
//!
//! Every waiver states `cites`, what it rests on, and `reason`, why, both nonblank, and may name
//! `ticket`, the work that would make it lapse: one whole name, nonblank, which kink never parses
//! and never reads as a citation, only carries beside the waiver's reason. Under
//! `[citations] form = "kk"` an expectation, view or check waiver, which accepts a difference in
//! meaning, and a mutation waiver, which accepts a gap of the corpus the catalogue rules on, cites a
//! catalogue entry by its full id (`kk:t241-layout-kitem`), and an obligation waiver,
//! which argues from the specification's own structure, cites the coverage ids of the obligations
//! its argument rests on, a string or an array, never the item it waives (`coverage` checks that
//! each is an obligation of the definition). Without the form a citation is any nonblank string.
//! kink checks the shape only; whether a catalogue entry exists is the catalogue's to say.
//!
//! Decoding distributes the waivers to what each check reads: an expectation waiver to its
//! program ([`super::SpecGap`]), an obligation waiver to `coverage` ([`super::ArguedItem`]), a
//! view waiver to its implementation ([`super::DifferenceSection`]), a mutation waiver to the
//! manifest's own list ([`super::MutationWaiver`]), a check waiver to its check
//! ([`super::CheckWaiver`]).

use super::{
    ArguedItem, CheckSection, CheckWaiver, CoverageSection, DifferenceSection,
    ImplementationSection, ManifestError, MutationWaiver, Program, SPECIFICATION, SpecGap, join,
    known_keys, missing, table,
};
use toml::{Table, Value};

/// What became of a waiver against the determination it names, in the document beside the
/// check's word (`waiver.outcome`): one rule for every check, since a waiver that accepts nothing
/// is a finding whichever check it names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WaiverOutcome {
    /// `waived`: the check does not hold, as the waiver states. Status 0.
    Waived,
    /// `lapsed`: the waiver accepts nothing (the check holds, or the item is no obligation, or a
    /// mutation waiver's `while_waived` names a program whose expectation the flow no longer
    /// waives), so it should go. Status 1, whether or not the check is required.
    Lapsed,
    /// `not-waived`: the check does not hold otherwise than the waiver states, or is
    /// inconclusive. The check's own status.
    NotWaived,
}

impl WaiverOutcome {
    /// The outcome's word in documents.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Waived => "waived",
            Self::Lapsed => "lapsed",
            Self::NotWaived => "not-waived",
        }
    }
}

/// `[citations] form`: the shape every waiver's `cites` takes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CitationForm {
    /// No form: a citation is any nonblank string.
    #[default]
    Free,
    /// `"kk"`: an expectation or view waiver cites a catalogue entry by its full id, an
    /// obligation waiver the coverage ids its argument rests on.
    Kk,
}

/// `[citations]`: `{ form = "kk" }`, or absent.
pub(super) fn citation_form(value: Option<&Value>) -> Result<CitationForm, ManifestError> {
    let Some(value) = value else {
        return Ok(CitationForm::Free);
    };
    let section = table(value, "citations")?;
    known_keys(section, "citations", &["form"])?;
    match section.get("form") {
        None => Err(missing("citations.form")),
        Some(Value::String(form)) if form == "kk" => Ok(CitationForm::Kk),
        Some(_) => Err(ManifestError::new(
            "citations.form",
            "expected \"kk\", the catalogue's form",
        )),
    }
}

/// Whether `id` is a catalogue entry's full id: `kk:`, `c` or `t`, digits, then `-` and a name of
/// lowercase letters, digits and single hyphens (`kk:t241-layout-kitem`).
#[must_use]
pub fn is_catalogue_id(id: &str) -> bool {
    let Some(rest) = id.strip_prefix("kk:") else {
        return false;
    };
    let Some(rest) = rest.strip_prefix(['c', 't']) else {
        return false;
    };
    let digits = rest.chars().take_while(char::is_ascii_digit).count();
    let Some(name) = rest[digits..].strip_prefix('-') else {
        return false;
    };
    digits > 0
        && name.split('-').all(|part| {
            !part.is_empty()
                && part
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        })
}

/// The checks kink-flow answers itself that a waiver may name, each with its own keys.
const CHECKS: &[(&str, &[&str])] = &[
    ("expectation", &["program", "reaches"]),
    ("obligation", &["item", "invariant"]),
    ("view", &["implementation", "program", "view"]),
    ("mutation", &["mutation", "while_waived"]),
];

/// The keys of a waiver of a `[[check]]` of the flow.
const CHECK_KEYS: &[&str] = &["program", "apart"];

/// The names of the checks kink-flow answers itself that a waiver names by that word, which no
/// `[[check]]` of the flow may take.
pub(super) fn builtin_checks() -> Vec<&'static str> {
    CHECKS.iter().map(|(name, _)| *name).collect()
}

fn nonblank(entry: &Table, prefix: &str, key: &str, why: &str) -> Result<String, ManifestError> {
    let at = join(prefix, key);
    match entry.get(key) {
        None => Err(missing(&at)),
        Some(Value::String(text)) if text.trim().is_empty() => {
            Err(ManifestError::new(at, format!("is blank: {why}")))
        }
        Some(Value::String(text)) => Ok(text.clone()),
        Some(_) => Err(ManifestError::new(at, "expected a string")),
    }
}

/// `cites`: a nonblank string, or for an obligation waiver a nonempty array of nonblank strings
/// without repeats, each of the form's shape.
fn cites(
    entry: &Table,
    prefix: &str,
    check: &str,
    form: CitationForm,
) -> Result<Vec<String>, ManifestError> {
    let at = join(prefix, "cites");
    let cites = match entry.get("cites") {
        None => return Err(missing(&at)),
        Some(Value::String(one)) => vec![(at.clone(), one.clone())],
        Some(Value::Array(many)) if check == "obligation" && !many.is_empty() => many
            .iter()
            .enumerate()
            .map(|(index, cite)| {
                let key = format!("{at}[{index}]");
                cite.as_str()
                    .map(|cite| (key.clone(), cite.to_owned()))
                    .ok_or_else(|| ManifestError::new(key, "expected a string"))
            })
            .collect::<Result<_, _>>()?,
        Some(_) if check == "obligation" => {
            return Err(ManifestError::new(
                at,
                "expected a string, or a nonempty array of strings",
            ));
        }
        Some(_) => return Err(ManifestError::new(at, "expected a string")),
    };
    let mut seen = Vec::<String>::new();
    for (key, cite) in cites {
        if cite.trim().is_empty() {
            return Err(ManifestError::new(
                key,
                "is blank: say what the waiver rests on",
            ));
        }
        if seen.contains(&cite) {
            return Err(ManifestError::new(key, format!("cites `{cite}` twice")));
        }
        if form == CitationForm::Kk && check != "obligation" && !is_catalogue_id(&cite) {
            // A flow's check has a name of the flow's choosing, which reads as no adjective.
            let waiver = if CHECKS.iter().any(|(name, _)| *name == check) {
                format!("{check} waiver")
            } else {
                format!("waiver of the check `{check}`")
            };
            return Err(ManifestError::new(
                key,
                format!(
                    "`{cite}` is no catalogue entry's id: under [citations] form = \"kk\" a \
                     {waiver} cites one in full, `kk:t<n>-<name>` or `kk:c<n>-<name>`"
                ),
            ));
        }
        seen.push(cite);
    }
    Ok(seen)
}

/// Decode `[[waiver]]` and give each waiver to what its check reads: `programs`' gaps,
/// `coverage`'s argued items, `implementations`' differences, `checks`' expected partitions,
/// `mutations`.
#[allow(clippy::too_many_arguments)]
pub(super) fn distribute(
    value: &Value,
    form: CitationForm,
    projections: &[super::ProjectionSection],
    programs: &mut [Program],
    implementations: &mut [ImplementationSection],
    checks: &mut [CheckSection],
    coverage: &mut CoverageSection,
    mutations: &mut Vec<MutationWaiver>,
) -> Result<(), ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new("waiver", "expected [[waiver]] tables"));
    };
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("waiver[{index}]");
        let entry = table(entry, &prefix)?;
        // Every key a waiver may write; each check takes `check`, `cites`, `reason`, `ticket` and
        // its own.
        known_keys(
            entry,
            &prefix,
            &[
                "check",
                "program",
                "reaches",
                "item",
                "invariant",
                "implementation",
                "view",
                "mutation",
                "while_waived",
                "apart",
                "cites",
                "reason",
                "ticket",
            ],
        )?;
        let check_key = join(&prefix, "check");
        let check = match entry.get("check") {
            None => return Err(missing(&check_key)),
            Some(Value::String(check)) => check.clone(),
            Some(_) => return Err(ManifestError::new(check_key, "expected a string")),
        };
        // The checks kink-flow answers itself first, then the flow's: decode refuses a flow check
        // of a built-in's name, so the lookup is never ambiguous.
        let own = match CHECKS.iter().find(|(name, _)| *name == check) {
            Some((_, own)) => *own,
            None if checks.iter().any(|declared| declared.name == check) => CHECK_KEYS,
            None => {
                return Err(ManifestError::new(
                    check_key,
                    format!(
                        "`{check}` is no check a waiver accepts: `expectation`, `obligation`, \
                         `view`, `mutation`, or a [[check]] of the flow ({})",
                        if checks.is_empty() {
                            "the flow declares no [[check]]".to_owned()
                        } else {
                            format!(
                                "its checks: {}",
                                checks
                                    .iter()
                                    .map(|check| format!("`{}`", check.name))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        }
                    ),
                ));
            }
        };
        if let Some(key) = entry.keys().find(|key| {
            !own.contains(&key.as_str())
                && !["check", "cites", "reason", "ticket"].contains(&key.as_str())
        }) {
            return Err(ManifestError::new(
                join(&prefix, key),
                format!(
                    "is no key of a waiver of `{check}`, which takes {}",
                    own.iter()
                        .map(|key| format!("`{key}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        let cites = cites(entry, &prefix, &check, form)?;
        let reason = nonblank(
            entry,
            &prefix,
            "reason",
            "say why the determination is accepted",
        )?;
        let ticket = match entry.get("ticket") {
            None => None,
            Some(_) => Some(nonblank(
                entry,
                &prefix,
                "ticket",
                "name the work that would make the waiver lapse, or drop the key",
            )?),
        };
        match check.as_str() {
            "expectation" => expectation(entry, &prefix, cites, reason, ticket, programs)?,
            "obligation" => obligation(entry, &prefix, cites, reason, ticket, form, coverage)?,
            "mutation" => mutation(entry, &prefix, cites, reason, ticket, mutations)?,
            "view" => view(
                entry,
                &prefix,
                cites,
                reason,
                ticket,
                projections,
                programs,
                implementations,
            )?,
            _ => check_waiver(
                entry, &prefix, &check, cites, reason, ticket, programs, checks,
            )?,
        }
    }
    Ok(())
}

/// A waiver of the flow's check `name`: on `program`, `apart` against the check's other subjects.
#[allow(clippy::too_many_arguments)]
fn check_waiver(
    entry: &Table,
    prefix: &str,
    name: &str,
    cites: Vec<String>,
    reason: String,
    ticket: Option<String>,
    programs: &[Program],
    checks: &mut [CheckSection],
) -> Result<(), ManifestError> {
    let program = nonblank(entry, prefix, "program", "name a program of the flow")?;
    if !programs.iter().any(|declared| declared.id == program) {
        return Err(ManifestError::new(
            join(prefix, "program"),
            format!("`{program}` is no program of the flow"),
        ));
    }
    let check = checks
        .iter_mut()
        .find(|check| check.name == name)
        .expect("the lookup found the check");
    let key = join(prefix, "apart");
    let items = match entry.get("apart") {
        None => return Err(missing(&key)),
        Some(Value::Array(items)) if !items.is_empty() => items,
        Some(_) => {
            return Err(ManifestError::new(
                key,
                "expected a nonempty array of the check's subjects: those that stand apart from \
                 the rest",
            ));
        }
    };
    let mut apart = Vec::<String>::new();
    for (position, item) in items.iter().enumerate() {
        let at = format!("{key}[{position}]");
        let Some(subject) = item.as_str() else {
            return Err(ManifestError::new(at, "expected a string"));
        };
        // The specification is always on the side of the rest: every two-class partition then
        // has one spelling, and none states the specification alone against every leg.
        if subject == SPECIFICATION {
            return Err(ManifestError::new(
                at,
                "names `specification`: the specification is never waived apart; name the \
                 implementations that stand apart from it",
            ));
        }
        if !check.subjects.iter().any(|declared| declared == subject) {
            return Err(ManifestError::new(
                at,
                format!(
                    "`{subject}` is no subject of the check `{name}` (its subjects: {})",
                    check
                        .subjects
                        .iter()
                        .map(|subject| format!("`{subject}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        if let Some(first) = apart.iter().position(|other| other == subject) {
            return Err(ManifestError::new(
                at,
                format!("`{subject}` is named twice ({key}[{first}] names it first)"),
            ));
        }
        apart.push(subject.to_owned());
    }
    if check
        .implementations()
        .all(|subject| apart.iter().any(|named| named == subject))
    {
        return Err(ManifestError::new(
            key,
            if check.has_specification() {
                format!(
                    "names every implementation of the check `{name}`: the specification would \
                     stand alone against them, which no waiver accepts (`specification-apart`); \
                     a difference between the specification and one implementation is that \
                     implementation's view's, waived by `check = \"view\"`"
                )
            } else {
                format!(
                    "names every subject of the check `{name}`: nothing would be left for them to \
                     stand apart from"
                )
            },
        ));
    }
    if check.waivers.iter().any(|other| other.program == program) {
        return Err(ManifestError::new(
            prefix,
            format!("the partition of `{name}` on `{program}` is waived twice"),
        ));
    }
    check.waivers.push(CheckWaiver {
        program,
        apart,
        cites: cites.into_iter().next().unwrap_or_default(),
        reason,
        ticket,
    });
    Ok(())
}

fn expectation(
    entry: &Table,
    prefix: &str,
    cites: Vec<String>,
    reason: String,
    ticket: Option<String>,
    programs: &mut [Program],
) -> Result<(), ManifestError> {
    let key = join(prefix, "program");
    let id = nonblank(entry, prefix, "program", "name a program of the flow")?;
    let reaches_key = join(prefix, "reaches");
    let reaches = match entry.get("reaches") {
        None => return Err(missing(&reaches_key)),
        Some(Value::Table(reaches)) if reaches.is_empty() => {
            return Err(ManifestError::new(
                reaches_key,
                "states nothing the specification reaches: write it as an expectation is \
                 written (`ends = [..]` on a K flow)",
            ));
        }
        Some(Value::Table(reaches)) => reaches.clone(),
        Some(_) => return Err(ManifestError::new(reaches_key, "expected a table")),
    };
    let Some(program) = programs.iter_mut().find(|program| program.id == id) else {
        return Err(ManifestError::new(
            key,
            format!("`{id}` is no program of the flow"),
        ));
    };
    if program.rejected.is_some() {
        return Err(ManifestError::new(
            key,
            format!(
                "`{id}` states that it is rejected before it runs: it has no end, so no waiver \
                 of its ends"
            ),
        ));
    }
    if program.expect.is_none() && program.expect_for.scoped.is_none() {
        return Err(ManifestError::new(
            key,
            format!("`{id}` states no expectation this flow checks: the waiver accepts nothing"),
        ));
    }
    if program.expect_for.gap.is_some() {
        return Err(ManifestError::new(
            key,
            format!("`{id}`'s expectation is waived twice"),
        ));
    }
    program.expect_for.gap = Some(SpecGap {
        reason,
        reaches,
        cites: cites.into_iter().next().unwrap_or_default(),
        ticket,
    });
    Ok(())
}

fn obligation(
    entry: &Table,
    prefix: &str,
    cites: Vec<String>,
    reason: String,
    ticket: Option<String>,
    form: CitationForm,
    coverage: &mut CoverageSection,
) -> Result<(), ManifestError> {
    let key = join(prefix, "item");
    let item = nonblank(
        entry,
        prefix,
        "item",
        "name an obligation by its coverage id",
    )?;
    if form == CitationForm::Kk && cites.contains(&item) {
        return Err(ManifestError::new(
            join(prefix, "cites"),
            format!("cites `{item}`, the item it waives: cite what the argument rests on"),
        ));
    }
    if coverage.argued.iter().any(|argued| argued.item == item) {
        return Err(ManifestError::new(key, format!("`{item}` is waived twice")));
    }
    if coverage.pending.iter().any(|pending| pending.flip == item) {
        return Err(ManifestError::new(
            key,
            format!(
                "`{item}` is both waived and [[coverage.pending]]: a waiver accepts an open \
                 obligation, and `pending` accounts for a flip the consistency check could not \
                 decide (consistency-open), which has no verdict to waive"
            ),
        ));
    }
    let invariant = match entry.get("invariant") {
        None => None,
        Some(Value::String(name)) => Some(name.clone()),
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "invariant"),
                "expected a string",
            ));
        }
    };
    if let Some(name) = &invariant
        && !coverage
            .invariants
            .iter()
            .any(|declared| &declared.name == name)
    {
        return Err(ManifestError::new(
            join(prefix, "invariant"),
            format!("`{name}` names no [[coverage.invariant]] table"),
        ));
    }
    coverage.argued.push(ArguedItem {
        item,
        argument: reason,
        invariant,
        cites,
        ticket,
    });
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn view(
    entry: &Table,
    prefix: &str,
    cites: Vec<String>,
    reason: String,
    ticket: Option<String>,
    projections: &[super::ProjectionSection],
    programs: &[Program],
    implementations: &mut [ImplementationSection],
) -> Result<(), ManifestError> {
    let name = nonblank(
        entry,
        prefix,
        "implementation",
        "name an implementation of the flow",
    )?;
    let program = nonblank(entry, prefix, "program", "name a program of the flow")?;
    let view = nonblank(entry, prefix, "view", "name a view of the implementation")?;
    let Some(implementation) = implementations
        .iter_mut()
        .find(|implementation| implementation.name == name)
    else {
        return Err(ManifestError::new(
            join(prefix, "implementation"),
            format!("`{name}` is no implementation of the flow"),
        ));
    };
    if !programs.iter().any(|declared| declared.id == program) {
        return Err(ManifestError::new(
            join(prefix, "program"),
            format!("`{program}` is no program of the flow"),
        ));
    }
    let Some(declared_view) = implementation.view(&view) else {
        return Err(ManifestError::new(
            join(prefix, "view"),
            format!("`{view}` is no view of the implementation `{name}`"),
        ));
    };
    if declared_view
        .projection
        .as_deref()
        .and_then(|proj| projections.iter().find(|p| p.name == proj))
        .is_some_and(super::ProjectionSection::is_peers)
    {
        return Err(ManifestError::new(
            join(prefix, "view"),
            format!(
                "`{view}` names a `relation = \"peers\"` projection, which emits no \
                 specification-vs-implementation view verdict: waive a split between peers on its \
                 `[[check]]` with `check = \"<check-name>\"`"
            ),
        ));
    }
    if implementation
        .differences
        .iter()
        .any(|other| other.program == program && other.view == view)
    {
        return Err(ManifestError::new(
            prefix,
            format!("the verdict of `{name}` on `{program}` under `{view}` is waived twice"),
        ));
    }
    implementation.differences.push(DifferenceSection {
        program,
        view,
        reason,
        cites: cites.into_iter().next().unwrap_or_default(),
        ticket,
    });
    Ok(())
}

fn mutation(
    entry: &Table,
    prefix: &str,
    cites: Vec<String>,
    reason: String,
    ticket: Option<String>,
    mutations: &mut Vec<MutationWaiver>,
) -> Result<(), ManifestError> {
    let id = nonblank(
        entry,
        prefix,
        "mutation",
        "name a mutation by the row id `run` gives it",
    )?;
    if mutations.iter().any(|waiver| waiver.mutation == id) {
        return Err(ManifestError::new(
            join(prefix, "mutation"),
            format!("`{id}` is waived twice"),
        ));
    }
    let while_waived = match entry.get("while_waived") {
        None => Vec::new(),
        Some(value) => while_waived(value, &join(prefix, "while_waived"))?,
    };
    mutations.push(MutationWaiver {
        mutation: id,
        cites: cites.into_iter().next().unwrap_or_default(),
        reason,
        ticket,
        while_waived,
    });
    Ok(())
}

/// A mutation waiver's `while_waived`, at `at`: a nonempty array of nonblank program ids, none
/// twice, as written. Its shape alone is checked here: whether each names a program whose
/// expectation the flow waives is `run`'s to judge on every run ([`MutationWaiver::while_waived`]),
/// so that a waiver whose program has lost its expectation waiver, or never had one, lapses
/// rather than refusing the manifest.
fn while_waived(value: &Value, at: &str) -> Result<Vec<String>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new(
            at,
            "expected a nonempty array of program ids",
        ));
    };
    if entries.is_empty() {
        return Err(ManifestError::new(
            at,
            "names no program: name the programs whose waived expectations the waiver rests on, \
             or drop the key",
        ));
    }
    let mut programs = Vec::<String>::new();
    for (index, entry) in entries.iter().enumerate() {
        let key = format!("{at}[{index}]");
        let Value::String(program) = entry else {
            return Err(ManifestError::new(key, "expected a string"));
        };
        if program.trim().is_empty() {
            return Err(ManifestError::new(
                key,
                "is blank: name a program whose expectation the flow waives",
            ));
        }
        if programs.contains(program) {
            return Err(ManifestError::new(key, format!("names `{program}` twice")));
        }
        programs.push(program.clone());
    }
    Ok(programs)
}

#[cfg(test)]
mod tests {
    use super::is_catalogue_id;

    #[test]
    fn a_catalogue_id_is_a_full_entry_id() {
        for id in ["kk:t241-layout-kitem", "kk:c3-x", "kk:t14-a1-b2"] {
            assert!(is_catalogue_id(id), "{id}");
        }
        for id in [
            "kk:t241",
            "KK-WAVE0-S2",
            "kk:x241-a",
            "kk:t-a",
            "kk:t241-",
            "kk:t241-a--b",
            "kk:t241-Layout",
            "t241-a",
            "kk:t241-a b",
        ] {
            assert!(!is_catalogue_id(id), "{id}");
        }
    }
}
