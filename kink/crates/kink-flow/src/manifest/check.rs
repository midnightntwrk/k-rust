//! `[[check]]`: a check between subjects (kink/terminology.toml, "check"): the claim that on every
//! case of a projection's domain the check's subjects, the specification and implementations of
//! the flow, give one value of the projection (`relation = "equal"`).
//!
//! The relation `equal` asks whether two readings are one value, so it is reflexive, symmetric and
//! transitive: on each case the subjects that give a value fall into classes, and every pairwise
//! fact is read off them (two subjects agree exactly when they share a class). `compare` gives one
//! row per (check, program) ([`crate::compare`], "Checks between subjects").
//!
//! Decoding checks what the flow alone decides: the check's name is its own (no check kink-flow
//! answers itself, which a waiver names by the same word), its projection is one a value of two
//! subjects is compared under (`end` or `accepts`, not a metric, a snapshot relation or a trace),
//! and each implementation it names declares a view of that projection and states every cell the
//! projection compares. What depends on a front end (whether it compares two answers' cells) is
//! `compare`'s and `check`'s, at stage `check`.
//!
//! A check is no input of any run of the definition, as an implementation is not: it is in no
//! digest, key, memo or answer record. The compare document states it (`check_declarations`), and
//! the lock records its rows (`[[compare.check]]`).

use super::{
    ImplementationSection, ManifestError, ProjectionKind, ProjectionSection, join, known_keys,
    missing, table,
};
use toml::{Table, Value};

/// The name a check names the flow's specification by wherever a subject is named.
pub const SPECIFICATION: &str = "specification";

/// The relation a check's subjects are compared by.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckRelation {
    /// `equal`: the subjects give one value of the projection.
    Equal,
}

impl CheckRelation {
    /// The relation as `relation` writes it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equal => "equal",
        }
    }
}

/// One `[[check]]`, as decoded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckSection {
    /// `name`: unique among the flow's checks, and none of the checks kink-flow answers itself.
    pub name: String,
    /// `projection`: the flow's projection (of kind `end` or `accepts`) the subjects' values are
    /// compared under.
    pub projection: String,
    /// `subjects`: `specification` and implementations of the flow, each once, at least two, in
    /// the order written (`"all"` resolved: the specification, then every implementation in
    /// declaration order). The order of classes, and of subjects within a class.
    pub subjects: Vec<String>,
    /// `relation`: [`CheckRelation::Equal`], the default and the one relation today.
    pub relation: CheckRelation,
    /// `required`: whether the check's determinations decide `compare`'s status; true by
    /// default, so a split nothing accounts for is a finding unless the flow says otherwise.
    pub required: bool,
    /// `reason`: why a check that is not required is reported only; present exactly where
    /// `required = false`.
    pub reason: Option<String>,
    /// The flow's `[[waiver]]`s of `check = "<name>"`: the programs on which the subjects are
    /// declared to split as each waiver's `apart` says, in the order written.
    pub waivers: Vec<CheckWaiver>,
}

/// One `[[waiver]] check = "<check name>"`: on `program` the subjects `apart` give one value and
/// the check's other subjects another (one two-class partition, the specification always on the
/// side of the rest).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckWaiver {
    /// `program`: the id of a program of the flow.
    pub program: String,
    /// `apart`: the implementation subjects that stand apart from the rest, in the order written.
    pub apart: Vec<String>,
    /// `cites`: what the waiver rests on, as written.
    pub cites: String,
    /// `reason`: why the split is accepted, as written; reported, never compared.
    pub reason: String,
    /// `ticket`: the work that would make the waiver lapse, or `None`.
    pub ticket: Option<String>,
}

impl CheckSection {
    /// Whether the specification is a subject of the check.
    #[must_use]
    pub fn has_specification(&self) -> bool {
        self.subjects.iter().any(|subject| subject == SPECIFICATION)
    }

    /// The check's implementation subjects, in its order.
    pub fn implementations(&self) -> impl Iterator<Item = &str> {
        self.subjects
            .iter()
            .map(String::as_str)
            .filter(|subject| *subject != SPECIFICATION)
    }

    /// The declaration as documents name it: `{name, projection, subjects, relation, required}`,
    /// `subjects` resolved, and `reason` where the check is reported only.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = serde_json::json!({
            "name": self.name,
            "projection": self.projection,
            "subjects": self.subjects,
            "relation": self.relation.as_str(),
            "required": self.required,
        });
        if let Some(reason) = &self.reason {
            value["reason"] = serde_json::json!(reason);
        }
        value
    }
}

/// The names a check of the flow may not take: the checks a waiver names by that word
/// (`builtin`, decoded first so that a waiver's `check` names one check), and every check
/// kink-flow's documents answer (`reference/checks.toml`), so that no later built-in waiver check
/// can collide with a flow's check.
fn reserved(name: &str, builtin: &[&str]) -> Option<String> {
    if builtin.contains(&name) {
        return Some(format!(
            "`{name}` is a check kink-flow answers itself, which a waiver names by that word ({}): \
             give the check another name",
            builtin
                .iter()
                .map(|check| format!("`{check}`"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    if crate::determination::checks().contains_key(name) {
        return Some(format!(
            "`{name}` is the name of a check kink-flow's documents answer \
             (reference/checks.toml): give the check another name"
        ));
    }
    None
}

/// `[[check]]`, in the order written, against the flow's (effective) `projections` and its
/// `implementations`; `builtin` the checks a waiver names by their word.
pub(super) fn checks(
    value: &Value,
    projections: &[ProjectionSection],
    implementations: &[ImplementationSection],
    builtin: &[&str],
) -> Result<Vec<CheckSection>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new("check", "expected [[check]] tables"));
    };
    let mut checks = Vec::<CheckSection>::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("check[{index}]");
        let entry = table(entry, &prefix)?;
        let check = check(entry, &prefix, projections, implementations, builtin)?;
        if let Some(first) = checks.iter().position(|other| other.name == check.name) {
            return Err(ManifestError::new(
                join(&prefix, "name"),
                format!(
                    "`{}` is declared twice (check[{first}] declares it first)",
                    check.name
                ),
            ));
        }
        checks.push(check);
    }
    Ok(checks)
}

fn check(
    entry: &Table,
    prefix: &str,
    projections: &[ProjectionSection],
    implementations: &[ImplementationSection],
    builtin: &[&str],
) -> Result<CheckSection, ManifestError> {
    known_keys(
        entry,
        prefix,
        &[
            "name",
            "projection",
            "subjects",
            "relation",
            "required",
            "reason",
        ],
    )?;
    let name_key = join(prefix, "name");
    let name = match entry.get("name") {
        None => return Err(missing(&name_key)),
        Some(Value::String(name)) if name.trim().is_empty() => {
            return Err(ManifestError::new(name_key, "is blank: name the check"));
        }
        Some(Value::String(name)) => name.clone(),
        Some(_) => return Err(ManifestError::new(name_key, "expected a string")),
    };
    if let Some(detail) = reserved(&name, builtin) {
        return Err(ManifestError::new(name_key, detail));
    }
    let projection = projection(entry, prefix, projections)?;
    let subjects = subjects(entry, prefix, projection, implementations)?;
    for (position, subject) in subjects.iter().enumerate() {
        let Some(implementation) = implementations
            .iter()
            .find(|implementation| implementation.name == *subject)
        else {
            continue;
        };
        let key = match entry.get("subjects") {
            Some(Value::Array(_)) => format!("{}[{position}]", join(prefix, "subjects")),
            _ => join(prefix, "subjects"),
        };
        // A subject is compared through its view of the projection: its answer is read, and the
        // specification's compared with it, as that view reads and compares it.
        if !implementation
            .views
            .iter()
            .any(|view| view.projection.as_deref() == Some(projection.name.as_str()))
        {
            return Err(ManifestError::new(
                key,
                format!(
                    "`{subject}` declares no view of the projection `{0}`: a check compares each \
                     subject through its projection, so add `{{ projection = \"{0}\" }}` to its \
                     views (required or not)",
                    projection.name
                ),
            ));
        }
        if let Some(cell) = projection
            .compare
            .iter()
            .flatten()
            .find(|cell| implementation.omits.iter().any(|omitted| omitted == *cell))
        {
            return Err(ManifestError::new(
                key,
                format!(
                    "`{subject}` omits `{cell}`, which the projection `{}` compares: the check \
                     would compare nothing of it there",
                    projection.name
                ),
            ));
        }
    }
    let relation = match entry.get("relation") {
        None => CheckRelation::Equal,
        Some(Value::String(relation)) if relation == "equal" => CheckRelation::Equal,
        Some(Value::String(relation)) => {
            return Err(ManifestError::new(
                join(prefix, "relation"),
                format!(
                    "`{relation}` is no relation a check takes: `equal`, the one relation today"
                ),
            ));
        }
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "relation"),
                "expected a string",
            ));
        }
    };
    let (required, reason) = required(entry, prefix)?;
    Ok(CheckSection {
        name,
        projection: projection.name.clone(),
        subjects,
        relation,
        required,
        reason,
        waivers: Vec::new(),
    })
}

/// `required` and `reason`: a check is required unless it says `required = false`, and a check
/// that is reported only says why in `reason`. A `reason` beside a required check explains
/// nothing, so it is refused too.
fn required(entry: &Table, prefix: &str) -> Result<(bool, Option<String>), ManifestError> {
    let required = match entry.get("required") {
        None => true,
        Some(Value::Boolean(required)) => *required,
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "required"),
                "expected a boolean",
            ));
        }
    };
    let key = join(prefix, "reason");
    let reason = match (entry.get("reason"), required) {
        (None, true) => None,
        (None, false) => {
            return Err(ManifestError::new(
                key,
                "missing: `required = false` makes the check report-only: state why in `reason`",
            ));
        }
        (Some(_), true) => {
            return Err(ManifestError::new(
                key,
                "explains a check that is required: `reason` states why a check is report-only \
                 (`required = false`), so drop it or set `required = false`",
            ));
        }
        (Some(Value::String(reason)), false) if reason.trim().is_empty() => {
            return Err(ManifestError::new(
                key,
                "is blank: state why the check is report-only",
            ));
        }
        (Some(Value::String(reason)), false) => Some(reason.clone()),
        (Some(_), false) => return Err(ManifestError::new(key, "expected a string")),
    };
    Ok((required, reason))
}

/// `projection`: a projection of the flow a value of two subjects is compared under.
fn projection<'p>(
    entry: &Table,
    prefix: &str,
    projections: &'p [ProjectionSection],
) -> Result<&'p ProjectionSection, ManifestError> {
    let key = join(prefix, "projection");
    let name = match entry.get("projection") {
        None => return Err(missing(&key)),
        Some(Value::String(name)) => name,
        Some(_) => return Err(ManifestError::new(key, "expected a string")),
    };
    let Some(projection) = projections
        .iter()
        .find(|projection| projection.name == *name)
    else {
        return Err(ManifestError::new(
            key,
            format!(
                "`{name}` is no projection of the flow (its projections: {})",
                projections
                    .iter()
                    .map(|projection| format!("`{}`", projection.name))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    };
    let kind = if projection.metric.is_some() || projection.kind == ProjectionKind::Metric {
        Some("a metric projection, which measures one subject and compares no two")
    } else if projection.is_snapshot() {
        Some("a snapshot projection, judged against an accepted value")
    } else if projection.kind == ProjectionKind::Trace || projection.channels.is_some() {
        Some("a trace projection")
    } else {
        None
    };
    if let Some(kind) = kind {
        return Err(ManifestError::new(
            key,
            format!("`{name}` is {kind}: a check compares under an `end` or `accepts` projection"),
        ));
    }
    Ok(projection)
}

/// `subjects`: `"all"`, or an array of `specification` and implementations of the flow, each
/// once, at least two. On a `relation = "peers"` projection, `specification` is refused and
/// `"all"` expands to the implementations that declare a view of the projection.
fn subjects(
    entry: &Table,
    prefix: &str,
    projection: &ProjectionSection,
    implementations: &[ImplementationSection],
) -> Result<Vec<String>, ManifestError> {
    let key = join(prefix, "subjects");
    let names = || {
        implementations
            .iter()
            .map(|implementation| format!("`{}`", implementation.name))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let subjects = match entry.get("subjects") {
        None => return Err(missing(&key)),
        Some(Value::String(all)) if all == "all" => {
            if projection.is_peers() {
                let peers = implementations
                    .iter()
                    .filter(|implementation| {
                        implementation.views.iter().any(|view| {
                            view.projection.as_deref() == Some(projection.name.as_str())
                        })
                    })
                    .map(|implementation| implementation.name.clone())
                    .collect::<Vec<_>>();
                if peers.len() < 2 {
                    return Err(ManifestError::new(
                        key,
                        format!(
                            "\"all\" on peer projection `{}` selects {} implementation{}: a \
                             check compares at least two implementations declaring a view of it",
                            projection.name,
                            peers.len(),
                            if peers.len() == 1 { "" } else { "s" }
                        ),
                    ));
                }
                return Ok(peers);
            }
            let subjects = std::iter::once(SPECIFICATION.to_owned())
                .chain(
                    implementations
                        .iter()
                        .map(|implementation| implementation.name.clone()),
                )
                .collect::<Vec<_>>();
            if subjects.len() < 2 {
                return Err(ManifestError::new(
                    key,
                    "\"all\" is the specification alone, since the flow declares no \
                     implementation: a check compares at least two subjects",
                ));
            }
            return Ok(subjects);
        }
        Some(Value::Array(items)) => items,
        Some(_) => {
            return Err(ManifestError::new(
                key,
                "expected \"all\", or an array of subjects: \"specification\" and implementations \
                 of the flow",
            ));
        }
    };
    let mut names_written = Vec::<String>::new();
    for (position, item) in subjects.iter().enumerate() {
        let at = format!("{key}[{position}]");
        let Some(subject) = item.as_str() else {
            return Err(ManifestError::new(at, "expected a string"));
        };
        if subject == SPECIFICATION && projection.is_peers() {
            return Err(ManifestError::new(
                at,
                format!(
                    "the projection `{}` has `relation = \"peers\"`, which compares \
                     implementations with each other and has no `specification` subject",
                    projection.name
                ),
            ));
        }
        if subject != SPECIFICATION
            && !implementations
                .iter()
                .any(|implementation| implementation.name == subject)
        {
            return Err(ManifestError::new(
                at,
                format!(
                    "`{subject}` is no subject of the flow: `specification`, or an implementation \
                     (its implementations: {})",
                    names()
                ),
            ));
        }
        if let Some(first) = names_written.iter().position(|other| other == subject) {
            return Err(ManifestError::new(
                at,
                format!("`{subject}` is named twice ({key}[{first}] names it first)"),
            ));
        }
        names_written.push(subject.to_owned());
    }
    match names_written.len() {
        0 => Err(ManifestError::new(
            key,
            "names no subject: a check compares at least two",
        )),
        1 => Err(ManifestError::new(
            key,
            "names one subject: a check compares at least two",
        )),
        _ => Ok(names_written),
    }
}
