//! Behavioral domains: a projection's `domain = { hits = [...], excludes_hit = [...] }`
//! (README "Projections"), resolved once per command for the commands that read membership
//! (`run`, `compare`, `accept`, `prune`; `crate::cli::run_command`).
//!
//! **The patterns.** `hits` and `excludes_hit` name patterns of the flow's pattern list, the
//! list `query` reads by default ([`crate::pattern::declared_patterns`] with no list operand):
//! the manifest's `[[patterns]]`, or, where it declares none, the list the front end's layout
//! names ([`PatternSources::layout`]: the krs front end's `PATTERNS.toml`). A pattern list a
//! command line names (prune's `PATTERNS` operand) is not read: the domain is a fact of the flow.
//! An id that is no pattern of the list is a manifest error at `projection[i].domain.hits[j]`
//! (`.excludes_hit[j]`), and a behavioral domain of a flow with no pattern list from either
//! source is refused at `projection[i].domain.hits` (`.excludes_hit`). Neither can be checked
//! when the manifest is decoded: a pattern list is read only by a command that asks patterns,
//! and a KRS package exists only once a front end compiles it.
//!
//! **Membership** is decided on the specification's baseline only, never a mutant's, so no
//! mutation moves a domain. A pattern hits a program where `query` answers `hit`: some run of the
//! program reaches a state the pattern matches. It does not hit where `query` answers a final
//! `no`, which it gives only on a comparable baseline. Any other answer (`unknown`, `error`,
//! `invalid-pattern`) is not decided. A domain selects cases, and every projection observes a
//! case through its whole set of runs, so the existential answer is the case's: a case some run
//! of which reaches the pattern is held under `hits` and excluded by `excludes_hit`, whatever
//! its other runs do. A program the glob part holds is then held where some `hits` pattern hits
//! (with `hits`) and no `excludes_hit` pattern hits, outside where every `hits` pattern decidedly
//! does not hit or some `excludes_hit` pattern hits, and undecided otherwise: membership is a
//! boolean function of the answers, decided wherever the decided answers fix it. A program whose
//! entry states that it is rejected before it runs has no run, so it hits nothing: it is outside
//! a domain with `hits` and not excluded by `excludes_hit`.
//!
//! **Asking.** Each pair is asked through `query`'s own asker, keys and pattern cache
//! ([`crate::query::query_cells`]), only for the programs the glob part holds: the `hits`
//! patterns in the order written until one hits, then the `excludes_hit` patterns until one
//! hits. Membership is computed by every command that reads it, never read from a document.
//!
//! **The clock.** An undecided membership names the run the clock stopped where the answer it
//! rests on does ([`Membership::Undecided`]'s `clock_stopped`): the program's baseline, or the
//! pattern's search. Such a membership is a fact of the host, which the lock's clock rule reads
//! as a stopped baseline of the projection (`crate::clock`); any other undecided membership is a
//! fact of the definition and the corpus.

use crate::{
    manifest::{DomainFloor, FlowManifest, ManifestError, Membership},
    pattern::{KrsPatternPackages, PatternList, declared_patterns},
    query::{HitCell, QueryFloor, query_cells},
    search::PollFloor,
};
use serde_json::Value;
use std::{collections::BTreeMap, num::NonZeroUsize, path::Path, sync::Arc};

/// Where a command finds the flow's pattern list beside the manifest's `[[patterns]]`: what the
/// front end provides (`crate::cli::FrontEnd`), as `query` reads it by default.
#[derive(Clone, Copy, Default)]
pub struct PatternSources<'a> {
    /// The list the front end's layout names for a corpus whose manifest declares no
    /// `[[patterns]]` (the krs front end's `PATTERNS.toml`, where it exists); `None` for a front
    /// end with no layout list.
    pub layout: Option<&'a Path>,
    /// The front end that compiles each `[[patterns]] krs` package.
    pub krs: Option<&'a dyn KrsPatternPackages>,
}

/// The refusal of a behavioral domain in a flow with no pattern list.
pub const NO_PATTERN_LIST: &str = "names patterns, and the flow has no pattern list: declare \
     them in FLOW.toml (`[[patterns]] files = \"GLOB\"` or `[[patterns]] krs = \"PACKAGE\"`), or \
     keep them in the front end's own pattern list (krs: the corpus's `PATTERNS.toml`)";

/// The manifest with every behavioral domain's membership resolved (module documentation), or
/// `None` where no projection has an unresolved one (a flow without `hits` and `excludes_hit`
/// reads no pattern list and admits nothing here).
///
/// # Errors
///
/// A manifest error naming the key: a flow with no pattern list, a list that does not assemble,
/// or an id that is no pattern of it.
pub fn resolve(
    manifest: &FlowManifest,
    sources: PatternSources<'_>,
    cache: Option<&Path>,
) -> Result<Option<FlowManifest>, ManifestError> {
    resolve_under(manifest, sources, cache, QueryFloor::Own("corpus"), None, None)
}

/// [`resolve`], its chain runs' floor of polls taken as `floor` says; each resolved domain names
/// the floor it was resolved under ([`DomainFloor`]).
///
/// # Errors
///
/// As [`resolve`]'s, and `--poll-floor corpus` refused where the result cache holds no current
/// record of a program the selection leaves out.
fn resolve_under(
    manifest: &FlowManifest,
    sources: PatternSources<'_>,
    cache: Option<&Path>,
    floor: QueryFloor<'_>,
    jobs: Option<NonZeroUsize>,
    memory_reserve_kib: Option<u64>,
) -> Result<Option<FlowManifest>, ManifestError> {
    let behavioral = unresolved(manifest);
    if behavioral.is_empty() {
        return Ok(None);
    }
    let asked = asked_patterns(manifest, &behavioral, sources)?;
    let position = |id: &str| {
        asked
            .patterns
            .iter()
            .position(|pattern| pattern.id == id)
            .expect("every id is a pattern of the list")
    };
    let mut resolved = vec![BTreeMap::<String, Membership>::new(); behavioral.len()];
    let mut asked_any = false;
    let (document, _) = query_cells(
        manifest,
        &asked,
        cache,
        floor,
        jobs,
        memory_reserve_kib,
        &mut |document, _, cells| {
        asked_any = true;
        let rows = programs_by_id(document);
        for (slot, &index) in behavioral.iter().enumerate() {
            let domain = manifest.projections[index]
                .domain
                .as_ref()
                .expect("a behavioral projection has a domain");
            let hits = domain
                .hits
                .iter()
                .map(|id| position(id))
                .collect::<Vec<_>>();
            let excludes = domain
                .excludes_hit
                .iter()
                .map(|id| position(id))
                .collect::<Vec<_>>();
            for (at, program) in manifest.programs.iter().enumerate() {
                if !domain.holds(program) {
                    continue;
                }
                let membership = if program.rejected.is_some() {
                    rejected_membership(&domain.hits)
                } else {
                    let baseline_clock = rows
                        .get(program.id.as_str())
                        .is_some_and(|row| crate::clock::baseline_stopped(row))
                        .then(|| "baseline".to_owned());
                    let mut ask = |pattern: usize| match cells.cell(pattern, at) {
                        Ok((HitCell::Hit, _)) => Answer::Hit,
                        Ok((HitCell::No, _)) => Answer::No,
                        Ok((HitCell::Unknown, _)) => Answer::Unknown(
                            cells
                                .clock_stopped(pattern, at)
                                .or_else(|| baseline_clock.clone()),
                        ),
                        Err(_) => Answer::Unknown(baseline_clock.clone()),
                    };
                    decide(&hits, &excludes, &asked, &mut ask)
                };
                resolved[slot].insert(program.id.clone(), membership);
            }
        }
    });
    if document["poll_floor"]["outcome"] == "refused" {
        return Err(ManifestError::new(
            "--poll-floor",
            document["poll_floor"]["detail"].as_str().unwrap_or_default(),
        ));
    }
    let resolved_floor = asked_any.then(|| DomainFloor {
        poll_floor: document["poll_floor"].as_u64(),
        over: match floor {
            QueryFloor::Own(over) => over,
            QueryFloor::Corpus(_) => "corpus",
            QueryFloor::Given(_) => "given",
        },
    });
    if !asked_any {
        // The specification or the list was refused: no pattern was asked, and the command's
        // own admission refuses the specification as this one did.
        let reason = document["spec"]["refusal"]["detail"]
            .as_str()
            .or_else(|| document["pattern_list"]["detail"].as_str())
            .unwrap_or("the specification was not admitted");
        for (slot, &index) in behavioral.iter().enumerate() {
            let domain = manifest.projections[index]
                .domain
                .as_ref()
                .expect("a behavioral projection has a domain");
            for program in manifest.programs.iter().filter(|p| domain.holds(p)) {
                let membership = if program.rejected.is_some() {
                    rejected_membership(&domain.hits)
                } else {
                    Membership::Undecided {
                        detail: format!("no pattern was asked: {reason}"),
                        clock_stopped: None,
                    }
                };
                resolved[slot].insert(program.id.clone(), membership);
            }
        }
    }
    let mut manifest = manifest.clone();
    for (slot, index) in behavioral.into_iter().enumerate() {
        if let Some(domain) = manifest.projections[index].domain.as_mut() {
            domain.resolved = Some(Arc::new(std::mem::take(&mut resolved[slot])));
            domain.resolved_floor = resolved_floor;
        }
    }
    Ok(Some(manifest))
}

/// Like [`resolve`], but resolves behavioral domains over only the programs accepted by `keep`,
/// attaching the resolved membership maps back onto a clone of `manifest` so excluded programs
/// never trigger baseline runs or pattern queries.
fn resolve_selected(
    manifest: &FlowManifest,
    keep: impl Fn(&crate::manifest::Program) -> bool,
    sources: PatternSources<'_>,
    cache: Option<&Path>,
    floor: QueryFloor<'_>,
    jobs: Option<NonZeroUsize>,
    memory_reserve_kib: Option<u64>,
) -> Result<Option<FlowManifest>, ManifestError> {
    if manifest.programs.iter().all(&keep) {
        return resolve_under(manifest, sources, cache, floor, jobs, memory_reserve_kib);
    }
    let filtered = FlowManifest {
        programs: manifest
            .programs
            .iter()
            .filter(|program| keep(program))
            .cloned()
            .collect(),
        ..manifest.clone()
    };
    let Some(resolved_filtered) =
        resolve_under(&filtered, sources, cache, floor, jobs, memory_reserve_kib)?
    else {
        return Ok(None);
    };
    let mut out = manifest.clone();
    for (dst, src) in out
        .projections
        .iter_mut()
        .zip(resolved_filtered.projections)
    {
        if let (Some(dst_domain), Some(src_domain)) = (&mut dst.domain, src.domain) {
            dst_domain.resolved = src_domain.resolved;
            dst_domain.resolved_floor = src_domain.resolved_floor;
        }
    }
    Ok(Some(out))
}

/// Like [`resolve`], but resolves behavioral domains over verification-scoped programs alone
/// (`manifest.verification_manifest()`) so `run` and `prune` never execute baselines for
/// `scope = "compare"` entries. The resolved membership maps are attached back to a clone of
/// `manifest`, preserving all programs on the returned manifest.
///
/// # Errors
///
/// Same as [`resolve`].
pub fn resolve_for_verification(
    manifest: &FlowManifest,
    sources: PatternSources<'_>,
    cache: Option<&Path>,
) -> Result<Option<FlowManifest>, ManifestError> {
    resolve_for_verification_with(manifest, sources, cache, None, None)
}

/// Like [`resolve_for_verification`], propagating `--jobs` and `--memory-reserve` into the
/// underlying [`query_cells`] baseline update and pattern queries.
///
/// # Errors
///
/// Same as [`resolve`].
pub fn resolve_for_verification_with(
    manifest: &FlowManifest,
    sources: PatternSources<'_>,
    cache: Option<&Path>,
    jobs: Option<NonZeroUsize>,
    memory_reserve_kib: Option<u64>,
) -> Result<Option<FlowManifest>, ManifestError> {
    resolve_selected(
        manifest,
        |program| program.scope.includes_verification(),
        sources,
        cache,
        QueryFloor::Own("corpus"),
        jobs,
        memory_reserve_kib,
    )
}

/// Like [`resolve`], but resolves behavioral domains over only the named program `ids` (e.g. from
/// `run --program` / `--programs-from`), so unselected programs never trigger baseline runs or
/// pattern queries. The chain runs' floor of polls is the selection's, as the mutants' is, unless
/// `poll_floor` (`run --poll-floor`) states the corpus's or a number.
///
/// # Errors
///
/// Same as [`resolve`], and `--poll-floor corpus` refused where the result cache holds no current
/// record of a program the selection leaves out.
pub fn resolve_for_ids(
    manifest: &FlowManifest,
    ids: &[String],
    sources: PatternSources<'_>,
    cache: Option<&Path>,
    poll_floor: Option<PollFloor>,
) -> Result<Option<FlowManifest>, ManifestError> {
    let floor = match poll_floor {
        None => QueryFloor::Own("selection"),
        Some(PollFloor::Corpus) => QueryFloor::Corpus(manifest),
        Some(PollFloor::Given(polls)) => QueryFloor::Given(polls),
    };
    resolve_selected(
        manifest,
        |program| ids.iter().any(|id| id == &program.id),
        sources,
        cache,
        floor,
        None,
        None,
    )
}

/// The projections of `manifest` whose behavioral domain is not resolved, by index.
fn unresolved(manifest: &FlowManifest) -> Vec<usize> {
    manifest
        .projections
        .iter()
        .enumerate()
        .filter(|(_, projection)| {
            projection
                .domain
                .as_ref()
                .is_some_and(|domain| domain.is_behavioral() && domain.resolved.is_none())
        })
        .map(|(index, _)| index)
        .collect()
}

/// Checks the pattern ids of every behavioral domain of `manifest` against the flow's pattern
/// list (module documentation), asking nothing.
///
/// # Errors
///
/// As [`resolve`]'s.
pub fn check(manifest: &FlowManifest, sources: PatternSources<'_>) -> Result<(), ManifestError> {
    let behavioral = unresolved(manifest);
    if behavioral.is_empty() {
        return Ok(());
    }
    asked_patterns(manifest, &behavioral, sources).map(|_| ())
}

/// The patterns the domains of the projections at `behavioral` name, from the flow's pattern
/// list, without claims or expectations (no claim is asked, and no obligation is judged), in the
/// list's order.
fn asked_patterns(
    manifest: &FlowManifest,
    behavioral: &[usize],
    sources: PatternSources<'_>,
) -> Result<PatternList, ManifestError> {
    let domain_of = |index: usize| {
        manifest.projections[index]
            .domain
            .as_ref()
            .expect("a behavioral projection has a domain")
    };
    let layout = sources.layout.filter(|_| manifest.patterns.is_empty());
    if manifest.patterns.is_empty() && layout.is_none() {
        let index = behavioral[0];
        let key = if domain_of(index).hits.is_empty() {
            "excludes_hit"
        } else {
            "hits"
        };
        return Err(ManifestError::new(
            format!("projection[{index}].domain.{key}"),
            NO_PATTERN_LIST,
        ));
    }
    let list = declared_patterns(manifest, layout, sources.krs)?;
    let mut needed = Vec::<String>::new();
    for &index in behavioral {
        let domain = domain_of(index);
        for (key, ids) in [
            ("hits", &domain.hits),
            ("excludes_hit", &domain.excludes_hit),
        ] {
            for (position, id) in ids.iter().enumerate() {
                if !list.patterns.iter().any(|pattern| &pattern.id == id) {
                    return Err(ManifestError::new(
                        format!("projection[{index}].domain.{key}[{position}]"),
                        format!(
                            "`{id}` is no pattern of the flow's pattern list (the list `query` \
                             reads by default)"
                        ),
                    ));
                }
                if !needed.contains(id) {
                    needed.push(id.clone());
                }
            }
        }
    }
    Ok(PatternList {
        patterns: list
            .patterns
            .into_iter()
            .filter(|pattern| needed.contains(&pattern.id))
            .map(|mut pattern| {
                pattern.programs = None;
                pattern.expect = None;
                pattern
            })
            .collect(),
    })
}

/// The membership of a program whose entry states that it is rejected before it runs: it has
/// no run, so it hits nothing (module documentation).
fn rejected_membership(hits: &[String]) -> Membership {
    if hits.is_empty() {
        Membership::Held
    } else {
        Membership::Outside
    }
}

/// A pattern's answer on one program, as membership reads it.
enum Answer {
    Hit,
    No,
    /// Not decided, with the run the clock stopped where the answer rests on one.
    Unknown(Option<String>),
}

/// What a disjunction of patterns gives: some pattern hits, every one does not, or neither,
/// with the patterns not decided and the first run the clock stopped among them.
enum Disjunction {
    True,
    False,
    Unknown(Vec<usize>, Option<String>),
}

/// Whether some pattern of `patterns` hits, asking each in order until one does.
fn any_hit(patterns: &[usize], ask: &mut dyn FnMut(usize) -> Answer) -> Disjunction {
    let mut unknown = Vec::new();
    let mut clock = None;
    for &pattern in patterns {
        match ask(pattern) {
            Answer::Hit => return Disjunction::True,
            Answer::No => {}
            Answer::Unknown(stopped) => {
                unknown.push(pattern);
                clock = clock.or(stopped);
            }
        }
    }
    if unknown.is_empty() {
        Disjunction::False
    } else {
        Disjunction::Unknown(unknown, clock)
    }
}

/// The membership of a program the glob part holds, from `hits` (empty: no condition) and
/// `excludes` (module documentation, "Membership").
fn decide(
    hits: &[usize],
    excludes: &[usize],
    list: &PatternList,
    ask: &mut dyn FnMut(usize) -> Answer,
) -> Membership {
    let included = if hits.is_empty() {
        Disjunction::True
    } else {
        any_hit(hits, ask)
    };
    if matches!(included, Disjunction::False) {
        return Membership::Outside;
    }
    let excluded = any_hit(excludes, ask);
    let mut unknown = Vec::new();
    let mut clock = None;
    match excluded {
        Disjunction::True => return Membership::Outside,
        Disjunction::False => {}
        Disjunction::Unknown(patterns, stopped) => {
            unknown.extend(patterns);
            clock = stopped;
        }
    }
    if let Disjunction::Unknown(patterns, stopped) = included {
        unknown.splice(0..0, patterns);
        clock = stopped.or(clock);
    }
    if unknown.is_empty() {
        return Membership::Held;
    }
    let named = unknown
        .iter()
        .map(|at| format!("`{}`", list.patterns[*at].id))
        .collect::<Vec<_>>()
        .join(", ");
    Membership::Undecided {
        detail: format!(
            "whether {named} hit{} the program's baseline is not decided (`query` gives the cause)",
            if unknown.len() == 1 { "s" } else { "" }
        ),
        clock_stopped: clock,
    }
}

/// The query document's program rows by id.
fn programs_by_id(document: &Value) -> BTreeMap<&str, &Value> {
    document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|row| Some((row["id"].as_str()?, row)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pattern::{PatternEntry, PatternForm};

    fn list(ids: &[&str]) -> PatternList {
        PatternList {
            patterns: ids
                .iter()
                .map(|id| PatternEntry {
                    id: (*id).to_owned(),
                    form: PatternForm::Single("<k> . </k>".to_owned()),
                    programs: None,
                    expect: None,
                    note: None,
                    imports: Vec::new(),
                    source: None,
                })
                .collect(),
        }
    }

    /// Membership is decided wherever the decided answers fix it: one hit of `hits` holds the
    /// case although another `hits` pattern is unknown, one hit of `excludes_hit` excludes it
    /// whatever the rest is, and an unknown answer the outcome depends on leaves it undecided,
    /// naming the clock where the answer rests on a stopped run.
    #[test]
    fn membership_is_decided_where_the_decided_answers_fix_it() {
        let patterns = list(&["a", "b", "x"]);
        let answers = |values: [&'static str; 3]| {
            move |pattern: usize| match values[pattern] {
                "hit" => Answer::Hit,
                "no" => Answer::No,
                "clock" => Answer::Unknown(Some("search".to_owned())),
                _ => Answer::Unknown(None),
            }
        };
        let decided = |values, hits: &[usize], excludes: &[usize]| {
            decide(hits, excludes, &patterns, &mut answers(values))
        };
        assert_eq!(
            decided(["unknown", "hit", "no"], &[0, 1], &[2]),
            Membership::Held
        );
        assert_eq!(
            decided(["no", "no", "unknown"], &[0, 1], &[2]),
            Membership::Outside
        );
        assert_eq!(
            decided(["unknown", "no", "hit"], &[0, 1], &[2]),
            Membership::Outside
        );
        assert_eq!(decided(["no", "no", "hit"], &[], &[2]), Membership::Outside);
        assert_eq!(decided(["no", "no", "no"], &[], &[2]), Membership::Held);
        assert_eq!(
            decided(["clock", "no", "no"], &[0, 1], &[2]),
            Membership::Undecided {
                detail: "whether `a` hits the program's baseline is not decided (`query` gives \
                         the cause)"
                    .to_owned(),
                clock_stopped: Some("search".to_owned()),
            }
        );
        assert_eq!(
            decided(["hit", "no", "unknown"], &[0], &[2]),
            Membership::Undecided {
                detail: "whether `x` hits the program's baseline is not decided (`query` gives \
                         the cause)"
                    .to_owned(),
                clock_stopped: None,
            }
        );
        assert_eq!(rejected_membership(&["a".to_owned()]), Membership::Outside);
        assert_eq!(rejected_membership(&[]), Membership::Held);
    }
}
