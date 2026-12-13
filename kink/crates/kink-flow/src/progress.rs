//! Presentation: the text of every progress line kink-flow's commands print on stderr
//! (`--progress`, [`crate::cli::FrontEnd::progress`], and `KINK_FLOW_PROGRESS`), from the facts
//! the outcome code passes. `src/evaluation/modules.rs` classifies this file
//! [`Presentation`](crate::evaluation::modules::Class::Presentation): editing a line here keeps
//! the evaluation identity, and so every stored record.
//!
//! Why no edit here can reach a record: what this module's code computes leaves it only
//! through what its visible items give back and what they write. The outcome code gets back
//! nothing from [`say`] (it returns `()`, takes no `&mut` and touches no shared state), and from
//! [`timed_baseline`] only what its `work` returned (it is generic in that result, so it can
//! give back no other value, and it runs `work` once on the calling thread). [`Line`] is data
//! the outcome code builds and hands over; it has no method and no trait that turns it into
//! text. What [`say`] writes goes to the front end's sink or to stderr, which no record, row,
//! document or lock reads. `evaluation::tests::presentation_files_give_nothing_back` checks
//! these shapes on every presentation file.

use crate::jobs::AheadStats;
use crate::search::plural;
use k_rust::inner::BubbleParseCacheStats;

/// Where a command's progress lines go: the front end's sink, `None` without `--progress`.
pub type Sink<'a> = Option<&'a (dyn Fn(&str) + Sync)>;

/// A progress line's facts. Each variant is one line, or none where its facts say there is
/// nothing to tell.
pub enum Line<'a> {
    /// `run`: the run's start, before the baseline results.
    RunStarts {
        /// `run --baselines-only`.
        baselines_only: bool,
        /// The mutations the run selected.
        mutations: usize,
        /// The corpus's programs.
        programs: usize,
    },
    /// `run`: the specification's admission starts.
    AdmittingSpecification,
    /// `run`: the baseline runner is being prepared.
    PreparingBaselineRunner,
    /// `run`: k-rust's whole-text answer about the definition is being read
    /// ([`crate::whole_text`]), once, before any program runs.
    ReadingWholeText,
    /// `run`: the list's mutations are being resolved.
    Resolving {
        /// Whether `--only` narrowed the resolutions.
        narrowed: bool,
        /// How many are resolved.
        considered: usize,
        /// The list's mutations.
        listed: usize,
    },
    /// `run`: how many resolutions the resolution memo settled (no line when none).
    SettledFromMemo {
        /// Settled from the memo.
        from_memo: usize,
        /// Considered.
        considered: usize,
    },
    /// `run`: one more live resolution was made.
    Resolved {
        /// Made so far.
        made: usize,
        /// To make.
        total: usize,
    },
    /// `run`: failed resolutions made again on the calling thread (no line when none).
    ResolvingAgain {
        /// How many.
        again: usize,
    },
    /// `run`: what the bubble-parse cache did while the live resolutions loaded (no line when
    /// no resolution was live). The counts depend on which loads ran first under `--jobs`.
    BubbleParses {
        /// Live resolutions.
        live: usize,
        /// The cache's counters before them.
        before: BubbleParseCacheStats,
        /// And after.
        after: BubbleParseCacheStats,
    },
    /// `run --jobs`: parallel input reading and cache-key lookup starts.
    PreparingInputs {
        /// Number of non-rejected programs being prepared.
        count: usize,
        /// The jobs' ceiling.
        ceiling: usize,
    },
    /// `run --jobs`: periodic progress while preparing program inputs.
    InputsPrepared {
        /// Prepared so far.
        done: usize,
        /// Total to prepare.
        total: usize,
    },
    /// `run`: the baselines to run live.
    BaselinesQueued {
        /// How many.
        queued: usize,
        /// The jobs' ceiling.
        ceiling: usize,
    },
    /// `run`: a program's baseline row is decided, in corpus order.
    BaselineRow {
        /// Its place, from 0.
        position: usize,
        /// The corpus's programs.
        count: usize,
        /// Its program.
        id: &'a str,
        /// The row's class.
        class: Option<&'a str>,
        /// Whether a store served it.
        stored: bool,
    },
    /// `run`: a mutation's row is decided.
    MutationRow {
        /// Its place, from 0.
        position: usize,
        /// The mutations selected.
        count: usize,
        /// Its id.
        id: &'a str,
        /// The row's status.
        status: Option<&'a str>,
    },
    /// `run --jobs`: what work ahead did so far.
    AheadSoFar(AheadStats),
    /// `coverage`: the coverage command's start.
    CoverageStarts {
        /// Whether tier 2 (condition flips) will run.
        tier_two: bool,
        /// The corpus's programs.
        programs: usize,
    },
    /// `coverage`: the front end is spelling and judging the in-scope condition flips.
    CoveragePreparingFlips {
        /// In-scope flip obligations to judge.
        obligations: usize,
    },
    /// `coverage`: resolving the admitted condition flips against `definition.k`.
    CoverageFlipsResolving {
        /// Admitted flips to resolve.
        count: usize,
    },
    /// `coverage`: starting the kill search over the reached condition flips.
    CoverageFlipsStart {
        /// Flips that enter the kill search.
        to_run: usize,
        /// Flips deduced unreached without a mutant run.
        unreached: usize,
        /// Flips refused before running.
        refused: usize,
    },
    /// `coverage`: one condition flip's verdict is decided.
    CoverageFlipRow {
        /// Its place among the searched flips, from 0.
        position: usize,
        /// The searched flips.
        count: usize,
        /// Its id.
        id: &'a str,
        /// Its coverage flip status (`distinguished`, `undistinguished`, ...).
        status: Option<&'a str>,
    },
    /// `prune --full`: the mutation list's `run --full`.
    PruneRunFull,
    /// `prune --full`: the patterns' `query --full`.
    PruneQueryFull,
    /// `prune`: the mutation list's first-kill run.
    PruneRunFirstKill,
    /// `prune`: the patterns' query, each walk to its first hit.
    PruneQueryFirstHit,
    /// `prune`: the corpus's coverage.
    PruneCoverage,
    /// `prune`: an obligation's cell on a case is decided.
    PruneCell {
        /// The obligation's family.
        family: &'a str,
        /// Its id.
        id: &'a str,
        /// The projection it is listed under.
        listed: Option<&'a str>,
        /// The case.
        case: &'a str,
        /// Whether it discharges there, `None` when unknown.
        discharges: Option<bool>,
        /// Whether a cache served it, `None` when asked for another projection.
        cached: Option<bool>,
    },
    /// `admit`: the tier-1 coverage of the corpus and the candidates.
    AdmitCoverage {
        /// The corpus's cases.
        cases: usize,
        /// The candidates.
        candidates: usize,
    },
    /// `admit`: compare's run of the flow's implementations.
    AdmitCompare {
        /// The candidates asked.
        candidates: usize,
    },
    /// `admit`: the corpus's kill search of the list, without `--lock`.
    AdmitCorpusKills {
        /// The corpus's cases.
        cases: usize,
    },
    /// `admit`: a candidate's cells of the list's mutations.
    AdmitCandidate {
        /// Its place, from 0.
        place: usize,
        /// The candidates judged.
        count: usize,
        /// Its id.
        id: &'a str,
    },
    /// `compare` or `compare --fill` starts.
    CompareStarts {
        /// Selected implementations.
        implementations: usize,
        /// Selected programs.
        programs: usize,
        /// True under `--fill`.
        fill: bool,
    },
    /// `compare`: admitting the specification.
    CompareAdmitting,
    /// `compare`: preparing the baseline runner.
    ComparePreparingBaselineRunner,
    /// `compare --jobs`: queued live runs of implementations.
    CompareQueued {
        /// Queued live runs.
        queued: usize,
        /// Maximum runs in flight.
        ceiling: usize,
    },
    /// `query`: the query command's start.
    QueryStarts {
        /// Selected patterns.
        patterns: usize,
        /// Programs in the corpus.
        programs: usize,
        /// True under `--full`.
        full: bool,
    },
    /// `query`: progress while evaluating program batches.
    QueryProgress {
        /// Programs finished so far in this phase.
        done: usize,
        /// Total programs in this phase.
        total: usize,
    },
}

/// Prints `line` to `sink`, when there is one and the line's facts tell something.
pub fn say(sink: Sink<'_>, line: Line<'_>) {
    let Some(sink) = sink else {
        return;
    };
    let text = match line {
        Line::RunStarts {
            baselines_only: true,
            programs,
            ..
        } => format!(
            "run: the baseline results alone, on {}; no mutation list is judged",
            plural(programs, "program"),
        ),
        Line::RunStarts {
            mutations,
            programs,
            ..
        } => format!(
            "run: {} on {}, after the baseline results",
            plural(mutations, "mutation"),
            plural(programs, "program"),
        ),
        Line::AdmittingSpecification => {
            "run: admitting the specification (its load, compile and checks)".to_owned()
        }
        Line::PreparingBaselineRunner => "run: preparing the baseline runner".to_owned(),
        Line::ReadingWholeText => {
            "run: reading the definition's whole text (a report, once per definition)".to_owned()
        }
        Line::Resolving {
            narrowed: true,
            considered,
            listed,
        } => format!(
            "run: resolving {considered} of the list's {} (--only)",
            plural(listed, "mutation")
        ),
        Line::Resolving { listed, .. } => {
            format!("run: resolving the list's {}", plural(listed, "mutation"))
        }
        Line::SettledFromMemo { from_memo: 0, .. }
        | Line::ResolvingAgain { again: 0 }
        | Line::BubbleParses { live: 0, .. }
        | Line::PreparingInputs { count: 0, .. }
        | Line::CoveragePreparingFlips { obligations: 0 }
        | Line::CoverageFlipsResolving { count: 0 }
        | Line::CompareQueued { queued: 0, .. } => return,
        Line::SettledFromMemo {
            from_memo,
            considered,
        } => format!(
            "run: {from_memo} of {} settled from the resolution memo",
            plural(considered, "mutation")
        ),
        Line::Resolved { made, total } => format!("run: resolved {made} of {total}"),
        Line::ResolvingAgain { again } => format!(
            "run: resolving {} again on the calling thread (a failed load may be a stack stop)",
            plural(again, "failed mutation")
        ),
        Line::BubbleParses { before, after, .. } => format!(
            "run: bubble parses while resolving: {} hit, {} missed, {} not cacheable, {} \
             self-checked, {} evicted, {} loads uncached (checked inference); {} cached",
            after.hits - before.hits,
            after.misses - before.misses,
            after.uncacheable - before.uncacheable,
            after.self_checks - before.self_checks,
            after.evictions - before.evictions,
            after.bypassed - before.bypassed,
            after.entries,
        ),
        Line::PreparingInputs { count, ceiling } => format!(
            "run: preparing inputs for {} (up to {ceiling} at once)",
            plural(count, "program"),
        ),
        Line::InputsPrepared { done, total } => {
            format!("run: prepared inputs for {done} of {total}")
        }
        Line::BaselinesQueued { queued, ceiling } => format!(
            "run: {} to run live, up to {ceiling} at once",
            plural(queued, "baseline"),
        ),
        Line::BaselineRow {
            position,
            count,
            id,
            class,
            stored,
        } => format!(
            "run: baseline of program {} of {count}, `{id}`: {}{}",
            position + 1,
            class.unwrap_or("no class"),
            if stored { ", stored" } else { "" },
        ),
        Line::MutationRow {
            position,
            count,
            id,
            status,
        } => format!(
            "run: mutation {} of {count}, `{id}`: {}",
            position + 1,
            status.unwrap_or("no status"),
        ),
        Line::AheadSoFar(stats) => format!(
            "run: ahead so far: {} admitted (at most {} at once), {} adopted, {} cancelled past \
             a kill; held back {} for a call's job, {} by the runs budget, {} by the ceiling, {} \
             by the memory",
            plural(usize::try_from(stats.admitted).unwrap_or(usize::MAX), "job"),
            stats.most,
            plural(usize::try_from(stats.adopted).unwrap_or(usize::MAX), "run"),
            plural(
                usize::try_from(stats.cancelled).unwrap_or(usize::MAX),
                "job"
            ),
            stats.call_first,
            stats.budget,
            stats.ceiling,
            stats.memory,
        ),
        Line::CoverageStarts {
            tier_two: true,
            programs,
        } => format!(
            "coverage: tier 1 and condition flips on {}",
            plural(programs, "program"),
        ),
        Line::CoverageStarts {
            tier_two: false,
            programs,
        } => format!("coverage: tier 1 on {}", plural(programs, "program")),
        Line::CoveragePreparingFlips { obligations } => format!(
            "coverage: spelling and judging {} in-scope",
            plural(obligations, "condition flip"),
        ),
        Line::CoverageFlipsResolving { count } => format!(
            "coverage: resolving {}",
            plural(count, "admitted condition flip"),
        ),
        Line::CoverageFlipsStart {
            to_run,
            unreached,
            refused,
        } => format!(
            "coverage: searching {} ({unreached} unreached, {refused} refused)",
            plural(to_run, "condition flip"),
        ),
        Line::CoverageFlipRow {
            position,
            count,
            id,
            status,
        } => format!(
            "coverage: flip {} of {count}, `{id}`: {}",
            position + 1,
            status.unwrap_or("no status"),
        ),
        Line::PruneRunFull => "prune: run --full of the mutation list".to_owned(),
        Line::PruneQueryFull => "prune: query --full of the patterns".to_owned(),
        Line::PruneRunFirstKill => {
            "prune: run of the mutation list (the first-kill search)".to_owned()
        }
        Line::PruneQueryFirstHit => {
            "prune: query of the patterns (each walk to its first hit)".to_owned()
        }
        Line::PruneCoverage => "prune: coverage of the corpus".to_owned(),
        Line::PruneCell {
            family,
            id,
            listed,
            case,
            discharges,
            cached,
        } => format!(
            "prune: {family} `{id}`{} on `{case}`: {}{}",
            listed.map_or_else(String::new, |listed| format!(" under `{listed}`")),
            match discharges {
                Some(true) => "discharges",
                Some(false) => "does not discharge",
                None => "unknown",
            },
            match cached {
                Some(true) => " (cached)",
                Some(false) => "",
                None => " (asked for another projection)",
            }
        ),
        Line::AdmitCoverage { cases, candidates } => format!(
            "admit: the tier-1 coverage of the corpus's {} and {}",
            plural(cases, "case"),
            plural(candidates, "candidate"),
        ),
        Line::AdmitCompare { candidates } => format!(
            "admit: compare's run of the flow's implementations on {}",
            plural(candidates, "candidate")
        ),
        Line::AdmitCorpusKills { cases } => format!(
            "admit: the corpus's kill search of the list (no --lock), on {}",
            plural(cases, "case")
        ),
        Line::AdmitCandidate { place, count, id } => format!(
            "admit: candidate {} of {count}, `{id}`: its cells of the list's mutations",
            place + 1,
        ),
        Line::CompareStarts {
            implementations,
            programs,
            fill: true,
        } => format!(
            "compare --fill: {} on {}",
            plural(implementations, "implementation"),
            plural(programs, "program"),
        ),
        Line::CompareStarts {
            implementations,
            programs,
            fill: false,
        } => format!(
            "compare: {} on {}",
            plural(implementations, "implementation"),
            plural(programs, "program"),
        ),
        Line::CompareAdmitting => "compare: admitting the specification".to_owned(),
        Line::ComparePreparingBaselineRunner => {
            "compare: preparing the baseline runner".to_owned()
        }
        Line::CompareQueued { queued, ceiling } => format!(
            "compare: {} queued, up to {ceiling} at once",
            plural(queued, "run"),
        ),
        Line::QueryStarts {
            patterns,
            programs,
            full: true,
        } => format!(
            "query --full: {} on {}",
            plural(patterns, "pattern"),
            plural(programs, "program"),
        ),
        Line::QueryStarts {
            patterns,
            programs,
            full: false,
        } => format!(
            "query: {} on {}",
            plural(patterns, "pattern"),
            plural(programs, "program"),
        ),
        Line::QueryProgress { done, total } => {
            format!("query: {done} of {total} done")
        }
    };
    sink(&text);
}

/// Whether `KINK_FLOW_PROGRESS` is set to anything but empty or `0`: stderr progress lines
/// without `--progress`.
fn progress_enabled() -> bool {
    std::env::var_os("KINK_FLOW_PROGRESS").is_some_and(|v| !v.is_empty() && v != "0")
}

/// `work` given `sink`; without one, given a sink that prints to stderr where
/// `KINK_FLOW_PROGRESS` is set (to anything but empty or `0`), or no sink. It gives back only
/// what `work` returned, so the variable decides which lines print and nothing else.
pub(crate) fn with_env_sink<R>(sink: Sink<'_>, work: impl FnOnce(Sink<'_>) -> R) -> R {
    match sink {
        Some(sink) => work(Some(sink)),
        None if progress_enabled() => {
            work(Some(&|text: &str| eprintln!("kink-flow progress: {text}")))
        }
        None => work(None),
    }
}

/// `work` (a live definition baseline of program `id`), with a line on stderr when it starts and
/// when it ends with its wall time where `KINK_FLOW_PROGRESS` is set (to anything but empty or
/// `0`), so a run that never ends names the program it is on.
pub fn timed_baseline<R>(id: &str, work: impl FnOnce() -> R) -> R {
    if !progress_enabled() {
        return work();
    }
    eprintln!("kink-flow progress: baseline {id} start");
    let started = std::time::Instant::now();
    let result = work();
    eprintln!(
        "kink-flow progress: baseline {id} end after {} ms",
        started.elapsed().as_millis()
    );
    result
}
