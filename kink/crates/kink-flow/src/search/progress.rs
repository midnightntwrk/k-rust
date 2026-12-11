//! `run --progress`'s lines of a mutation's slices and of the run's rate (README "run",
//! `--progress`): one line per finished slice of a live call (`Search::full_slices`,
//! `Search::kill_slices`) with the programs per minute over the last ten minutes and an
//! estimate for the mutation, a heartbeat at least every minute while a slice runs, and one line
//! per mutation with the mutations per hour and an estimate for the run.
//!
//! These lines read the clock, so unlike the run's other lines they are not functions of the
//! corpus and the cache; nothing reads them, and no row, record, document or lock depends on
//! them.
//!
//! Presentation (`src/evaluation/modules.rs`), like `crate::progress`: editing this file keeps the
//! evaluation identity. What its code computes reaches the search only through what its visible
//! items give back: [`Progress`]'s methods give back nothing but a [`Beat`], whose text no code
//! outside this module can read, and [`with_heartbeat`] gives back only what its `work` returned
//! (it is generic in that result), running `work` once on the calling thread; the heartbeat runs
//! on a thread of its own that only prints. [`Progress`]'s state is private to this module, and
//! the search decides no slice from it or from [`HEARTBEAT`].

use std::collections::VecDeque;
use std::sync::mpsc::{RecvTimeoutError, channel};
use std::time::{Duration, Instant};

/// The most time between two lines while a slice runs: its heartbeat.
pub(super) const HEARTBEAT: Duration = Duration::from_secs(60);

/// How far back the programs-per-minute rate of a slice's line looks.
const WINDOW: Duration = Duration::from_secs(600);

/// What a progress line is printed through.
type Line<'a> = &'a (dyn Fn(&str) + Sync);

/// Where `run --progress` prints, and what its slice and rate lines read.
#[derive(Default)]
pub(super) struct Progress<'a> {
    /// The command's progress, `None` without `--progress`.
    line: Option<Line<'a>>,
    /// Whether the search is `coverage`'s condition flips (false: `run`'s mutations).
    flips: bool,
    /// The mutation now searched: its place (from 1), how many the run selected, and its id.
    turn: Option<(usize, usize, String)>,
    /// Each slice of the run that ended within [`WINDOW`]: when it started, when it ended and
    /// how many programs the mutant ran in it.
    finished: VecDeque<(Instant, Instant, usize)>,
    /// When the slice now running started.
    slice_start: Option<Instant>,
    /// When the run's first mutation started.
    started: Option<Instant>,
    /// Whether the one-time hint about long secondary projection scans has been printed.
    projection_hinted: bool,
}

/// What a heartbeat prints while a slice runs ([`with_heartbeat`]): its line, and the number of
/// the slice's programs, of which each beat says how many finished. Opaque outside this module.
pub(super) struct Beat<'a>(Option<(Line<'a>, String, usize)>);

impl<'a> Progress<'a> {
    /// The progress of a run that prints to `line`, or nothing with `None`.
    pub(super) fn new(line: Option<Line<'a>>) -> Self {
        Self {
            line,
            ..Self::default()
        }
    }

    /// The progress of `coverage`'s condition-flip search that prints to `line`, or nothing with
    /// `None`.
    pub(super) fn for_flips(line: Option<Line<'a>>) -> Self {
        Self {
            line,
            flips: true,
            ..Self::default()
        }
    }

    /// The mutation at `position` (from 0) of `count` starts being searched.
    pub(super) fn start_mutation(&mut self, position: usize, count: usize, id: &str) {
        self.started.get_or_insert_with(Instant::now);
        self.turn = Some((position + 1, count, id.to_owned()));
    }

    /// The lines' start: ``run: mutation i of N, `id` `` (or ``coverage: flip i of N, `id` ``).
    fn prefix(&self) -> Option<(Line<'a>, String)> {
        let line = self.line?;
        let (place, count, id) = self.turn.as_ref()?;
        let text = if self.flips {
            format!("coverage: flip {place} of {count}, `{id}`")
        } else {
            format!("run: mutation {place} of {count}, `{id}`")
        };
        Some((line, text))
    }

    /// A slice of the mutation's live call starts; what its heartbeat prints, with `done` of
    /// `total` programs of the call run and `running` in the slice.
    pub(super) fn slice_started(&mut self, done: usize, total: usize, running: usize) -> Beat<'a> {
        self.slice_start = Some(Instant::now());
        Beat(self.prefix().map(|(line, prefix)| {
            (
                line,
                format!("{prefix}: {done} of {total} programs done, {running} running"),
                running,
            )
        }))
    }

    /// Slice `slice` (from 1) of `slices` of the mutation's live call finished, the mutant having
    /// run `live` programs in it and `done` of the call's `total` so far; `last` when the call
    /// runs no slice after it (it killed, or ran every program), whose estimate is then `0s`.
    ///
    /// The rate is the programs of the slices that ended within the last [`WINDOW`] over the
    /// time since the earliest of them started, so a slice longer than the window counts at its
    /// own pace.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn slice_done(
        &mut self,
        slice: usize,
        slices: usize,
        done: usize,
        total: usize,
        live: usize,
        last: bool,
        more_projections: bool,
    ) {
        let now = Instant::now();
        let start = self.slice_start.take().unwrap_or(now);
        self.finished.push_back((start, now, live));
        while self
            .finished
            .front()
            .is_some_and(|(_, end, _)| now.duration_since(*end) > WINDOW)
        {
            self.finished.pop_front();
        }
        let Some((line, prefix)) = self.prefix() else {
            return;
        };
        let rate = self.rolling_rate(now);
        let unit = if self.flips { "flip" } else { "mutation" };
        if last && more_projections {
            line(&format!(
                "{prefix}: slice {slice} of {slices} ({done} of {total} programs), {live} live \
                 this slice, {rate:.1} programs/min over the last 10 min (primary killed; \
                 checking listed projections next)"
            ));
            return;
        }
        let left = if last { 0 } else { total.saturating_sub(done) };
        #[allow(clippy::cast_precision_loss)]
        let eta = estimate(left as f64, rate / 60.0);
        line(&format!(
            "{prefix}: slice {slice} of {slices} ({done} of {total} programs), {live} live this \
             slice, {rate:.1} programs/min over the last 10 min, ETA for this {unit} {eta}"
        ));
    }

    /// A slice of the mutation's secondary-projection search starts; what its heartbeat prints.
    pub(super) fn projection_slice_started(
        &mut self,
        projections: &[String],
        done: usize,
        total: usize,
        running: usize,
    ) -> Beat<'a> {
        self.slice_start = Some(Instant::now());
        let names = projections.join(", ");
        Beat(self.prefix().map(|(line, prefix)| {
            (
                line,
                format!(
                    "{prefix}: projections [{names}]: {done} of {total} programs done, {running} \
                     running"
                ),
                running,
            )
        }))
    }

    /// Slice `slice` (from 1) of the mutation's secondary-projection search finished.
    pub(super) fn projection_slice_done(
        &mut self,
        projections: &[String],
        slice: usize,
        done: usize,
        total: usize,
        live: usize,
        last: bool,
    ) {
        let now = Instant::now();
        let start = self.slice_start.take().unwrap_or(now);
        self.finished.push_back((start, now, live));
        while self
            .finished
            .front()
            .is_some_and(|(_, end, _)| now.duration_since(*end) > WINDOW)
        {
            self.finished.pop_front();
        }
        let Some((line, prefix)) = self.prefix() else {
            return;
        };
        let rate = self.rolling_rate(now);
        let left = if last { 0 } else { total.saturating_sub(done) };
        #[allow(clippy::cast_precision_loss)]
        let eta = estimate(left as f64, rate / 60.0);
        let names = projections.join(", ");
        line(&format!(
            "{prefix}: projections [{names}] slice {slice} ({done} of {total} programs), {live} \
             live this slice, {rate:.1} programs/min over the last 10 min, ETA for projections \
             {eta}"
        ));
    }

    /// One-time hint when a secondary projection scans many programs after a primary kill without
    /// an explicit `[run] projections` list.
    pub(super) fn projection_scan_hint(&mut self, projections: &[String], scanned: usize) {
        if self.projection_hinted {
            return;
        }
        let Some(line) = self.line else {
            return;
        };
        self.projection_hinted = true;
        let names = projections.join(", ");
        line(&format!(
            "hint: secondary projection(s) [{names}] scanned {scanned} programs after a primary \
             kill; set `run = false` on [[projection]] (or list primary projections in `[run] \
             projections`) to skip them during `run` while keeping them in `compare`"
        ));
    }

    fn rolling_rate(&self, now: Instant) -> f64 {
        let since = self
            .finished
            .iter()
            .map(|(start, ..)| *start)
            .min()
            .unwrap_or(now);
        let span = now.duration_since(since).as_secs_f64() / 60.0;
        let programs = self.finished.iter().map(|(.., live)| live).sum::<usize>();
        #[allow(clippy::cast_precision_loss)]
        if span > 0.0 {
            programs as f64 / span
        } else {
            0.0
        }
    }

    /// A line per mutant run of a slice's `recording` that made more than one request
    /// (kink-campaign `RunRecording::requests`, A2): its program, its requests, the run's wall
    /// time and its last request's. Printed under `--progress`, and on stderr under
    /// `KINK_FLOW_PROGRESS` ([`crate::progress::with_env_sink`]) without it.
    pub(super) fn chains(&self, recording: &kink_campaign::CallRecording) {
        crate::progress::with_env_sink(self.line, |line| {
            let Some(line) = line else {
                return;
            };
            let prefix = self
                .turn
                .as_ref()
                .map_or_else(String::new, |(place, count, id)| {
                    if self.flips {
                        format!("coverage: flip {place} of {count}, `{id}`: ")
                    } else {
                        format!("run: mutation {place} of {count}, `{id}`: ")
                    }
                });
            for run in recording.mutants.iter().flat_map(|(_, runs)| runs) {
                if run.requests > 1 {
                    line(&format!(
                        "{prefix}program `{}`: {} requests in {:.1}s, the last {:.1}s",
                        run.test_id,
                        run.requests,
                        run.wall.as_secs_f64(),
                        run.last_request.as_secs_f64()
                    ));
                }
            }
        });
    }

    /// The mutation's row is decided, `done` of the run's `count`: the run-wide rate.
    pub(super) fn mutation_done(&self, done: usize, count: usize) {
        let Some(line) = self.line else {
            return;
        };
        let hours = self
            .started
            .map_or(0.0, |at| at.elapsed().as_secs_f64() / 3600.0);
        #[allow(clippy::cast_precision_loss)]
        let rate = if hours > 0.0 {
            done as f64 / hours
        } else {
            0.0
        };
        #[allow(clippy::cast_precision_loss)]
        let eta = estimate(count.saturating_sub(done) as f64, rate / 3600.0);
        if self.flips {
            line(&format!(
                "coverage: {done} of {count} flips, {rate:.1}/h, ETA {eta}"
            ));
        } else {
            line(&format!(
                "run: {done} of {count} mutations, {rate:.1}/h, ETA {eta}"
            ));
        }
    }
}

/// The time `left` units take at `per_second` units a second: `0s` when nothing is left,
/// `unknown` at no rate.
fn estimate(left: f64, per_second: f64) -> String {
    if left <= 0.0 {
        return "0s".to_owned();
    }
    if per_second <= 0.0 || !per_second.is_finite() {
        return "unknown".to_owned();
    }
    let seconds = (left / per_second).round();
    if !seconds.is_finite() || seconds > 1e9 {
        return "unknown".to_owned();
    }
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
    let seconds = seconds as u64;
    span(seconds)
}

/// `seconds` read as a span: `42s`, `2m 05s`, `2h 01m`.
fn span(seconds: u64) -> String {
    match seconds {
        0..60 => format!("{seconds}s"),
        60..3600 => format!("{}m {:02}s", seconds / 60, seconds % 60),
        _ => format!("{}h {:02}m", seconds / 3600, seconds % 3600 / 60),
    }
}

/// `work`, with `beat`'s line printed every [`HEARTBEAT`] while it runs, so a long slice is
/// never silent for more than that; without a beat, `work` alone. `finished` is the caller's
/// count of programs its pool finished (`calls::programs_finished`), read when the slice starts
/// and at each beat: the difference is the slice's.
pub(super) fn with_heartbeat<R>(
    beat: Beat<'_>,
    finished: fn() -> usize,
    work: impl FnOnce() -> R,
) -> R {
    let Some((line, text, running)) = beat.0 else {
        return work();
    };
    let (base, started) = (finished(), Instant::now());
    with_heartbeat_of(
        Some(line),
        &|| {
            beat_text(
                &text,
                finished().saturating_sub(base),
                running,
                started.elapsed(),
            )
        },
        work,
    )
}

/// A heartbeat's line: the slice's opening `text`, and how long it has run; with `--jobs`, whose
/// pool counts each program it finishes (`calls::program_finished`), how many of its `running`
/// programs finished (with one job at a time the call runs its programs on the calling thread
/// and counts none, so the line says only how long). The count is the process's, so it also
/// counts a lead made ahead that finished meanwhile; it is at most `running` as printed.
fn beat_text(text: &str, finished: usize, running: usize, elapsed: Duration) -> String {
    let elapsed = span(elapsed.as_secs());
    if finished == 0 {
        format!("{text}; this slice {elapsed} in")
    } else {
        format!(
            "{text}; this slice {elapsed} in, {} of {running} finished",
            finished.min(running)
        )
    }
}

/// `run --jobs --progress`'s line as a job of the baseline pool ends: `done` of the pool's
/// `count` jobs ended, `stored` of them with their record written, the program's id, how long
/// its job took, how long the pool has run, its rate per hour and the time the jobs left take at
/// that rate (``run: baseline 3 of 71 done (3 stored), `t2` in 4m 10s, 25m 02s elapsed,
/// 7.2/h, ETA 9h 05m``). Without a line, nothing.
pub(crate) fn baseline_done(
    line: Option<Line<'_>>,
    done: usize,
    count: usize,
    stored: usize,
    id: &str,
    job: Duration,
    elapsed: Duration,
) {
    let Some(line) = line else {
        return;
    };
    let seconds = elapsed.as_secs_f64();
    #[allow(clippy::cast_precision_loss)]
    let per_second = if seconds > 0.0 {
        done as f64 / seconds
    } else {
        0.0
    };
    #[allow(clippy::cast_precision_loss)]
    let eta = estimate(count.saturating_sub(done) as f64, per_second);
    line(&format!(
        "run: baseline {done} of {count} done ({stored} stored), `{id}` in {}, {} elapsed, \
         {:.1}/h, ETA {eta}",
        span(job.as_secs()),
        span(elapsed.as_secs()),
        per_second * 3600.0,
    ));
}

/// `work`, the parallel input-preparation pool, with its heartbeat printed to `line` every
/// [`HEARTBEAT`] while it runs: of its `count` programs, how many are prepared and how many are
/// in flight, read from `counts` (begun, ended) at each beat, and how long since `started`.
pub(crate) fn with_preparing_heartbeat<R>(
    line: Option<Line<'_>>,
    count: usize,
    started: Instant,
    counts: &(dyn Fn() -> (usize, usize) + Sync),
    work: impl FnOnce() -> R,
) -> R {
    let text = || {
        let (begun, done) = counts();
        format!(
            "run: {done} of {count} inputs prepared, {} running, {} elapsed",
            begun.saturating_sub(done),
            span(started.elapsed().as_secs()),
        )
    };
    with_heartbeat_of(line, &text, work)
}

/// `work`, the baseline pool's jobs, with its heartbeat printed to `line` every [`HEARTBEAT`]
/// while it runs: of its `count` jobs, how many ended and were stored and how many run, read
/// from `counts` (begun, ended, stored) at each beat, and how long since `started`. Without a
/// line, `work` alone.
pub(crate) fn with_baseline_heartbeat<R>(
    line: Option<Line<'_>>,
    count: usize,
    started: Instant,
    counts: &(dyn Fn() -> (usize, usize, usize) + Sync),
    work: impl FnOnce() -> R,
) -> R {
    let text = || {
        let (begun, done, stored) = counts();
        format!(
            "run: {done} of {count} baselines done ({stored} stored), {} running, {} elapsed",
            begun.saturating_sub(done),
            span(started.elapsed().as_secs()),
        )
    };
    with_heartbeat_of(line, &text, work)
}

/// `compare --progress`'s line as each program finishes judging (or filling): `done` of `count`
/// programs done, the program's id, rate per hour, and estimated time remaining
/// (``compare 3 of 20 done, `t3`, 120.0/h, ETA 8m 30s``). Without a line, nothing.
pub(crate) fn compare_done(
    line: Option<Line<'_>>,
    done: usize,
    count: usize,
    id: &str,
    elapsed: Duration,
) {
    let Some(line) = line else {
        return;
    };
    let seconds = elapsed.as_secs_f64();
    #[allow(clippy::cast_precision_loss)]
    let per_second = if seconds > 0.0 {
        done as f64 / seconds
    } else {
        0.0
    };
    #[allow(clippy::cast_precision_loss)]
    let eta = estimate(count.saturating_sub(done) as f64, per_second);
    line(&format!(
        "compare {done} of {count} done, `{id}`, {:.1}/h, ETA {eta}",
        per_second * 3600.0,
    ));
}

/// `work`, the `compare --jobs` judging (or filling) pass, with a heartbeat printed to `line`
/// every [`HEARTBEAT`] while queued runs execute in the background so a slow early row never
/// leaves stderr silent: `counts` returns `(in_flight, finished)`. Without a line, `work` alone.
pub(crate) fn with_compare_heartbeat<R>(
    line: Option<Line<'_>>,
    queued: usize,
    started: Instant,
    counts: &(dyn Fn() -> (usize, usize) + Sync),
    work: impl FnOnce() -> R,
) -> R {
    let text = || {
        let (running, finished) = counts();
        let done = finished.min(queued);
        format!(
            "compare: {done} of {queued} queued runs done, {running} running, {} elapsed",
            span(started.elapsed().as_secs()),
        )
    };
    with_heartbeat_of(line, &text, work)
}

/// `work`, with the line `text` gives at each beat printed to `line` every [`HEARTBEAT`] while
/// it runs; without a line, `work` alone. `text` is asked at each beat, so it may read counts
/// the work moves.
fn with_heartbeat_of<R>(
    line: Option<Line<'_>>,
    text: &(dyn Fn() -> String + Sync),
    work: impl FnOnce() -> R,
) -> R {
    let Some(line) = line else {
        return work();
    };
    let (stop, stopped) = channel::<()>();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            while let Err(RecvTimeoutError::Timeout) = stopped.recv_timeout(HEARTBEAT) {
                line(&text());
            }
        });
        // However `work` ends, a panic included, `stop` is dropped and the heartbeat ends.
        let result = work();
        drop(stop);
        result
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_beat_says_how_long_its_slice_ran_and_how_many_finished() {
        let text = "run: mutation 1 of 1, `m`: 0 of 40 programs done, 32 running";
        assert_eq!(
            beat_text(text, 0, 32, Duration::from_secs(125)),
            format!("{text}; this slice 2m 05s in")
        );
        assert_eq!(
            beat_text(text, 7, 32, Duration::from_secs(61)),
            format!("{text}; this slice 1m 01s in, 7 of 32 finished")
        );
        assert_eq!(
            beat_text(text, 40, 32, Duration::from_secs(61)),
            format!("{text}; this slice 1m 01s in, 32 of 32 finished")
        );
    }

    #[test]
    fn estimates_read_as_spans() {
        assert_eq!(estimate(0.0, 1.0), "0s");
        assert_eq!(estimate(5.0, 0.0), "unknown");
        assert_eq!(estimate(30.0, 1.0), "30s");
        assert_eq!(estimate(125.0, 1.0), "2m 05s");
        assert_eq!(estimate(7260.0, 1.0), "2h 01m");
    }

    #[test]
    fn a_finished_slice_prints_its_line_and_the_heartbeat_its_text() {
        let lines = std::sync::Mutex::new(Vec::<String>::new());
        let print = |line: &str| lines.lock().unwrap().push(line.to_owned());
        let mut progress = Progress::new(Some(&print));
        progress.start_mutation(1, 4, "m");
        let beat = progress.slice_started(0, 40, 32);
        assert_eq!(
            beat.0.as_ref().map(|(_, text, _)| text.as_str()),
            Some("run: mutation 2 of 4, `m`: 0 of 40 programs done, 32 running")
        );
        assert_eq!(with_heartbeat(beat, || 0, || 7), 7);
        progress.slice_done(1, 2, 32, 40, 32, false, false);
        progress.mutation_done(2, 4);
        let lines = lines.lock().unwrap().clone();
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(
            lines[0].starts_with(
                "run: mutation 2 of 4, `m`: slice 1 of 2 (32 of 40 programs), 32 live this \
                 slice, "
            ) && lines[0].contains(" programs/min over the last 10 min, ETA for this mutation "),
            "{lines:?}"
        );
        assert!(lines[1].starts_with("run: 2 of 4 mutations, "), "{lines:?}");
        assert!(lines[1].contains("/h, ETA "), "{lines:?}");
    }

    #[test]
    fn projection_progress_and_one_time_hint_format_cleanly() {
        let lines = std::sync::Mutex::new(Vec::<String>::new());
        let print = |line: &str| lines.lock().unwrap().push(line.to_owned());
        let mut progress = Progress::new(Some(&print));
        progress.start_mutation(0, 2, "m1");
        let _ = progress.slice_started(0, 10, 1);
        progress.slice_done(1, 1, 1, 10, 1, true, true);
        let pending = vec!["sec".to_owned()];
        let beat = progress.projection_slice_started(&pending, 0, 20, 4);
        assert_eq!(
            beat.0.as_ref().map(|(_, text, _)| text.as_str()),
            Some("run: mutation 1 of 2, `m1`: projections [sec]: 0 of 20 programs done, 4 running")
        );
        progress.projection_slice_done(&pending, 1, 4, 20, 4, false);
        progress.projection_scan_hint(&pending, 16);
        progress.projection_scan_hint(&pending, 32);
        let lines = lines.lock().unwrap().clone();
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert!(
            lines[0].contains("(primary killed; checking listed projections next)")
                && !lines[0].contains("ETA for this mutation 0s"),
            "{lines:?}"
        );
        assert!(
            lines[1].contains("projections [sec] slice 1 (4 of 20 programs)"),
            "{lines:?}"
        );
        assert!(
            lines[2].starts_with("hint: secondary projection(s) [sec] scanned 16 programs"),
            "{lines:?}"
        );
    }
}
