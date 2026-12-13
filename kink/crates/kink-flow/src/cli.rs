//! The `kink-flow` command line. Every command prints one JSON document on stdout, or with
//! `--output verdicts` (`coverage`, `run` and `report`) its deterministic rendering
//! ([`crate::verdicts`]), or with `coverage --output text` a summary for a reader
//! ([`crate::coverage::text`]; `compare`'s and `prune`'s, [`crate::prune::text_rendering`]).
//!
//! Exit status: what the caller does next, one of four: [`EXIT_YES`] when the
//! command answered its question (rely on the answer), [`EXIT_NO`] when the answer is a finding
//! (act on it), [`EXIT_UNASKED`] when the question could not be asked (fix the input or the
//! command: a usage error on stderr, or a refusal the document names), and [`EXIT_UNANSWERED`]
//! when the command ran and has no answer (retry with more budget or another approach). A
//! command that answers for several parts (programs, mutations, (pattern, program) pairs) exits
//! with the [`exit_join`] of the parts' statuses. Each verb's statuses are its function's
//! (`check_with`, `coverage`, `run`, `report`, `query`, `fuzz`).
//!
//! A mutation list (`MUTATIONS` below) is a `MUTATIONS.toml` file or a mutations directory of
//! `<topic>.toml` files ([`MutationList::read`]).
//!
//! The command layer is a library both front ends use: kink-flow's own command line, and the krs
//! front end, which binds a KRS corpus's manifest to the K it emits
//! ([`crate::manifest::ManifestFile::bind`]). [`FlowCommand::parse`] reads a verb's options
//! exactly as `kink-flow <verb>` does, the corpus's files given by the front end
//! ([`CommandFiles`]: kink-flow's operands, or the front end's layout); [`dispatch`] runs the
//! command on the large stack kink's definitions need. A [`FrontEnd`] adds how next steps spell
//! the front end's commands ([`CommandSpelling`]), the mutations it refused before the engine
//! ([`FrontEnd::refused`]), an annotation of the document ([`FrontEnd::annotate`]), and the
//! mutations it derives from the definition's source for `coverage` ([`FrontEnd::derived`]).
//! kink-flow itself runs every command with [`FrontEnd::default`].

use crate::{
    admit::FlowAdmission,
    check::{CorpusCoverage, Finding, MutationCheck, check_mutations, corpus_coverage},
    coverage::{CoverageOptions, Tier},
    flips::Derived,
    fuzz::{FuzzJob, FuzzOptions, TemplateList},
    manifest::{FlowManifest, ManifestError},
    memo::MemoUse,
    mutation::{InvalidMutation, MutationList},
    pattern::PatternList,
    query::{QueryOptions, pattern_list_refused},
    report::{ReportOptions, render_owned},
    results::cache_directory,
    search::{Candidates, RunMode, RunOptions, TryKiller, mutation_list_refused},
};
use kink_campaign::ScheduleMode;
use kink_corpus::cli::DEFINITION_STACK_BYTES;
use kink_native::execution::SolverProfile;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::{IsTerminal, Write},
    path::{Path, PathBuf},
};

/// The command answered its question: rely on the answer.
pub const EXIT_YES: u8 = 0;
/// The answer is a finding: act on it (a `--verify` mismatch, a fact `check` finds that makes a
/// verdict impossible, an expectation or a claim the baseline does not meet).
pub const EXIT_NO: u8 = 1;
/// The question could not be asked: fix the input or the command (a usage error, a refused
/// manifest, specification, program, list, mutation, pattern or template, a failed run or write).
pub const EXIT_UNASKED: u8 = 2;
/// No answer: retry with more budget or another approach (a timeout, an unknown).
pub const EXIT_UNANSWERED: u8 = 3;

/// The usage line, as a literal so that [`USAGE`] and [`HELP`] share it.
macro_rules! usage_line {
    () => {
        "usage: kink-flow --version | kink-flow check FLOW.toml [FLOW.toml]... [--mutations \
         MUTATIONS] [--cache DIR] | kink-flow \
         coverage FLOW.toml [--tier 1|2] [--depth N] [--parser-productions] [--deny-assumed] [--verify] [--lock FILE [--locked]] \
         [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] [--progress] [--cache DIR] \
         [--output json|text|verdicts] | kink-flow run \
         FLOW.toml MUTATIONS [--only ID]... [--try SPEC]... [--verify] \
         [--full [--program ID]... [--programs-from SUMMARY] [--poll-floor corpus|N]] [--lock FILE [--locked]] [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] \
         [--no-memo] [--prune on|off] [--progress] [--cache DIR] [--output json|verdicts] | kink-flow run \
         FLOW.toml [MUTATIONS] --baselines-only [--lock FILE [--locked]] [--jobs N|auto \
         [--memory-reserve GIB]] [--no-memo] [--progress] [--cache DIR] | kink-flow run \
         FLOW.toml MUTATIONS --from DOCUMENT... --lock FILE [--locked] [--cache DIR] | kink-flow report \
         FLOW.toml [--cache DIR] [--output json|verdicts] | kink-flow query FLOW.toml [PATTERNS.toml] \
         [--only ID]... [--verify] [--full] [--lock FILE [--locked]] [--no-explain] \
         [--jobs N|auto [--memory-reserve GIB]] [--progress] [--cache DIR] | kink-flow fuzz FLOW.toml \
         TEMPLATES.toml --template ID (--kill MUTATION --mutations MUTATIONS \
         | --matched RULE | --fired RULE | --refuted RULE | --cover ITEM | --pattern ID \
         [--patterns PATTERNS.toml]) [--cases N | --work W] [--seed S] [--max-work N] [--time-limit-ms T] \
         [--stack-stops N] [--open-stops N] [--assume-joined NAME]... [--one-path] [--cache DIR] \
         [--no-confirm] [--no-filter]; MUTATIONS is a MUTATIONS.toml or a directory of \
         <topic>.toml files; PATTERNS.toml replaces the patterns FLOW.toml declares \
         ([[patterns]]) | kink-flow compare FLOW.toml [--only NAME]... [--program ID]... \
         [--programs-from FILE] [--lock FILE [--locked]] [--jobs N|auto [--memory-reserve GIB]] \
         [--progress] [--cache DIR] [--explain [--mutations MUTATIONS]] \
         [--output json|text|verdicts] | kink-flow compare FLOW.toml \
         --summary DOCUMENT [--output json|text] | kink-flow compare FLOW.toml --fill [--only \
         NAME]... [--program ID]... [--programs-from FILE] [--jobs N|auto [--memory-reserve GIB]] \
         [--progress] [--cache DIR] [--output json|text] | \
         kink-flow prune FLOW.toml \
         (MUTATIONS [PATTERNS.toml] | [FLOW.toml]...) [--full] [--lock FILE] \
         [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] [--progress] [--cache DIR] \
         [--output json|text] | kink-flow admit FLOW.toml FILE... [--found-by TEXT] \
         [--reason TEXT] [--cache DIR] [--mutations MUTATIONS [--lock FILE] [--only ID]...] \
         [--compare] [--progress] | kink-flow accept FLOW.toml --projection NAME [--only \
         CASE]... [--cache DIR] [--output json|text] | kink-flow gc FLOW.toml [FLOW.toml]... \
         [--cache DIR] [--dry-run] [--older-than DAYS] [--all] [--output json|text]; --help (or \
         -h), anywhere, prints the loop, the mutation format and the exit statuses"
    };
}

/// The usage line of every command, the first line `kink-flow --help` prints; a usage error
/// prints its verb's ([`Verb::synopsis`]).
pub const USAGE: &str = usage_line!();

/// What `kink-flow --help` (or `-h`) prints on stdout when the command line names no verb: the
/// usage line, then the loop, the mutation format and the exit statuses in one screen, for a
/// caller starting cold. After a verb, anywhere on the command line, it prints the verb's help
/// ([`verb_help`]).
pub const HELP: &str = concat!(
    usage_line!(),
    "

The loop:
  1. write programs in FLOW.toml; kink-flow coverage FLOW.toml --output text until nothing is
     open: every rule in scope fires, and every requirement of its condition is covered
  2. write mutations (MUTATIONS.toml, or one <topic>.toml per topic in a directory);
     kink-flow check FLOW.toml --mutations MUTATIONS until it exits 0
  3. kink-flow run FLOW.toml MUTATIONS: it reports the survivors, mutations no program kills,
     and exits 1 while one is unaccounted
  4. for each survivor, write a program that kills it; or argue that no program can and
     drop the mutation, or keep it with the argument in its misunderstanding and
     expect = \"survive\" (run fails if a program kills it); or, where the corpus should
     kill it and cannot yet, waive it in FLOW.toml ([[waiver]] check = \"mutation\",
     mutation, cites, reason; it lapses once killed); run again (cached outcomes are not
     re-run)
  5. kink-flow prune FLOW.toml MUTATIONS --output text: which programs are redundant, each
     killing, hitting and covering only what others also do, and one set removable together

A mutation (MUTATIONS.toml):
  [[mutation]]
  id = \"add-becomes-sub\"
  misunderstanding = \"addition evaluates as subtraction\"   # required: the mistake it writes down
  expect = \"kill\"                   # optional, \"kill\" or \"survive\": run fails when unmet
    [[mutation.edit]]               # one or more, applied together
    rule = \"add\"                    # a rule label, or a unique suffix of its components
                                    # (or production = \"mul\": a grammar edit of mul's
                                    # syntax declaration, which run's default search judges)
    find = \"I1 +Int I2\"             # exact text, exactly once in that rule
    replace = \"I1 -Int I2\"          # its replacement
    # or, in place of find and replace: delete = true, which removes the rule
  [[mutation]]                      # or, with no edit: the default grammar operator set,
  id = \"grammar\"                  # one mutation per generated grammar patch
  grammar = \"default\"             # or { forms = [\"alternative-without-terminal\", ...] }
  An edit of emitted K (krs emit-k's definition.k) is anchored by rule, never by line =:
  its lines move with every emission.

Exit status:
  0  the command answered its question: rely on the answer
  1  the answer is a finding: act on it
  2  the question could not be asked: fix the input or the command
  3  the command ran and has no answer: retry with more budget or another approach

`kink-flow VERB --help` lists the verb's options.
Reference: kink/crates/kink-flow/README.md; guide: kink/README.md, \"Using kink-flow\"
"
);

/// What a usage error prints on stderr after its message when the command line names no verb:
/// the shape of every command line, and where the rest is.
const GENERAL_USAGE: &str = "usage: kink-flow --version | kink-flow VERB FLOW.toml [OPERAND] \
     [OPTIONS], VERB one of check, coverage, run, report, query, fuzz, compare, prune, admit, \
     accept, gc\n\
     `kink-flow --help` explains the loop; `kink-flow VERB --help` lists a verb's options";

/// Run one command; returns the process exit status.
pub fn execute(args: Vec<OsString>) -> u8 {
    let Ok(args) = args
        .into_iter()
        .map(|arg| arg.into_string())
        .collect::<Result<Vec<_>, _>>()
    else {
        return usage("an argument is not valid UTF-8", None);
    };
    // The builds a document's identity names, as `krust-fuzz --version` prints its own.
    if let [flag] = args.as_slice()
        && flag == "--version"
    {
        println!(
            "kink-flow {} (k-rust {})",
            env!("CARGO_PKG_VERSION"),
            crate::k_rust_revision()
        );
        return EXIT_YES;
    }
    // Asking for help is a question the tool answers wherever it is asked, as after a verb
    // (`kink-flow run --help`): no operand or option value of kink-flow begins with `-h` or is
    // `--help`. After a verb it is the verb's help, which lists its options.
    let named = args.first().and_then(|first| Verb::parse(first));
    if args.iter().any(|arg| arg == "--help" || arg == "-h") {
        match named {
            Some(verb) => print!("{}", verb_help(verb)),
            None => print!("{HELP}"),
        }
        return EXIT_YES;
    }
    let Some(verb) = named else {
        return usage(
            &args.first().map_or_else(
                || "missing verb".to_owned(),
                |first| {
                    if first == "--version" {
                        "--version takes no operand or option".to_owned()
                    } else {
                        Verb::retired(first).unwrap_or_else(|| format!("unknown verb {first:?}"))
                    }
                },
            ),
            None,
        );
    };
    let Some((verb, manifest, files, flows, options)) = operands(&args) else {
        return usage(
            &format!("{} needs {}", verb.as_str(), verb.operands()),
            Some(verb),
        );
    };
    if let Some(path) = std::iter::once(&manifest)
        .chain(&flows)
        .find(|path| !path.is_file())
    {
        return usage(&format!("{} is not a file", path.display()), Some(verb));
    }
    let command = match FlowCommand::parse(verb.as_str(), files, options) {
        Ok(command) => command,
        Err(message) => return usage(&message, Some(verb)),
    };
    let output = command.output();
    let (mut document, status) = if flows.is_empty() {
        let progress = |line: &str| eprintln!("kink-flow: {line}");
        let front = FrontEnd {
            progress: command
                .shows_progress()
                .then_some(&progress as &(dyn Fn(&str) + Sync)),
            ..FrontEnd::default()
        };
        match FlowManifest::read(&manifest) {
            Err(error) => (command.manifest_refused(&error), EXIT_UNASKED),
            Ok(manifest) => match dispatch(manifest, command, front) {
                Ok(result) => result,
                Err(panicked) => {
                    eprintln!("kink-flow: {panicked}");
                    return EXIT_UNASKED;
                }
            },
        }
    } else {
        match given_flows(&flows, command) {
            Ok(given) => given,
            Err(Given::Usage(message)) => return usage(&message, Some(verb)),
            Err(Given::Panicked(panicked)) => {
                eprintln!("kink-flow: {panicked}");
                return EXIT_UNASKED;
            }
        }
    };
    // A lock `--locked` found stale: what would change, one line each, whatever the output.
    for line in crate::lock::stale_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // A record of an implementation's answer `--locked` found missing, or that cannot be written.
    for line in crate::answer_records::record_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // What of the lock rests on a run the clock stopped, and each entry it kept unverified.
    for line in crate::clock::clock_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // A mutation's expectation the run does not meet, or cannot confirm: one line each.
    for line in crate::report::expectation_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // k-rust's whole-text answer about a run's definition, where it is not "none": a report.
    for line in crate::whole_text::lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // A baselines-only run's document is the baseline phase alone: one line says so.
    for line in crate::search::baselines_only_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // A kill whose premise a claim found contradicted past its point denies: one line each.
    for line in crate::report::contradicted_later_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    // `coverage --deny-assumed`: reachable assumed totalities rejected by the policy gate.
    for line in crate::coverage::denied_assumed_lines(&document) {
        eprintln!("kink-flow: {line}");
    }
    let text = match output {
        OutputFormat::Json => format!("{}\n", render_owned(document)),
        OutputFormat::SummaryJson => {
            crate::coverage::compact(&mut document);
            format!("{}\n", render_owned(document))
        }
        OutputFormat::Text => match text(&document) {
            Ok(text) => text,
            Err(message) => {
                eprintln!("kink-flow: {message}");
                return EXIT_UNASKED;
            }
        },
        OutputFormat::Verdicts => match crate::verdicts::verdicts(&document) {
            Ok(text) => {
                // The rendering names a refusal or a stop by its reason; its text goes to stderr.
                for detail in crate::verdicts::refusal_details(&document) {
                    eprintln!("kink-flow: {detail}");
                }
                text
            }
            Err(message) => {
                eprintln!("kink-flow: {message}");
                return EXIT_UNASKED;
            }
        },
    };
    let mut stdout = std::io::stdout().lock();
    if stdout.write_all(text.as_bytes()).is_err() {
        return EXIT_UNASKED;
    }
    status
}

/// Why a command line that names several flows was not run.
enum Given {
    /// A usage error, with its message.
    Usage(String),
    /// The command's thread panicked.
    Panicked(String),
}

/// `kink-flow check FLOW.toml...` and `kink-flow prune FLOW.toml...`: `command` of the flows
/// `paths` names, each flow once (the first path that names it, by its resolved path), as
/// [`check_flows`] and [`prune_flows`] run it.
fn given_flows(paths: &[PathBuf], command: FlowCommand) -> Result<(Value, u8), Given> {
    let resolved = paths
        .iter()
        .map(|path| std::fs::canonicalize(path).unwrap_or_else(|_| path.clone()))
        .collect::<Vec<_>>();
    // The position of each flow's first path.
    let distinct = (0..paths.len())
        .filter(|at| !resolved[..*at].contains(&resolved[*at]))
        .collect::<Vec<_>>();
    match command {
        FlowCommand::Check(options) => check_flows(paths, &distinct, &options),
        FlowCommand::Prune {
            options, progress, ..
        } => prune_flows(paths, &distinct, &options, progress),
        FlowCommand::Gc { options, .. } => gc_flows(paths, &distinct, &options),
        _ => unreachable!("only check, prune and gc name several flows"),
    }
}

/// The exit status of several commands: 2 where one could not ask its question, else the
/// highest.
fn joint_status(statuses: impl IntoIterator<Item = u8>) -> u8 {
    let statuses = statuses.into_iter().collect::<Vec<_>>();
    if statuses.contains(&EXIT_UNASKED) {
        EXIT_UNASKED
    } else {
        statuses.into_iter().max().unwrap_or(EXIT_YES)
    }
}

/// `check FLOW.toml FLOW.toml...`: each flow (`distinct`, positions in `paths`) checked as `check
/// FLOW.toml` checks it, the other paths given its other flows on the corpus root
/// ([`crate::check::with_flows`]). A KRS flow, which only `krs kink` binds, is one of the other
/// flows of each flow checked and is not checked itself, unless no flow named is a K flow (then
/// each is checked, and refused naming `krs kink`). One flow checked gives its document, several
/// a document of theirs (`flows`, each with its `flow`), whose status is [`joint_status`] of
/// theirs.
fn check_flows(
    paths: &[PathBuf],
    distinct: &[usize],
    options: &CheckOptions,
) -> Result<(Value, u8), Given> {
    if distinct.len() > 1 && (options.mutations.is_some() || options.cache.is_some()) {
        return Err(Given::Usage(
            "--mutations and --cache name one flow's list and cache: a check of several flows \
             checks each against its own cache (.kink-flow beside its manifest) and no list"
                .to_owned(),
        ));
    }
    let krs = |at: &usize| {
        crate::manifest::ManifestFile::read(&paths[*at])
            .is_ok_and(|file| matches!(file.spec, crate::manifest::SpecDecl::Krs(_)))
    };
    let k_flows = distinct
        .iter()
        .copied()
        .filter(|at| !krs(at))
        .collect::<Vec<_>>();
    let distinct = if k_flows.is_empty() {
        distinct
    } else {
        &k_flows
    };
    let mut checked = Vec::new();
    for at in distinct {
        let command = FlowCommand::Check(CheckOptions {
            with: paths
                .iter()
                .enumerate()
                .filter(|(other, _)| other != at)
                .map(|(_, path)| path.clone())
                .collect(),
            ..options.clone()
        });
        let (mut document, status) = match FlowManifest::read(&paths[*at]) {
            Err(error) => (command.manifest_refused(&error), EXIT_UNASKED),
            Ok(manifest) => {
                dispatch(manifest, command, FrontEnd::default()).map_err(Given::Panicked)?
            }
        };
        if distinct.len() > 1 {
            document["flow"] = json!(paths[*at].display().to_string());
        }
        checked.push((document, status));
    }
    if let [one] = checked.as_slice() {
        return Ok(one.clone());
    }
    let status = joint_status(checked.iter().map(|(_, status)| *status));
    let mut document = json!({
        "schema": "kink-flow-check",
    });
    document["flows"] = json!(
        checked
            .into_iter()
            .map(|(document, _)| document)
            .collect::<Vec<_>>()
    );
    Ok((document, status))
}

/// `prune FLOW.toml...`: the prune of the flows (`distinct`, positions in `paths`), each bound
/// by kink-flow's own front end ([`crate::prune::flows_command`]); a manifest that does not
/// decode refuses the command, naming the flow.
fn prune_flows(
    paths: &[PathBuf],
    distinct: &[usize],
    options: &crate::prune::PruneOptions,
    progress: bool,
) -> Result<(Value, u8), Given> {
    if distinct.len() > 1 && (options.lock.is_some() || options.cache.is_some()) {
        return Err(Given::Usage(
            "--lock and --cache name one flow's record and cache: a prune of several flows \
             reads each flow's own cache (.kink-flow beside its manifest) and no record"
                .to_owned(),
        ));
    }
    let shown = distinct
        .iter()
        .map(|at| paths[*at].display().to_string())
        .collect::<Vec<_>>();
    let mut manifests = Vec::new();
    for (at, path) in distinct.iter().zip(&shown) {
        match FlowManifest::read(&paths[*at]) {
            Ok(manifest) => manifests.push(manifest),
            Err(error) => {
                let mut document = crate::prune::manifest_refused(&error);
                document["flow"] = json!(path);
                return Ok((document, EXIT_UNASKED));
            }
        }
    }
    let shows = progress || std::io::stderr().is_terminal();
    let several = distinct.len() > 1;
    let lines = shown
        .iter()
        .map(|path| {
            let path = path.clone();
            move |line: &str| {
                if several {
                    eprintln!("kink-flow: {path}: {line}");
                } else {
                    eprintln!("kink-flow: {line}");
                }
            }
        })
        .collect::<Vec<_>>();
    let fronts = lines
        .iter()
        .map(|line| FrontEnd {
            progress: shows.then_some(line as &(dyn Fn(&str) + Sync)),
            ..FrontEnd::default()
        })
        .collect::<Vec<_>>();
    let flows = manifests
        .iter()
        .zip(&fronts)
        .zip(shown)
        .map(|((manifest, front), path)| crate::prune::PruneFlow {
            path,
            manifest,
            front,
        })
        .collect::<Vec<_>>();
    on_stack(|| crate::prune::flows_command(&flows, options))
        .ok_or_else(|| Given::Panicked("the prune thread panicked".to_owned()))
}

/// `gc FLOW.toml...`: garbage-collect a cache against the union of active keys across all named
/// manifests (`distinct`, positions in `paths`).
fn gc_flows(
    paths: &[PathBuf],
    distinct: &[usize],
    options: &crate::gc::GcOptions,
) -> Result<(Value, u8), Given> {
    let mut manifests = Vec::with_capacity(distinct.len());
    for at in distinct {
        match FlowManifest::read(&paths[*at]) {
            Ok(manifest) => manifests.push(manifest),
            Err(error) => {
                let mut document = Verb::Gc.manifest_refused(&error);
                document["flow"] = json!(paths[*at].display().to_string());
                return Ok((document, EXIT_UNASKED));
            }
        }
    }
    let cache = match &options.cache {
        Some(cache) => cache.clone(),
        None => {
            let first = cache_directory(&manifests[0], None);
            let canonical =
                |path: &Path| std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            let first_canon = canonical(&first);
            if manifests
                .iter()
                .skip(1)
                .any(|manifest| canonical(&cache_directory(manifest, None)) != first_canon)
            {
                return Err(Given::Usage(
                    "multiple FLOW.toml operands have different default cache directories: pass \
                     --cache DIR to clean a shared cache, or run `kink-flow gc` separately for \
                     each corpus"
                        .to_owned(),
                ));
            }
            first
        }
    };
    let refs: Vec<&FlowManifest> = manifests.iter().collect();
    on_stack(|| crate::gc::gc_manifests(&refs, &cache, options, None))
        .ok_or_else(|| Given::Panicked("the gc thread panicked".to_owned()))
}

/// A `kink-flow` command line's verb, manifest, operand files, the other flows it names, and
/// options: `run` and `fuzz` take one more operand (the mutation list, the templates), `prune`
/// takes the mutation list, and `query` and `prune` may take the pattern list, which replaces the
/// patterns the manifest declares: an argument there that is no option (no leading `-`) is the
/// list. `check` and `prune` may name several flows instead ([`flow_operands`]).
/// A command line's verb, manifest, operand files, other flows and options ([`operands`]).
type Operands<'a> = (Verb, PathBuf, CommandFiles, Vec<PathBuf>, &'a [String]);

fn operands(args: &[String]) -> Option<Operands<'_>> {
    let [command, manifest, rest @ ..] = args else {
        return None;
    };
    let verb = Verb::parse(command)?;
    let mut files = CommandFiles::default();
    let mut flows = Vec::new();
    let rest = match verb {
        Verb::Query => match rest.split_first() {
            Some((file, rest)) if !file.starts_with('-') => {
                files.patterns = Some(PathBuf::from(file));
                rest
            }
            _ => rest,
        },
        // `prune FLOW.toml MUTATIONS [PATTERNS.toml]` as before; with no list operand, or with
        // a flow manifest after FLOW.toml, the flows given ([`flow_operands`]).
        Verb::Prune => match rest.split_first() {
            Some((file, rest)) if !file.starts_with('-') && !is_flow_manifest(Path::new(file)) => {
                files.mutations = Some(PathBuf::from(file));
                match rest.split_first() {
                    Some((file, rest)) if !file.starts_with('-') => {
                        files.patterns = Some(PathBuf::from(file));
                        rest
                    }
                    _ => rest,
                }
            }
            _ => {
                let (given, rest) = flow_operands(rest);
                flows = std::iter::once(PathBuf::from(manifest))
                    .chain(given)
                    .collect();
                rest
            }
        },
        Verb::Check | Verb::Gc => {
            let (given, rest) = flow_operands(rest);
            if !given.is_empty() {
                flows = std::iter::once(PathBuf::from(manifest))
                    .chain(given)
                    .collect();
            }
            rest
        }
        // `run FLOW.toml --baselines-only` names no list: an option where the list would be
        // begins the options (`FlowCommand::parse` asks for the list where the run reads one).
        Verb::Run if rest.first().is_some_and(|arg| arg.starts_with('-')) => rest,
        Verb::Run | Verb::Fuzz => {
            let (file, rest) = rest.split_first()?;
            let file = Some(PathBuf::from(file));
            if verb == Verb::Run {
                files.mutations = file;
            } else {
                files.templates = file;
            }
            rest
        }
        // `admit`'s FILEs are among its options: its parser takes each argument that is no
        // option or option value as one ([`admit_options`]), whichever front end passes them.
        Verb::Coverage | Verb::Report | Verb::Compare | Verb::Admit | Verb::Accept => rest,
    };
    Some((verb, PathBuf::from(manifest), files, flows, rest))
}

/// The flow manifests a `check` or `prune` command line names after its first: every argument
/// up to the first option (a leading `-`), and the rest of the command line.
fn flow_operands(rest: &[String]) -> (Vec<PathBuf>, &[String]) {
    let count = rest.iter().take_while(|arg| !arg.starts_with('-')).count();
    let (given, rest) = rest.split_at(count);
    (given.iter().map(PathBuf::from).collect(), rest)
}

/// Whether `path` is a flow manifest rather than a mutation or pattern list: a file whose TOML
/// has a top-level `spec`, which every manifest has and which no list may have (a list's only
/// top-level key is `mutation` or `pattern`). So `prune FLOW.toml MUTATIONS [PATTERNS.toml]`
/// parses as it did before flows could be named.
#[must_use]
pub fn is_flow_manifest(path: &Path) -> bool {
    path.is_file()
        && std::fs::read_to_string(path)
            .ok()
            .and_then(|text| toml::from_str::<toml::Table>(&text).ok())
            .is_some_and(|top| top.contains_key("spec"))
}

/// A usage error: its message, then the usage line of the verb the command line names (every
/// command line's shape when it names none) and where the rest is, on stderr. The whole help
/// would bury the message under the loop and the mutation format; the verb's usage line shows the
/// shape of the command the caller attempted, which is what a misspelt option, a missing operand
/// or a bad value is corrected against.
fn usage(message: &str, verb: Option<Verb>) -> u8 {
    eprintln!("kink-flow: {message}");
    match verb {
        Some(verb) => eprintln!(
            "usage: kink-flow {}\n`kink-flow {} --help` lists its options",
            verb.synopsis(),
            verb.as_str()
        ),
        None => eprintln!("{GENERAL_USAGE}"),
    }
    EXIT_UNASKED
}

/// One option of a verb, as its help lists it ([`Verb::options`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerbOption {
    /// The option as a command line writes it, with its value's name (`--cache DIR`).
    pub spelling: &'static str,
    /// What it does, in one line.
    pub meaning: &'static str,
}

impl VerbOption {
    /// The flag the option is given by (`--cache`), its spelling without the value's name.
    #[must_use]
    pub fn flag(&self) -> &'static str {
        self.spelling
            .split_once(' ')
            .map_or(self.spelling, |(flag, _)| flag)
    }
}

/// The usage error of a command-line argument no parser takes: `invalid option '--bogus'` for one
/// that begins with `-`, `unexpected argument 'x'` otherwise, as krs words both, so that one
/// error reads the same from `kink-flow`, `krs` and `krs kink`.
#[must_use]
pub fn unexpected_argument(arg: &str) -> String {
    if arg.starts_with('-') {
        format!("invalid option '{arg}'")
    } else {
        format!("unexpected argument '{arg}'")
    }
}

/// The usage error of an option given again: each parser refuses a flag no table of its verb
/// lists first ([`listed`]), so a listed flag that no arm takes is one whose value or switch an
/// earlier occurrence already set, worded as krs words it.
fn repeated(arg: &str) -> String {
    format!("{arg} specified more than once")
}

/// Refuse `arg`, read where an option begins, unless it is the flag of one of `verb`'s options
/// ([`Verb::options`]). Each option parser calls it first, so a flag its table does not list
/// is refused before any arm that would accept it: the verb's help, which prints the table, lists
/// every option the verb accepts.
fn listed(verb: Verb, arg: &str) -> Result<(), String> {
    if verb.options().iter().any(|option| option.flag() == arg) {
        Ok(())
    } else {
        Err(unexpected_argument(arg))
    }
}

const fn option(spelling: &'static str, meaning: &'static str) -> VerbOption {
    VerbOption { spelling, meaning }
}

const CACHE: VerbOption = option(
    "--cache DIR",
    "the cache directory (default: .kink-flow beside FLOW.toml)",
);
const OUTPUT: VerbOption = option(
    "--output json|verdicts",
    "print the JSON document (default) or its deterministic verdicts rendering",
);
const VERIFY: VerbOption = option(
    "--verify",
    "recompute every stored record and report each that differs (a finding, exit 1)",
);

const CHECK_MUTATIONS: VerbOption = option(
    "--mutations MUTATIONS",
    "resolve this mutation list against the specification, compiling and running nothing",
);
const CHECK_CACHE: VerbOption = option(
    "--cache DIR",
    "the cache whose result records decide unmatched-rule and unapplied-rule (default: \
     .kink-flow beside FLOW.toml); nothing is written to it",
);
const CHECK_OPTIONS: &[VerbOption] = &[CHECK_MUTATIONS, CHECK_CACHE];

const COVERAGE_OPTIONS: &[VerbOption] = &[
    option(
        "--tier 1|2",
        "1: the families read from the baseline runs, no mutant run; 2 (the default): also the \
         condition flips, where the front end derives them",
    ),
    option(
        "--depth N",
        "count sequences of length N instead of [coverage] depth (the lock is left unwritten)",
    ),
    option(
        "--parser-productions",
        "also compute the tier-1 parser_productions coverage family (overrides [coverage] \
         parser_productions; the lock is left unwritten)",
    ),
    option(
        "--deny-assumed",
        "exit 1 when the definition has any reachable assumed totality (ignores underspecified \
         functions; not recorded in kink.lock)",
    ),
    option(
        "--only ID",
        "run only this condition flip id (repeatable; leaves the lock unwritten; refused with \
         --tier 1 or --locked)",
    ),
    option(
        "--try SPEC",
        "try a program first on a condition flip without hand-editing kink.lock (repeatable): \
         `PROG` (with a single `--only ID`) or `FLIP=PROG`; if it kills, that program is the \
         killer (with `killer_source` `\"try\"`), otherwise the normal search runs (falling back \
         to any recorded killer in kink.lock); refused with `--tier 1`, `--locked`, and `--verify`",
    ),
    VERIFY,
    option(
        "--lock FILE",
        "the coverage lock: try each flip's recorded killer first, and rewrite FILE after a run \
         with the manifest's own settings",
    ),
    option(
        "--locked",
        "with --lock: write nothing, and exit 1 when the run would change FILE",
    ),
    option(
        "--compile-workers N",
        "compile condition-flip mutants ahead of their turn on up to N threads (default: 4)",
    ),
    option(
        "--jobs N|auto",
        "run up to N baseline result runs, or condition-flip resolutions and mutant runs, at once \
         (auto: the host's available parallelism; default: 1), each on its own thread and starting \
         only when the host's memory holds [budget] memory_mb beside the runs in flight and the \
         reserve; a run that met a stack stop is made again alone, and the document, the records \
         and the lock are those of one run at a time",
    ),
    option(
        "--memory-reserve GIB",
        "with --jobs: the memory, in GiB (a positive decimal), kept free when admitting a run \
         (default: a tenth of the host's total)",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as each baseline and condition flip is \
         decided (also without the flag when stderr is a terminal)",
    ),
    CACHE,
    option(
        "--output json|summary-json|text|verdicts",
        "print the JSON document (default), compact JSON omitting covered/non-obligation items, \
         clean programs, and witness arrays, a summary with one line per open target, or the \
         deterministic verdicts rendering",
    ),
];

const RUN_OPTIONS: &[VerbOption] = &[
    option(
        "--only ID",
        "judge only this mutation of the list (repeatable)",
    ),
    option(
        "--try SPEC",
        "try a program first on a mutation without hand-editing kink.lock beforehand (repeatable): \
         `PROG` (with a single `--only ID`) or `MUT=PROG`; if it kills, that program is the \
         killer (with `killer_source` `\"try\"`), otherwise the normal search runs (falling back \
         to any recorded killer in kink.lock); refused with `--locked`, `--verify`, \
         `--baselines-only`, `--from`, `--program`, and `--programs-from`",
    ),
    VERIFY,
    option(
        "--baselines-only",
        "run and judge every program's baseline against its expectation, as a run does, and \
         judge no mutation: MUTATIONS may be left out and is never read; with --lock, FILE is \
         never written, and --locked compares only its expectation rows",
    ),
    option(
        "--full",
        "run every comparable program on every mutation, and list every killer (killed_by)",
    ),
    option(
        "--program ID",
        "with --full: run the mutants on this program only (repeatable), and only the selected \
         programs' baselines; the floor of polls is the selection's (at most the corpus's), so a \
         kill is a full run's kill, a mutation none of them kills is not-killed-on-selection \
         (undecided-on-selection where a selected run did not decide), and the lock is read, \
         never written; with --baselines-only: only these programs' baselines",
    ),
    option(
        "--programs-from SUMMARY",
        "with --full: also run the mutants on each program a saved compare --summary document \
         lists under its unexplained and open differences, the cells compare --explain lacks",
    ),
    option(
        "--candidates FILE",
        "with --full and --no-sweep: run each mutation FILE lists (its [[mutation]] tables, each \
         an id and its candidates, program ids) on its own candidates alone, after one admission \
         and the baselines of every listed program; a mutation none of them kills is \
         not-killed-by-candidates (undecided-on-selection where a run did not decide), and the \
         lock is read, never written; refused with --only, --program, --programs-from, --try, \
         --from, --locked, --verify and --baselines-only",
    ),
    option(
        "--no-sweep",
        "with --candidates: run no program a mutation's list leaves out",
    ),
    option(
        "--poll-floor corpus|N",
        "with a selection: the floor of each mutant's bound of polls; corpus: the corpus's, the \
         largest baseline polls of its counting programs, read from their stored result records \
         (refused, naming them, where a record is absent: no baseline runs for the floor); N: N \
         polls; without it, the selection's",
    ),
    option(
        "--lock FILE",
        "the killer record: try each mutation's recorded killer first, and rewrite FILE after a \
         run that judged the whole list",
    ),
    option(
        "--locked",
        "with --lock: leave FILE unwritten, and exit 1 when the run would change it",
    ),
    option(
        "--from DOCUMENT",
        "with --lock: run nothing, and write FILE as a run of the whole list would, from the \
         rows of these run documents of --only (repeatable): runs of the list's parts, on one \
         host or several, of one specification, list, kink and budget, that together hold every \
         mutation of the list; refused, FILE untouched, where they do not",
    ),
    option(
        "--compile-workers N",
        "compile mutants ahead of their turn on up to N threads (default: 4)",
    ),
    option(
        "--jobs N|auto",
        "run up to N baseline result runs, or mutant runs of one campaign call, at once (auto: \
         the host's available parallelism; default: 1), each on its own thread and starting only \
         when the host's memory holds [budget] memory_mb beside the runs in flight and the \
         reserve; a run that met a stack stop is made again alone, and the document, the records \
         and the lock are those of one run at a time",
    ),
    option(
        "--memory-reserve GIB",
        "with --jobs: the memory, in GiB (a positive decimal), kept free when admitting a run \
         (default: a tenth of the host's total)",
    ),
    option("--no-memo", "read and write none of the warm path's memos"),
    option(
        "--prune on|off",
        "whether a program whose baseline run reads nothing a mutant changes is proved to agree \
         without running it, and its pruned records read (default: [run] prune, else on); every \
         verdict is the same either way",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as each row is decided (also without \
         the flag when stderr is a terminal)",
    ),
    CACHE,
    OUTPUT,
];

const REPORT_OPTIONS: &[VerbOption] = &[CACHE, OUTPUT];

const QUERY_OPTIONS: &[VerbOption] = &[
    option(
        "--only ID",
        "answer only this pattern of the list (repeatable)",
    ),
    VERIFY,
    option(
        "--full",
        "ask every program of every pattern, and list each obligation's hitters",
    ),
    option(
        "--lock FILE",
        "the corpus record: try each pattern's recorded witness first, and rewrite FILE's \
         [query] section after a query of the whole list",
    ),
    option(
        "--locked",
        "with --lock: leave FILE unwritten, and exit 1 when the query would change it",
    ),
    option(
        "--no-explain",
        "explain no refuted claim and no open obligation by the parts of its pattern",
    ),
    option(
        "--jobs N|auto",
        "run up to N baseline result runs or program pattern batches at once (auto: the host's \
         available parallelism; default: 1), each on its own thread and starting only when the \
         host's memory holds [budget] memory_mb beside the runs in flight and the reserve; a run \
         that met a stack stop is made again alone, and the document, the records and the lock \
         are those of one run at a time",
    ),
    option(
        "--memory-reserve GIB",
        "with --jobs: the memory, in GiB (a positive decimal), kept free when admitting a run \
         (default: a tenth of the host's total)",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as program batches complete (also \
         without the flag when stderr is a terminal)",
    ),
    CACHE,
];

const FUZZ_OPTIONS: &[VerbOption] = &[
    option(
        "--template ID",
        "the template whose holes are searched (required)",
    ),
    option(
        "--kill MUTATION",
        "the job: hole values whose program kills this mutation of --mutations, or, where no \
         list holds the id, this condition flip the front end derives (an id of coverage's flips)",
    ),
    option(
        "--mutations MUTATIONS",
        "the mutation list --kill names a mutation of",
    ),
    option(
        "--matched RULE",
        "the job: hole values whose program matches RULE (FILE:LINE, a label or an id)",
    ),
    option(
        "--fired RULE",
        "the job: hole values whose program fires RULE",
    ),
    option(
        "--refuted RULE",
        "the job: hole values whose program refutes RULE's condition (its requirement refuted)",
    ),
    option(
        "--cover ITEM",
        "the job: hole values whose program covers this obligation of coverage (a target's item)",
    ),
    option(
        "--pattern ID",
        "the job: hole values whose program hits this pattern of --patterns, else of the \
         patterns FLOW.toml declares ([[patterns]])",
    ),
    option(
        "--patterns PATTERNS.toml",
        "the pattern list --pattern names a pattern of, in place of the patterns FLOW.toml \
         declares",
    ),
    option("--cases N", "try N cases (default: 1000)"),
    option(
        "--work W",
        "bound the search by the work W in place of a number of cases",
    ),
    option("--seed S", "the proposer's seed (default: 0)"),
    option(
        "--max-work N",
        "the work bound of each case (default: 100000)",
    ),
    option(
        "--time-limit-ms T",
        "cancel the campaign's run after T ms (not the admission and compiles before it)",
    ),
    option(
        "--stack-stops N",
        "end the search after N cases in a row that stopped for lack of native stack (default: \
         25)",
    ),
    option(
        "--open-stops N",
        "with --kill, end the search after N cases in a row whose mutant run ends holding a term \
         not shown to exist (not-ceil-free; default: 25)",
    ),
    option(
        "--assume-joined NAME",
        "read this critical-pair finding as joined, for this command (repeatable)",
    ),
    option(
        "--one-path",
        "a case is a hit when one path tells the sides apart, not all paths",
    ),
    option(
        "--cache DIR",
        "the cache whose last run document is read (default: .kink-flow beside FLOW.toml)",
    ),
    option(
        "--no-confirm",
        "skip kink's own confirmation of the witness",
    ),
    option(
        "--no-filter",
        "do not judge candidates by kink's rules inside the campaign",
    ),
];

const COMPARE_OPTIONS: &[VerbOption] = &[
    option(
        "--only NAME",
        "compare only this implementation of the manifest (repeatable; the lock is left \
         unwritten)",
    ),
    option(
        "--program ID",
        "compare only this program of the corpus (repeatable; accepts verification and \
         scope = \"compare\" programs; the lock is left unwritten; refused with --locked)",
    ),
    option(
        "--programs-from FILE",
        "also compare the programs listed in FILE: a saved compare --summary JSON document (its \
         unexplained and open differences) when trimmed content starts with `{`, or a plain-text \
         file with one program id per line (ignoring blank lines and `#` comments); the lock is \
         left unwritten; refused with --locked",
    ),
    option(
        "--lock FILE",
        "the corpus record: rewrite its [compare] section after a run of every implementation \
         and every program",
    ),
    option(
        "--locked",
        "with --lock: leave FILE unwritten, and exit 1 when the run would change its [compare] \
         section",
    ),
    option(
        "--jobs N|auto",
        "run up to N implementation runs at once (auto: the host's available parallelism; \
         default: 1), each starting only when the host's memory holds its declared memory_mb \
         (a served row's at most 350 MiB) beside the runs in flight and the reserve; each run's \
         clock starts when it does, and the records and the lock are those of one run at a \
         time. An implementation that declares `serve` has its rows asked of a pool of its \
         servers instead of one process per row (README, \"Serve mode\")",
    ),
    option(
        "--memory-reserve GIB",
        "with --jobs: the memory, in GiB (a positive decimal), kept free when admitting a run \
         (default: a tenth of the host's total)",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as each program is compared (also \
         without the flag when stderr is a terminal)",
    ),
    option(
        "--cache DIR",
        "the cache of the definition's baseline runs and of the answers of each implementation \
         that declares identity (default: .kink-flow beside FLOW.toml)",
    ),
    option(
        "--explain",
        "list, beside each difference, the mutants whose recorded end at the program matches \
         the answer (read from the mutant ends `run` keeps; report only)",
    ),
    option(
        "--mutations MUTATIONS",
        "with --explain: the mutation list (default: the flow's [mutations] lists)",
    ),
    option(
        "--output json|text|verdicts",
        "print the JSON document (default), one line per verdict and a summary, or the \
         deterministic verdicts rendering",
    ),
    option(
        "--summary DOCUMENT",
        "run nothing: print the triage summary of DOCUMENT, a compare document saved with \
         --output json (json or text; per leg and check, its verdicts and, made with \
         --explain, its differences by explanation); a --lock is read for nothing",
    ),
    option(
        "--fill",
        "run each selected implementation's requests and keep its answers (its committed \
         records and the cache) as compare keeps them, running no baseline of the definition \
         and judging nothing: per implementation, the runs made, the answers already kept, the \
         programs not asked and the failures (json or text); an implementation whose requests \
         rest on a run of the definition (given start, a trace view, or in no [[check]] with \
         two implementation subjects) is refused; a --lock is read for nothing",
    ),
];

const ADMIT_OPTIONS: &[VerbOption] = &[
    option(
        "--found-by TEXT",
        "the tool or person that found the candidates: each fragment's provenance.found_by",
    ),
    option(
        "--reason TEXT",
        "why the candidates belong in the corpus: each fragment's provenance.reason",
    ),
    option(
        "--cache DIR",
        "the cache whose records are read (default: .kink-flow beside FLOW.toml); only --compare \
         writes to it, the answers of the implementations, as compare caches them",
    ),
    option(
        "--mutations MUTATIONS",
        "also judge each admitted candidate on this mutation list: which mutations it kills, \
         under each [run] projections projection, and which of them no corpus case kills today",
    ),
    option(
        "--lock FILE",
        "with --mutations: read what the corpus kills today from this corpus record's [run] \
         section (read only) instead of running the corpus's kill search",
    ),
    option(
        "--only ID",
        "with --mutations: judge only this mutation of the list (repeatable; a generated set's \
         id selects its rows), as run --only does",
    ),
    option(
        "--compare",
        "also run every [[implementation]] of the flow on each admitted candidate, as compare runs \
         it on a case: its rows and check rows; a difference is an answer, not a finding",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as each row of its runs is decided \
         (also without the flag when stderr is a terminal)",
    ),
];

const ACCEPT_OPTIONS: &[VerbOption] = &[
    option(
        "--projection NAME",
        "the snapshot or metric projection whose values are accepted (required)",
    ),
    option(
        "--only CASE",
        "accept only this case of the flow (repeatable; default: every case)",
    ),
    option(
        "--cache DIR",
        "compare's cache, read and written as compare does (default: .kink-flow beside \
         FLOW.toml)",
    ),
    option(
        "--output json|text",
        "print the JSON document (default), or one line per file changed, per case not \
         accepted or skipped and per stale file, and the counts",
    ),
];

const GC_OPTIONS: &[VerbOption] = &[
    CACHE,
    option(
        "--dry-run",
        "report what would be removed without deleting any cache entry",
    ),
    option(
        "--older-than DAYS",
        "prune entries older than DAYS days (a positive integer; applies to stale entries on \
         keyed stores and to spec-independent stores such as implementation-answers/)",
    ),
    option(
        "--all",
        "remove all cached entries across every store, still preserving report.json and in-flight \
         .tmp* files younger than one hour",
    ),
    option(
        "--output json|text",
        "print the JSON document (default) or a human-readable summary",
    ),
];

const PRUNE_OPTIONS: &[VerbOption] = &[
    option(
        "--full",
        "ask every cell of every mutation and pattern (run --full, query --full), where prune \
         asks a cell only where a decision needs it; the decisions are the same",
    ),
    option(
        "--lock FILE",
        "the corpus record, read (never written) for the rows each removal moves and the order \
         the searches ask in",
    ),
    option(
        "--compile-workers N",
        "compile mutants ahead of their turn on up to N threads (default: 4)",
    ),
    option(
        "--jobs N|auto",
        "run up to N baseline, coverage, mutant or pattern jobs at once in each stage (auto: the \
         host's available parallelism; default: 1), starting only when the host's memory holds \
         [budget] memory_mb beside the runs in flight and the reserve; the decisions and \
         accounting are those of one run at a time",
    ),
    option(
        "--memory-reserve GIB",
        "with --jobs: the memory, in GiB (a positive decimal), kept free when admitting a run \
         (default: a tenth of the host's total)",
    ),
    option(
        "--progress",
        "print a line on stderr as each phase starts and as each row of its run is decided \
         (also without the flag when stderr is a terminal)",
    ),
    CACHE,
    option(
        "--output json|text",
        "print the JSON document (default) or a summary for a reader",
    ),
];

/// `kink-flow VERB --help`: the verb's usage line, what it asks, and its options.
#[must_use]
pub fn verb_help(verb: Verb) -> String {
    format!(
        "usage: kink-flow {}\n\n{}\n\nOptions:\n{}\nExit status: 0 yes, 1 a finding, 2 the \
         question could not be asked, 3 no answer (`kink-flow --help`).\nReference: \
         kink/crates/kink-flow/README.md, \"{}\"\n",
        verb.synopsis(),
        verb.summary(),
        options_text(verb.options()),
        verb.reference(),
    )
}

/// `options`, one per line, each meaning aligned after the longest spelling.
#[must_use]
pub fn options_text(options: &[VerbOption]) -> String {
    let width = options
        .iter()
        .map(|option| option.spelling.len())
        .max()
        .unwrap_or(0);
    let mut text = String::new();
    for option in options {
        text.push_str(&format!(
            "  {:width$}  {}\n",
            option.spelling, option.meaning
        ));
    }
    text
}

/// Run `body` on a thread with kink-corpus's definition stack allowance, and wait for it; `None`
/// when the thread cannot be started or `body` panics. `body` may borrow from the caller.
pub fn on_stack<T: Send>(body: impl FnOnce() -> T + Send) -> Option<T> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("kink-flow".into())
            .stack_size(DEFINITION_STACK_BYTES)
            .spawn_scoped(scope, body)
            .ok()?
            .join()
            .ok()
    })
}

/// A kink-flow verb, as both front ends spell it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Verb {
    Check,
    Coverage,
    Run,
    Report,
    Query,
    Fuzz,
    Compare,
    Prune,
    Admit,
    Accept,
    Gc,
}

impl Verb {
    /// Every verb, in the order the usage lists them.
    pub const ALL: [Self; 11] = [
        Self::Check,
        Self::Coverage,
        Self::Run,
        Self::Report,
        Self::Query,
        Self::Fuzz,
        Self::Compare,
        Self::Prune,
        Self::Admit,
        Self::Accept,
        Self::Gc,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Coverage => "coverage",
            Self::Run => "run",
            Self::Report => "report",
            Self::Query => "query",
            Self::Fuzz => "fuzz",
            Self::Compare => "compare",
            Self::Prune => "prune",
            Self::Admit => "admit",
            Self::Accept => "accept",
            Self::Gc => "gc",
        }
    }

    /// Why `name` is no verb when a verb of an earlier kink-flow had that name, with the verb that
    /// replaced it: `results`, which `coverage` replaced.
    #[must_use]
    pub fn retired(name: &str) -> Option<String> {
        (name == "results").then(|| {
            "`results` is no longer a verb: `coverage` replaced it, and lists the same programs \
             and rules with each obligation covered or open and a target for each open one"
                .to_owned()
        })
    }

    /// The verb spelled `name`.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|verb| verb.as_str() == name)
    }

    /// `kink-flow <verb>`'s usage line after `kink-flow`: the verb, its operands and its
    /// options, as [`USAGE`] lists it.
    #[must_use]
    pub const fn synopsis(self) -> &'static str {
        match self {
            Self::Check => "check FLOW.toml [FLOW.toml]... [--mutations MUTATIONS] [--cache DIR]",
            Self::Coverage => {
                "coverage FLOW.toml [--tier 1|2] [--depth N] [--parser-productions] [--deny-assumed] [--verify] \
                 [--lock FILE [--locked]] [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] \
                 [--progress] [--cache DIR] [--output json|text|verdicts]"
            }
            Self::Run => {
                "run FLOW.toml MUTATIONS [--only ID]... [--try SPEC]... [--verify] [--full \
                 [--program ID]... [--programs-from SUMMARY] [--poll-floor corpus|N]] \
                 [--lock FILE [--locked]] \
                 [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] [--no-memo] \
                 [--prune on|off] [--progress] [--cache DIR] [--output json|verdicts] | kink-flow \
                 run FLOW.toml \
                 [MUTATIONS] --baselines-only [--lock FILE [--locked]] [--jobs N|auto \
                 [--memory-reserve GIB]] [--no-memo] [--progress] [--cache DIR]"
            }
            Self::Report => "report FLOW.toml [--cache DIR] [--output json|verdicts]",
            Self::Query => {
                "query FLOW.toml [PATTERNS.toml] [--only ID]... [--verify] [--full] [--lock FILE \
                 [--locked]] [--no-explain] [--jobs N|auto [--memory-reserve GIB]] [--progress] \
                 [--cache DIR]"
            }
            Self::Fuzz => {
                "fuzz FLOW.toml TEMPLATES.toml --template ID (--kill MUTATION --mutations \
                 MUTATIONS | --matched RULE | --fired RULE | --refuted RULE | --cover ITEM | \
                 --pattern ID [--patterns PATTERNS.toml]) [--cases N | --work W] [--seed S] [--max-work N] \
                 [--time-limit-ms T] [--stack-stops N] [--open-stops N] \
                 [--assume-joined NAME]... [--one-path] [--cache DIR] [--no-confirm] \
                 [--no-filter]"
            }
            Self::Compare => {
                "compare FLOW.toml [--only NAME]... [--program ID]... [--programs-from FILE] \
                 [--lock FILE [--locked]] [--jobs N|auto [--memory-reserve GIB]] [--progress] \
                 [--cache DIR] [--explain [--mutations MUTATIONS]] \
                 [--output json|text|verdicts] | kink-flow compare FLOW.toml --summary DOCUMENT \
                 [--output json|text] | kink-flow compare FLOW.toml --fill [--only NAME]... \
                 [--program ID]... [--programs-from FILE] [--jobs N|auto [--memory-reserve GIB]] \
                 [--progress] [--cache DIR] [--output json|text]"
            }
            Self::Prune => {
                "prune FLOW.toml (MUTATIONS [PATTERNS.toml] | [FLOW.toml]...) [--full] [--lock \
                 FILE] [--compile-workers N] [--jobs N|auto [--memory-reserve GIB]] [--progress] \
                 [--cache DIR] [--output json|text]"
            }
            Self::Admit => {
                "admit FLOW.toml FILE... [--found-by TEXT] [--reason TEXT] [--cache DIR] \
                 [--mutations MUTATIONS [--lock FILE] [--only ID]...] [--compare] [--progress]"
            }
            Self::Accept => {
                "accept FLOW.toml --projection NAME [--only CASE]... [--cache DIR] [--output \
                 json|text]"
            }
            Self::Gc => {
                "gc FLOW.toml [FLOW.toml]... [--cache DIR] [--dry-run] [--older-than DAYS] \
                 [--all] [--output json|text]"
            }
        }
    }

    /// What the verb asks, in one line, as its help states it.
    #[must_use]
    pub const fn summary(self) -> &'static str {
        match self {
            Self::Check => {
                "Whether every verdict the corpus promises is possible, before any mutant runs; \
                 with --mutations, also each mutation's resolution, shown before and after. \
                 Several flows on one corpus root (check A/FLOW.toml B/FLOW.toml, or a glob) are \
                 each checked, and a case's expect_for of a definition no flow given reads is \
                 warned of (unread-scope)."
            }
            Self::Coverage => {
                "What the corpus covers of the obligations the specification states (its rules, \
                 the requirements of their conditions), each covered or open with a target, and \
                 each program's baseline class and expectation."
            }
            Self::Run => {
                "Each mutation's verdict: is there a program of the corpus whose result the \
                 mutation changes?"
            }
            Self::Report => {
                "The last run's stored document (or its verdicts), as that run printed it."
            }
            Self::Query => {
                "Whether each program reaches a state that matches each pattern of the corpus: \
                 the pattern lists FLOW.toml declares ([[patterns]] files = \"GLOB\"), or the \
                 list PATTERNS.toml names in their place. A list holds [[pattern]] tables, each an `id`, a `pattern` written as a \
                 rule's left-hand side (pattern = \"<k> s ( s ( zero ) ) ~> _ </k>\") and \
                 optionally `programs`, the programs claimed to hit it, or `expect = \"no\"`, \
                 the claim that none does. Each row of a pattern and a program is `hit` (a run \
                 reaches a matching state, shown), `no` (no run does: the program's whole state \
                 space was explored within the budget, so a claim of it is refuted) or `unknown` \
                 with its cause (a bounded or open run is never `no`). Every pattern is also an \
                 obligation of the corpus, discharged by a witness: the recorded one while it \
                 still hits, else the first claimed program in corpus order that hits, else the \
                 first program in corpus order that hits; the query stops at it unless --full. \
                 With --lock, kink.lock's [query] section records each obligation and its witness."
            }
            Self::Fuzz => {
                "Hole values of a template whose program is a witness of the job: it kills a \
                 mutation, matches or fires a rule, or hits a pattern; kink confirms it."
            }
            Self::Compare => {
                "Whether each [[implementation]] of the manifest ends as the definition does on \
                 every program, under each of its views: equal, different (with the first \
                 difference), could-not-apply or not-compared; and, under a trace view \
                 (kink-implementation/2), whether its record of the [observe] channels agrees \
                 with the definition's at equal indices: equal where both sides close, else \
                 agree-up-to the horizon it names. Only a required view decides the exit status. \
                 A verdict is a test of one build on these programs up to that horizon; it \
                 relates no two definitions."
            }
            Self::Prune => {
                "Which programs of the corpus are redundant: each obligation the corpus \
                 discharges (a mutation killed, a pattern hit, a coverage item covered, a \
                 waiver's evidence read) has another decided discharger. Computed by coverage, \
                 the kill search and the pattern walk in process, each further cell asked only \
                 where a decision needs it (--full: run --full and query --full), never from a \
                 stored document; lists \
                 each program redundant alone with the other dischargers, one set removable \
                 together (built in reverse manifest order), and why each other program is kept \
                 (claimed by a pattern, the only discharger, an unknown cell with no other \
                 discharger, a refuted claim). An unknown never counts as a discharge, so the \
                 report under-states what is prunable, never over-states it. Flows named by \
                 their manifests alone (prune A/FLOW.toml B/FLOW.toml, or a glob), on one corpus \
                 root and each reading the lists its [mutations] lists names, give one report: a \
                 case is redundant only when it is redundant in every flow given. It writes no \
                 lock and edits no file."
            }
            Self::Admit => {
                "What the flow says of each candidate case, a case document under the corpus \
                 root found elsewhere (an implementation-side fuzzer, a person): refused by \
                 today's admission (with its reason), accepted, rejected (with the stage), or \
                 unknown; the obligations its baseline run would newly discharge (coverage's \
                 tier-1 families, waived items' evidence, declared patterns; no flip, which needs \
                 mutant runs), each against the corpus alone; with --mutations, the mutations \
                 it kills and those of them no corpus case kills; with --compare, what the \
                 flow's implementations answer on it, compared with the definition and with \
                 each other as compare compares a case; and each admitted candidate as a case \
                 document fragment carrying provenance = { found_by, reason } from --found-by \
                 and --reason. It writes no case file, lock or committed answer record, and \
                 no cache entry but the implementations' answers --compare caches."
            }
            Self::Accept => {
                "Write the value each case's implementation states under a snapshot projection \
                 (relation = \"snapshot\", or a metric's baseline {metric, value} under kind = \
                 \"metric\"; a host-dependent metric has none) as the case's snapshot, \
                 snapshots/<projection>/<case id>.json beside FLOW.toml: the value compare \
                 judges, from compare's own run of the implementation whose view names the \
                 projection, or, for a metric with source = \"definition\", the count of the \
                 definition's own run on the case, read from its result record as check reads \
                 it (metric = \"channel:NAME\"). Lists each file created or replaced (a file that holds the value is \
                 left as it is), each case with no value (could-not-apply, a failure, a case \
                 compare does not ask), whose file is left as it is, and each stale file, the \
                 snapshot of no case of the projection's domain, which is never removed. The \
                 only command that writes a snapshot; it writes no lock."
            }
            Self::Gc => {
                "Remove superseded cache entries from .kink-flow/ across all stores while keeping \
                 the union of active keys for every named FLOW.toml, report.json, \
                 implementation-answers/ (unless --all or --older-than is passed), and in-flight \
                 .tmp* files younger than one hour."
            }
        }
    }

    /// The verb's options, which a front end passes on to kink-flow's parser and `kink-flow
    /// <verb>` takes, its operands not among them.
    #[must_use]
    pub const fn options(self) -> &'static [VerbOption] {
        match self {
            Self::Check => CHECK_OPTIONS,
            Self::Coverage => COVERAGE_OPTIONS,
            Self::Run => RUN_OPTIONS,
            Self::Report => REPORT_OPTIONS,
            Self::Query => QUERY_OPTIONS,
            Self::Fuzz => FUZZ_OPTIONS,
            Self::Compare => COMPARE_OPTIONS,
            Self::Prune => PRUNE_OPTIONS,
            Self::Admit => ADMIT_OPTIONS,
            Self::Accept => ACCEPT_OPTIONS,
            Self::Gc => GC_OPTIONS,
        }
    }

    /// The section of kink-flow's README that states the verb.
    const fn reference(self) -> &'static str {
        match self {
            Self::Check => "kink-flow check",
            Self::Coverage => "kink-flow coverage",
            Self::Run => "kink-flow run",
            Self::Report => "kink-flow report",
            Self::Query => "Checking a pattern",
            Self::Fuzz => "Killing a survivor with fuzz",
            Self::Compare => "Comparing implementations: kink-flow compare",
            Self::Prune => "Redundant programs: kink-flow prune",
            Self::Admit => "Admitting a case found elsewhere: kink-flow admit",
            Self::Accept => "Accepting snapshots: kink-flow accept",
            Self::Gc => "kink-flow gc",
        }
    }

    /// The operands `kink-flow <verb>` takes before its options.
    pub const fn operands(self) -> &'static str {
        match self {
            Self::Coverage | Self::Report | Self::Compare | Self::Accept => "FLOW.toml",
            Self::Check | Self::Gc => "FLOW.toml [FLOW.toml]...",
            Self::Run => "FLOW.toml MUTATIONS.toml",
            Self::Query => "FLOW.toml [PATTERNS.toml]",
            Self::Fuzz => "FLOW.toml TEMPLATES.toml",
            Self::Prune => "FLOW.toml (MUTATIONS.toml [PATTERNS.toml] | [FLOW.toml]...)",
            Self::Admit => "FLOW.toml FILE...",
        }
    }

    /// The document of this verb for a manifest that does not decode: the specification refused
    /// at stage `manifest` with the error, under the verb's schema (`fuzz`: its input refusal).
    /// A run's document also names its schedule, which only the parsed command knows
    /// ([`FlowCommand::manifest_refused`]).
    #[must_use]
    pub fn manifest_refused(self, error: &ManifestError) -> Value {
        let schema = match self {
            Self::Check => return manifest_refused(error),
            Self::Fuzz => return crate::fuzz::input_refused("FLOW.toml", error),
            Self::Prune => return crate::prune::manifest_refused(error),
            Self::Coverage => crate::coverage::COVERAGE_SCHEMA,
            Self::Run => crate::report::RUN_SCHEMA,
            Self::Report => crate::report::MISSING_SCHEMA,
            Self::Query => crate::query::QUERY_SCHEMA,
            Self::Compare => crate::compare::COMPARE_SCHEMA,
            Self::Admit => crate::candidates::ADMIT_SCHEMA,
            Self::Accept => crate::accept::ACCEPT_SCHEMA,
            Self::Gc => crate::gc::GC_SCHEMA,
        };
        // Under the Z3 profile the document names the build (`crate::with_z3_build`), as every
        // document of every verb does; a refused `coverage` or `run` document is also rendered
        // (`--output verdicts`), and its rendering names it.
        let mut document = manifest_refused(error);
        document["schema"] = json!(schema);
        document
    }

    /// What the thread that runs the verb is named in a panic's message.
    const fn task(self) -> &'static str {
        match self {
            Self::Check => "admission",
            Self::Coverage => "coverage",
            Self::Run => "run",
            Self::Report => "report",
            Self::Query => "query",
            Self::Fuzz => "fuzz",
            Self::Compare => "compare",
            Self::Prune => "prune",
            Self::Admit => "admit",
            Self::Accept => "accept",
            Self::Gc => "gc",
        }
    }
}

/// How a front end spells its commands in the next steps documents give ("run `kink-flow coverage
/// --verify`", "run `krs kink coverage --verify`"). A front end implements it with whatever
/// selects the corpus it runs on (a package path, a definition facet), so that a next step
/// reproduces the step for that corpus; kink-flow's own is [`KinkFlowSpelling`]. The texts a
/// document appends, such as ` --verify` or ` --only ID`, are the verb's own options, so both
/// methods end where the verb's options may start.
pub trait CommandSpelling: Sync {
    /// The command that runs `verb` on this corpus, its operands and selection included
    /// (`kink-flow run FLOW.toml MUTATIONS.toml`; `krs kink run --definition main`).
    fn command(&self, verb: Verb) -> String;

    /// The command that runs `verb`, as a text that names it in passing gives it (`kink-flow
    /// run`); the front end's selection is part of it as of [`Self::command`]. By default
    /// [`Self::command`].
    fn verb(&self, verb: Verb) -> String {
        self.command(verb)
    }

    /// The command that runs `run` on this corpus over the mutation list at `mutations`, with the
    /// cache directory `cache` when one was named, so that the run judges the list another
    /// command (`fuzz --kill`) read and writes the document that command reads. By default
    /// [`Self::command`] of `run` with `--mutations` and `--cache`.
    fn run_list(&self, mutations: &Path, cache: Option<&Path>) -> String {
        format!(
            "{} --mutations {}{}",
            self.command(Verb::Run),
            shell_word(&mutations.display().to_string()),
            cache_option(cache)
        )
    }
}

/// ` --cache DIR` for a named cache directory, empty otherwise.
#[must_use]
pub fn cache_option(cache: Option<&Path>) -> String {
    cache.map_or_else(String::new, |cache| {
        format!(" --cache {}", shell_word(&cache.display().to_string()))
    })
}

/// `word` as a shell reads it back: unchanged when it has no character a shell treats
/// specially, single-quoted otherwise.
#[must_use]
pub fn shell_word(word: &str) -> String {
    let plain = !word.is_empty()
        && word
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "-_./:=@+,%".contains(c));
    if plain {
        word.to_owned()
    } else {
        format!("'{}'", word.replace('\'', r"'\''"))
    }
}

/// kink-flow's own spelling: `kink-flow <verb>` with the verb's operands ([`Verb::operands`]),
/// and without them where a text names the verb in passing.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct KinkFlowSpelling;

impl CommandSpelling for KinkFlowSpelling {
    fn command(&self, verb: Verb) -> String {
        format!("{} {}", self.verb(verb), verb.operands())
    }

    fn verb(&self, verb: Verb) -> String {
        format!("kink-flow {}", verb.as_str())
    }

    /// `kink-flow run FLOW.toml MUTATIONS`, the list given as `run`'s operand.
    fn run_list(&self, mutations: &Path, cache: Option<&Path>) -> String {
        format!(
            "kink-flow run FLOW.toml {}{}",
            shell_word(&mutations.display().to_string()),
            cache_option(cache)
        )
    }
}

/// What a command prints.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OutputFormat {
    /// The JSON document.
    #[default]
    Json,
    /// Compact machine-readable JSON of a `coverage` document omitting per-item program-ID arrays
    /// ([`crate::coverage::compact`]).
    SummaryJson,
    /// The deterministic rendering of a `coverage` or `run` document ([`crate::verdicts`]).
    Verdicts,
    /// The summary of a `coverage` document for a reader ([`crate::coverage::text`]).
    Text,
}

/// The files a verb reads besides the manifest, as the front end finds them: kink-flow's
/// operands (`run`'s mutation list, `query`'s patterns, `fuzz`'s templates), or a front end's
/// layout. A verb's own flag (`--mutations`, `--patterns`) takes precedence over a file given
/// here. A pattern list given here or by `--patterns` replaces the patterns the manifest declares
/// (`[[patterns]]`, [`crate::pattern::declared_patterns`]); `None` asks those.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CommandFiles {
    pub mutations: Option<PathBuf>,
    pub patterns: Option<PathBuf>,
    pub templates: Option<PathBuf>,
}

/// The ids a list holds, as a usage error names them: the first few, and how many more.
fn ids<'a>(ids: impl Iterator<Item = &'a str>) -> String {
    const SHOWN: usize = 6;
    let ids = ids.collect::<Vec<_>>();
    match ids.len() {
        0 => "it has none".to_owned(),
        count if count <= SHOWN => format!("it has {}", ids.join(", ")),
        count => format!(
            "it has {}, and {} more",
            ids[..SHOWN].join(", "),
            count - SHOWN
        ),
    }
}

/// One parsed command ([`FlowCommand::parse`]).
#[derive(Clone, Debug)]
pub enum FlowCommand {
    Check(CheckOptions),
    Coverage {
        options: CoverageOptions,
        output: OutputFormat,
        /// `--progress`: a line on stderr as coverage passes its phases, baselines, and condition
        /// flips ([`FrontEnd::progress`]), which the command line also prints when stderr is a
        /// terminal.
        progress: bool,
    },
    Run {
        mutations: PathBuf,
        options: RunOptions,
        mode: RunMode,
        output: OutputFormat,
        /// `--progress`: a line on stderr as the run passes each program's baseline and each
        /// mutation ([`FrontEnd::progress`]), which the command line also prints when stderr is
        /// a terminal.
        progress: bool,
    },
    Report {
        options: ReportOptions,
        output: OutputFormat,
    },
    Query {
        /// The pattern list the command line names, which replaces the patterns the manifest
        /// declares; `None` asks those ([`crate::pattern::declared_patterns`]).
        patterns: Option<PathBuf>,
        options: QueryOptions,
        /// `--progress`, as `run`'s.
        progress: bool,
    },
    Fuzz {
        templates: PathBuf,
        request: FuzzRequest,
    },
    Compare {
        options: crate::compare::CompareOptions,
        output: OutputFormat,
        /// `--progress`, as `run`'s.
        progress: bool,
    },
    Prune {
        /// The mutation list; `None` (a front end's layout with none) skips the family.
        mutations: Option<PathBuf>,
        /// The pattern list, in place of the patterns the manifest declares; `None` asks those,
        /// and skips the family where the manifest declares none.
        patterns: Option<PathBuf>,
        options: crate::prune::PruneOptions,
        output: OutputFormat,
        /// `--progress`, as `run`'s.
        progress: bool,
    },
    Admit(crate::candidates::AdmitOptions),
    Accept {
        options: crate::accept::AcceptOptions,
        output: OutputFormat,
    },
    Gc {
        options: crate::gc::GcOptions,
        output: OutputFormat,
    },
}

impl FlowCommand {
    /// Parse `verb`'s `options` exactly as `kink-flow <verb>` does, with the files `files` gives:
    /// each file must exist, and each id `--only`, `--kill`, `--pattern` and `--template` names
    /// must be one of its list when the list decodes (a list that does not decode is the
    /// command's refusal, not a usage error). The error is the usage message.
    pub fn parse(verb: &str, files: CommandFiles, options: &[String]) -> Result<Self, String> {
        let verb = Verb::parse(verb).ok_or_else(|| {
            Verb::retired(verb).unwrap_or_else(|| format!("unknown command {verb:?}"))
        })?;
        let not_found = |path: &Path| format!("{} is not a file or directory", path.display());
        let not_file = |path: &Path| format!("{} is not a file", path.display());
        match verb {
            Verb::Check => {
                let mut options = check_options(options)?;
                options.mutations = options.mutations.or(files.mutations);
                if let Some(list) = options.mutations.as_ref().filter(|list| !list.exists()) {
                    return Err(not_found(list));
                }
                Ok(Self::Check(options))
            }
            Verb::Coverage => {
                let (options, output, progress) = coverage_options(options)?;
                Ok(Self::Coverage {
                    options,
                    output,
                    progress,
                })
            }
            Verb::Run => {
                let (options, mode, output, progress) = run_options(options)?;
                // A baselines-only run reads no list: one given (a front end's layout gives its
                // own) is kept unread, and none is the empty path, which nothing reads.
                let mutations = if mode == RunMode::BaselinesOnly {
                    files.mutations.unwrap_or_default()
                } else {
                    let mutations = files.mutations.ok_or("run needs a mutation list")?;
                    if !mutations.exists() {
                        return Err(not_found(&mutations));
                    }
                    only_listed(&mutations, &options.only).map_err(|error| {
                        // The ids are the candidate list's, not the command line's.
                        match &options.candidates {
                            Some(listed) => error.replacen(
                                "--only",
                                &format!("--candidates {} lists", listed.path.display()),
                                1,
                            ),
                            None => error,
                        }
                    })?;
                    mutations
                };
                Ok(Self::Run {
                    mutations,
                    options,
                    mode,
                    output,
                    progress,
                })
            }
            Verb::Report => {
                let (options, output) = report_options(options)?;
                Ok(Self::Report { options, output })
            }
            Verb::Query => {
                let patterns = files.patterns;
                if let Some(path) = patterns.as_ref().filter(|path| !path.is_file()) {
                    return Err(not_file(path));
                }
                let (options, progress) = query_options(options)?;
                // The manifest's patterns are read when the command runs, which checks `--only`
                // against them ([`only_refused`]).
                if let Some(patterns) = &patterns
                    && let Ok(list) = PatternList::read(patterns)
                    && let Some(id) = options
                        .only
                        .iter()
                        .find(|id| !list.patterns.iter().any(|p| &p.id == *id))
                {
                    return Err(format!(
                        "--only {id}: no pattern of {} has this id ({})",
                        patterns.display(),
                        ids(list.patterns.iter().map(|p| p.id.as_str()))
                    ));
                }
                Ok(Self::Query {
                    patterns,
                    options,
                    progress,
                })
            }
            Verb::Fuzz => {
                let templates = files
                    .templates
                    .clone()
                    .ok_or("fuzz needs a template list")?;
                if !templates.is_file() {
                    return Err(not_file(&templates));
                }
                let request = fuzz_options(options, &files)?;
                match &request.job {
                    FuzzJobRequest::Kill {
                        mutations: list, ..
                    } if !list.exists() => return Err(not_found(list)),
                    FuzzJobRequest::Pattern {
                        patterns: Some(file),
                        ..
                    } if !file.is_file() => {
                        return Err(not_file(file));
                    }
                    _ => {}
                }
                if let Ok(list) = TemplateList::read(&templates)
                    && list.get(&request.template).is_none()
                {
                    return Err(format!(
                        "--template {}: no template of {} has this id ({})",
                        request.template,
                        templates.display(),
                        ids(list.templates.iter().map(|t| t.id.as_str()))
                    ));
                }
                if let FuzzJobRequest::Kill {
                    mutation,
                    mutations,
                } = &request.job
                    && let Ok(list) = MutationList::read(mutations)
                    && !list.mutations.iter().any(|m| &m.id == mutation)
                {
                    // The list may be a front end's default, not the one the last run judged:
                    // the message names it, and the option that names another.
                    return Err(format!(
                        "--kill {mutation}: no mutation of {} has this id ({}); --mutations \
                         names the list to read",
                        mutations.display(),
                        ids(list.mutations.iter().map(|m| m.id.as_str()))
                    ));
                }
                if let FuzzJobRequest::Pattern {
                    id,
                    patterns: Some(patterns),
                } = &request.job
                    && let Ok(list) = PatternList::read(patterns)
                    && !list.patterns.iter().any(|p| &p.id == id)
                {
                    return Err(format!(
                        "--pattern {id}: no pattern of {} has this id ({})",
                        patterns.display(),
                        ids(list.patterns.iter().map(|p| p.id.as_str()))
                    ));
                }
                Ok(Self::Fuzz { templates, request })
            }
            Verb::Compare => {
                let (options, output, progress) = compare_options(options)?;
                if let Some(path) = options.summary.as_ref().filter(|path| !path.is_file()) {
                    return Err(not_file(path));
                }
                Ok(Self::Compare {
                    options,
                    output,
                    progress,
                })
            }
            Verb::Prune => {
                if let Some(list) = files.mutations.as_ref().filter(|list| !list.exists()) {
                    return Err(not_found(list));
                }
                if let Some(path) = files.patterns.as_ref().filter(|path| !path.is_file()) {
                    return Err(not_file(path));
                }
                let (options, output, progress) = prune_options(options)?;
                Ok(Self::Prune {
                    mutations: files.mutations,
                    patterns: files.patterns,
                    options,
                    output,
                    progress,
                })
            }
            Verb::Admit => {
                let options = admit_options(options)?;
                if options.candidates.is_empty() {
                    return Err("admit needs a FILE, a case document of a candidate".to_owned());
                }
                if let Some(file) = options
                    .candidates
                    .iter()
                    .chain(&options.mutations)
                    .find(|file| !file.is_file())
                {
                    return Err(not_file(file));
                }
                if let Some(mutations) = &options.mutations {
                    only_listed(mutations, &options.only)?;
                }
                Ok(Self::Admit(options))
            }
            Verb::Accept => {
                let (options, output) = accept_options(options)?;
                if options.projection.is_empty() {
                    return Err(
                        "accept needs --projection NAME, the snapshot projection to accept"
                            .to_owned(),
                    );
                }
                Ok(Self::Accept { options, output })
            }
            Verb::Gc => {
                let (options, output) = gc_options(options)?;
                Ok(Self::Gc { options, output })
            }
        }
    }

    /// The command's verb.
    #[must_use]
    pub const fn verb(&self) -> Verb {
        match self {
            Self::Check(_) => Verb::Check,
            Self::Coverage { .. } => Verb::Coverage,
            Self::Run { .. } => Verb::Run,
            Self::Report { .. } => Verb::Report,
            Self::Query { .. } => Verb::Query,
            Self::Fuzz { .. } => Verb::Fuzz,
            Self::Compare { .. } => Verb::Compare,
            Self::Prune { .. } => Verb::Prune,
            Self::Admit(_) => Verb::Admit,
            Self::Accept { .. } => Verb::Accept,
            Self::Gc { .. } => Verb::Gc,
        }
    }

    /// For a command that reads a projection's domain membership (`run`, `compare`, `prune`,
    /// `accept`), the cache directory it was given (`None`: the default); `None` for every other
    /// command, which resolves no behavioral domain ([`crate::domain`]).
    #[must_use]
    pub fn domain_cache(&self) -> Option<Option<&Path>> {
        match self {
            Self::Run { options, mode, .. }
                if *mode != RunMode::BaselinesOnly && options.from.is_empty() =>
            {
                Some(options.cache.as_deref())
            }
            Self::Compare { options, .. } => Some(options.cache.as_deref()),
            Self::Prune { options, .. } => Some(options.cache.as_deref()),
            Self::Accept { options, .. } => Some(options.cache.as_deref()),
            _ => None,
        }
    }

    /// The lock the command reads and writes (`--lock FILE`), for `run` and `coverage`.
    #[must_use]
    pub fn lock(&self) -> Option<&Path> {
        match self {
            Self::Coverage { options, .. } => options.lock.as_deref(),
            Self::Run { options, .. } => options.lock.as_deref(),
            Self::Compare { options, .. } => options.lock.as_deref(),
            _ => None,
        }
    }

    /// State, for a `prune`, whether each list it reads is its corpus's own (a front end's layout
    /// knowledge, [`crate::prune::PruneOptions::corpus_lists`]), which its document names. Another
    /// verb is left as it is.
    pub fn set_corpus_lists(&mut self, lists: crate::prune::CorpusLists) {
        if let Self::Prune { options, .. } = self {
            options.corpus_lists = Some(lists);
        }
    }

    /// The command's document for a manifest that does not decode ([`Verb::manifest_refused`]).
    /// A run's names the command's `schedule` and a null `matrix`, as every run document does,
    /// so that a refusal under `--full` reads as a full run's, whichever input was refused
    /// ([`mutation_list_refused`]).
    #[must_use]
    pub fn manifest_refused(&self, error: &ManifestError) -> Value {
        let mut document = self.verb().manifest_refused(error);
        if let Self::Run { options, .. } = self {
            document["schedule"] = json!(crate::search::schedule_name(options.schedule));
            document["matrix"] = Value::Null;
            document["lock"] = refused_lock(options);
        }
        document
    }

    /// What the command prints: `--output` of `coverage`, `run` and `report`, the JSON document
    /// otherwise.
    #[must_use]
    pub const fn output(&self) -> OutputFormat {
        match self {
            Self::Coverage { output, .. }
            | Self::Run { output, .. }
            | Self::Report { output, .. }
            | Self::Compare { output, .. }
            | Self::Prune { output, .. }
            | Self::Accept { output, .. }
            | Self::Gc { output, .. } => *output,
            _ => OutputFormat::Json,
        }
    }

    /// Whether a command line prints the command's progress on stderr ([`FrontEnd::progress`]):
    /// a `coverage`, `run`, `query`, `compare` (without `--summary`), `prune` or `admit` given
    /// `--progress`, or one whose stderr is a terminal, where someone watches a run that can take
    /// minutes. A run whose stderr is read by a program (a CI step, an agent, a recorded output)
    /// reports progress only when asked, so what it reads stays the refusals and notes alone.
    #[must_use]
    pub fn shows_progress(&self) -> bool {
        match self {
            Self::Coverage { progress, .. }
            | Self::Run { progress, .. }
            | Self::Query { progress, .. }
            | Self::Prune { progress, .. } => *progress || std::io::stderr().is_terminal(),
            Self::Compare {
                options, progress, ..
            } => options.summary.is_none() && (*progress || std::io::stderr().is_terminal()),
            Self::Admit(options) => options.progress || std::io::stderr().is_terminal(),
            _ => false,
        }
    }
}

/// What a front end adds to a command ([`dispatch`]).
pub struct FrontEnd<'a> {
    /// How next steps spell the front end's commands.
    pub spelling: &'a dyn CommandSpelling,
    /// The mutations the front end refused before kink-flow resolved them, by id, each with the
    /// refusal its row shows (reason [`crate::InvalidReason::External`] for a check of the front
    /// end's own). `run` gives each the row of a mutation that does not resolve and runs nothing
    /// for it; `check --mutations` adds the refusal to its row; a `fuzz` kill job of one is
    /// refused. An id that is not in the list is ignored.
    pub refused: BTreeMap<String, InvalidMutation>,
    /// Applied to the document before it is returned, and, for `run`, before each write of the
    /// report, so that `report` prints what `run` printed. It must be idempotent: `report`
    /// applies it again to the document `run` stored.
    pub annotate: Option<&'a (dyn Fn(&mut Value) + Sync)>,
    /// Where `run` reports its progress, one line at a time, without a trailing newline: before
    /// the baseline update, how many programs and mutations the run has; as the specification's
    /// admission starts, and as the baseline runner's preparation starts; as each program's
    /// baseline row is decided, its place, its id, its class and whether its record was stored
    /// ([`crate::results::update_results`]); before the list is resolved, how many mutations it
    /// has; then, as each selected mutation's row is decided, its place, its id and its status
    /// ([`crate::search::run_front`]). `admit` reports as its tier-1 coverage starts, and with
    /// `--mutations` as the corpus's kill search and each candidate's run start, each run then
    /// reporting its rows as `run` does ([`crate::candidates`]).
    /// Under `--jobs`, `run` also reports each ended job of the live baseline runs with the
    /// jobs ended and stored, its rate and an estimate, and a heartbeat at least every minute
    /// while they run (`results::update_results_with`); those read the clock.
    /// `run` also reports each finished slice of a live call with its rate and an estimate,
    /// a heartbeat at least every minute while a slice runs, and the run's rate after each
    /// mutation's line (`crate::search`'s progress module); those read the clock. The other
    /// lines are functions of the corpus and the cache. Nothing else reads them; the document is
    /// the same with or without them. `None` reports nothing.
    pub progress: Option<&'a (dyn Fn(&str) + Sync)>,
    /// The condition flips the front end derives from the definition's source, which `coverage`
    /// runs as its flips family under tier 2 ([`crate::flips`]), or why it derives none.
    /// kink-flow's own front end reads K alone, so it derives none
    /// ([`crate::flips::DERIVES_NONE`]).
    pub derived: Derived<'a>,
    /// How the front end resolves the function and the cells a `[[coverage.invariant]]` names to
    /// the definition's KORE symbol and cell paths, which `coverage` checks a waived item's
    /// invariant with ([`crate::coverage::InvariantResolver`]); `None` for a front end that
    /// resolves none, whose corpus `coverage` refuses where it declares an invariant
    /// (`invariant-unsupported-front-end`). kink-flow's own front end reads K, so it resolves the
    /// function by its K label and the cells by their K names
    /// ([`crate::coverage::KInvariants`]).
    pub invariants: Option<&'a (dyn crate::coverage::InvariantResolver + Sync)>,
    /// The front end's cell vocabulary, in which `compare` gives an implementation the start and
    /// reads its end, and the comparison of an end under a view ([`crate::compare::Vocabulary`]);
    /// `None` for a front end with none. kink-flow's own front end reads K terms, which have no
    /// typed values: `compare` then compares a K flow's implementations by acceptance, metrics
    /// and K cells stated as K text, and refuses any other (stage `implementation`, reason
    /// `unsupported-front-end`; `crate::own_vocabulary`).
    pub implementations: Option<&'a (dyn crate::compare::Vocabulary + Sync)>,
    /// The patterns of each `[[patterns]] krs` package of the manifest, which a front end that
    /// compiles KRS provides ([`crate::pattern::KrsPatternPackages`]), and which `query` and a
    /// `fuzz` pattern job ask in that entry's place ([`crate::pattern::declared_patterns`]),
    /// asking it for a package only when they read the declared patterns; `None` for a front end
    /// that compiles none, whose corpus with such an entry those commands refuse. kink-flow's own
    /// front end reads K pattern lists only.
    pub krs_patterns: Option<&'a dyn crate::pattern::KrsPatternPackages>,
    /// The pattern list the front end's layout names for a corpus whose manifest declares no
    /// `[[patterns]]` (krs: the corpus's `PATTERNS.toml`, where it exists): the list `query`
    /// reads by default there, which a projection's behavioral domain reads in every command
    /// (`crate::domain`); `None` for a front end with no layout list, such as kink-flow's own.
    pub layout_patterns: Option<&'a Path>,
}

impl Default for FrontEnd<'_> {
    /// kink-flow's own: its spelling, nothing refused, no annotation, invariants named in K.
    fn default() -> Self {
        Self {
            spelling: &KinkFlowSpelling,
            refused: BTreeMap::new(),
            annotate: None,
            progress: None,
            derived: Derived::default(),
            invariants: Some(&crate::coverage::KInvariants),
            implementations: None,
            krs_patterns: None,
            layout_patterns: None,
        }
    }
}

impl std::fmt::Debug for FrontEnd<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FrontEnd")
            .field("spelling", &self.spelling.command(Verb::Run))
            .field("refused", &self.refused)
            .field("annotate", &self.annotate.map(|_| ".."))
            .field("progress", &self.progress.map(|_| ".."))
            .field("derived", &self.derived)
            .field("invariants", &self.invariants.map(|_| ".."))
            .field("implementations", &self.implementations.map(|_| ".."))
            .field("krs_patterns", &self.krs_patterns.map(|_| ".."))
            .field("layout_patterns", &self.layout_patterns)
            .finish()
    }
}

impl FrontEnd<'_> {
    /// Where the flow's pattern list is found beside the manifest's `[[patterns]]`
    /// ([`crate::domain::PatternSources`]).
    #[must_use]
    pub fn pattern_sources(&self) -> crate::domain::PatternSources<'_> {
        crate::domain::PatternSources {
            layout: self.layout_patterns,
            krs: self.krs_patterns,
        }
    }

    pub(crate) fn annotated(&self, mut document: Value) -> Value {
        if let Some(annotate) = self.annotate {
            annotate(&mut document);
        }
        document
    }

    /// Add each refused mutation's refusal to its row of `checked`.
    fn refuse(&self, checked: &mut CorpusMutationCheck) {
        let Some(mutations) = checked.mutations.as_mut() else {
            return;
        };
        for row in &mut mutations.rows {
            if let Some(refusal) = self.refused.get(&row.id) {
                row.findings.push(Finding::refused(
                    refusal.reason.as_str(),
                    refusal.edit,
                    None,
                    refusal.detail.clone(),
                    Some(refusal.reason.next_step().to_owned()),
                ));
            }
        }
    }
}

/// Run `command` on `manifest` on the large stack kink's definitions need ([`on_stack`];
/// `report`, which loads no definition, on the calling thread): the document and the exit status,
/// or the message of the command's thread panicking.
pub fn dispatch(
    manifest: FlowManifest,
    command: FlowCommand,
    front: FrontEnd<'_>,
) -> Result<(Value, u8), String> {
    let verb = command.verb();
    if verb == Verb::Report {
        return Ok(run_command(&manifest, &command, &front));
    }
    on_stack(|| run_command(&manifest, &command, &front))
        .ok_or_else(|| format!("the {} thread panicked", verb.task()))
}

/// Run `command` on `manifest` on the calling thread, which must have the stack kink's
/// definitions need ([`dispatch`] provides it): the document and the exit status of
/// `kink-flow <verb>`.
pub fn run_command(
    manifest: &FlowManifest,
    command: &FlowCommand,
    front: &FrontEnd<'_>,
) -> (Value, u8) {
    // `compare --summary` reads the saved document alone: no domain, cache, run or lock.
    if let FlowCommand::Compare { options, .. } = command
        && let Some(path) = &options.summary
    {
        return crate::compare::summary::command(path);
    }
    // A projection's behavioral domain is resolved once, before the command reads it, by every
    // command that reads membership (`crate::domain`). For `run` and `prune`, scope resolution to
    // the exact programs the command will evaluate (selected IDs under `--program`/`--programs-from`,
    // otherwise verification-scoped programs) so `scope = "compare"` entries never trigger
    // unneeded baseline runs.
    let resolved = match command.domain_cache() {
        Some(cache) => {
            let result = match command {
                FlowCommand::Prune { options, .. } => {
                    crate::domain::resolve_for_verification_with(
                        manifest,
                        front.pattern_sources(),
                        cache,
                        options.jobs,
                        options.memory_reserve_kib,
                    )
                }
                FlowCommand::Run { options, mode, .. } if options.selects_programs() => {
                    match crate::search::program_selection(manifest, options, *mode) {
                        Ok(Some(ids)) => crate::domain::resolve_for_ids(
                            manifest,
                            &ids,
                            front.pattern_sources(),
                            cache,
                            options.poll_floor,
                        ),
                        Ok(None) | Err(_) => Ok(None),
                    }
                }
                FlowCommand::Run { options, .. } => crate::domain::resolve_for_verification_with(
                    manifest,
                    front.pattern_sources(),
                    cache,
                    options.jobs,
                    options.memory_reserve_kib,
                ),
                FlowCommand::Compare { options, .. } if options.selects_programs() => {
                    match crate::compare::program_selection(manifest, options) {
                        Ok(Some(ids)) => crate::domain::resolve_for_ids(
                            manifest,
                            &ids,
                            front.pattern_sources(),
                            cache,
                            None,
                        ),
                        Ok(None) | Err(_) => Ok(None),
                    }
                }
                _ => crate::domain::resolve(manifest, front.pattern_sources(), cache),
            };
            match result {
                Ok(resolved) => resolved,
                Err(error) => {
                    let mut document = command.manifest_refused(&error);
                    if document["lock"].is_null()
                        && let Some(path) = command.lock()
                    {
                        document["lock"] = crate::lock::not_written(path, "refused");
                    }
                    return (front.annotated(document), EXIT_UNASKED);
                }
            }
        }
        None => None,
    };
    let manifest = resolved.as_ref().unwrap_or(manifest);
    let (document, status) = match command {
        FlowCommand::Check(options) => match &options.mutations {
            None => with_implementations(manifest, front, check_admission(manifest, options)),
            Some(path) => {
                let mut checked = check_corpus_mutations(
                    manifest,
                    MutationList::read(path),
                    options.cache.as_deref(),
                );
                crate::check::with_flows(manifest, &options.with, &mut checked.admission);
                front.refuse(&mut checked);
                with_implementations(
                    manifest,
                    front,
                    check_mutations_document(&checked, front.spelling),
                )
            }
        },
        FlowCommand::Coverage { options, .. } => {
            let (document, ok) = crate::coverage::command(manifest, options, front);
            let status = completed(coverage_status(&document), ok);
            (document, status)
        }
        FlowCommand::Run {
            mutations,
            options,
            mode,
            ..
        } => {
            // A baselines-only run reads no list, so it checks none against the flow: neither
            // a mutation's `expect` nor a mutation waiver (the document names them unchecked).
            if *mode == RunMode::BaselinesOnly {
                let (document, ok) = crate::search::run_front(
                    manifest,
                    &MutationList::default(),
                    options,
                    *mode,
                    front,
                );
                let status = completed(run_status(&document), ok);
                return (document, status);
            }
            // `--from`: compose the lock from runs of the list's parts, running nothing.
            if !options.from.is_empty() {
                let (document, ok) = crate::compose::command(manifest, mutations, options);
                let status = if document["refused"].is_string() {
                    EXIT_UNASKED
                } else {
                    completed(lock_status(&document), ok)
                };
                return (document, status);
            }
            // `run_front` annotates every document it writes and returns.
            return match MutationList::read(mutations)
                .and_then(|list| list.check_flow(manifest).map(|()| list))
            {
                Err(error) => {
                    let mut document = mutation_list_refused(&error.to_string(), options.schedule);
                    document["lock"] = refused_lock(options);
                    (front.annotated(document), EXIT_UNASKED)
                }
                Ok(list) => {
                    let (document, ok) =
                        crate::search::run_front(manifest, &list, options, *mode, front);
                    let status = completed(run_status(&document), ok);
                    (document, status)
                }
            };
        }
        FlowCommand::Report { options, .. } => {
            let (document, ok) = crate::report::report_spelled(manifest, options, front.spelling);
            let status = if ok {
                run_status(&document)
            } else {
                EXIT_UNASKED
            };
            (document, status)
        }
        FlowCommand::Query {
            patterns, options, ..
        } => match crate::pattern::declared_patterns(
            manifest,
            patterns.as_deref(),
            front.krs_patterns,
        )
        .and_then(|list| only_refused(&list, &options.only).map(|()| list))
        {
            Err(error) => {
                let verification;
                let named_manifest = if manifest.has_compare_only_programs() {
                    verification = manifest.verification_manifest();
                    &verification
                } else {
                    manifest
                };
                let mut document =
                    crate::query::named(named_manifest, pattern_list_refused(&error));
                if let Some(path) = &options.lock {
                    document["lock"] = crate::lock::not_written(path, "refused");
                }
                (document, EXIT_UNASKED)
            }
            Ok(list) => {
                let (document, ok) =
                    crate::query::query_with_progress(manifest, &list, options, front.progress);
                let status = completed(query_status(&document), ok);
                (document, status)
            }
        },
        FlowCommand::Fuzz { templates, request } => {
            fuzz_command(manifest, templates, request, front)
        }
        FlowCommand::Compare { options, .. } if options.fill => {
            crate::compare::fill::command_with_progress(
                manifest,
                options,
                front
                    .implementations
                    .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary),
                front.progress,
            )
        }
        FlowCommand::Compare { options, .. } => {
            let document = crate::compare::command_with_progress(
                manifest,
                options,
                front
                    .implementations
                    .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary),
                front.progress,
            );
            let status = crate::compare::compare_status(&document);
            (document, status)
        }
        FlowCommand::Prune {
            mutations,
            patterns,
            options,
            ..
        } => crate::prune::command(
            manifest,
            mutations.as_deref(),
            patterns.as_deref(),
            options,
            front,
        ),
        FlowCommand::Admit(options) => crate::candidates::command(manifest, options, front),
        FlowCommand::Accept { options, .. } => crate::accept::command(
            manifest,
            options,
            front
                .implementations
                .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary),
        ),
        FlowCommand::Gc { options, .. } => crate::gc::command(manifest, options),
    };
    let mut document = front.annotated(document);
    if matches!(command, FlowCommand::Coverage { .. }) {
        // A front end's annotation may rebuild the items it adds, each with the status its
        // records give (krs's field values); deriving again restores what the derived part
        // decides of them, such as a waived item's status. Both steps are idempotent.
        crate::coverage::derive(&mut document, front.spelling);
    }
    (document, status)
}

/// The status of two parts whose statuses are `left` and `right`: the one that comes first of
/// [`EXIT_UNASKED`], [`EXIT_NO`], [`EXIT_UNANSWERED`] and [`EXIT_YES`]. A part that could not be
/// asked leaves the whole answer incomplete, a finding stands whatever else has no answer, and
/// the whole is a yes only when every part is. A status that is none of the four counts as
/// [`EXIT_UNASKED`].
#[must_use]
pub const fn exit_join(left: u8, right: u8) -> u8 {
    const fn rank(status: u8) -> u8 {
        match status {
            EXIT_YES => 0,
            EXIT_UNANSWERED => 1,
            EXIT_NO => 2,
            _ => 3,
        }
    }
    const fn normal(status: u8) -> u8 {
        match status {
            EXIT_YES | EXIT_NO | EXIT_UNASKED | EXIT_UNANSWERED => status,
            _ => EXIT_UNASKED,
        }
    }
    let (left, right) = (normal(left), normal(right));
    if rank(left) >= rank(right) {
        left
    } else {
        right
    }
}

/// `status`, the status a command's document gives, joined with [`EXIT_UNASKED`] when the command
/// reports a failure (`ok` false) its status does not show. The status functions read every
/// failure a document records (a refusal, a failed run or search, and a record or report the
/// command could not write, a row's `cache_error`), so `ok` is false with [`EXIT_NO`] only for
/// the finding itself (a `--verify` mismatch), and the join is a guard for a failure a document
/// would not record.
pub(crate) const fn completed(status: u8, ok: bool) -> u8 {
    if ok || matches!(status, EXIT_NO | EXIT_UNASKED) {
        status
    } else {
        exit_join(status, EXIT_UNASKED)
    }
}

/// Whether a document's specification is refused (`spec.outcome`).
fn spec_refused(document: &Value) -> bool {
    document["spec"]["outcome"] == "refused"
}

/// The status of a row's expectation in `command`, the check `check`
/// ([`crate::determination`]): a case's (`expectation`, `crate::expect`), a mutation's
/// (`mutation-expectation`, `crate::report::mutation_expectation`) or a pattern's
/// (`pattern-expectation`). Each is asserted, so holds is [`EXIT_YES`], does-not-hold [`EXIT_NO`] (a
/// finding: about the specification against the reference the case was written from, or about
/// the corpus or the definition against what the mutation claims of them), inconclusive
/// [`EXIT_UNANSWERED`], waived [`EXIT_YES`]; [`EXIT_YES`] for a row without one. A waiver whose
/// check holds has lapsed (`waiver.outcome = "lapsed"`): [`EXIT_NO`].
fn expectation_status(check: &str, command: &str, row: &Value) -> u8 {
    if crate::expect::lapsed(&row["expectation"]) {
        return EXIT_NO;
    }
    row["expectation"]["verdict"]
        .as_str()
        .and_then(|word| crate::determination::status(check, command, word))
        .unwrap_or(EXIT_YES)
}

/// The status of a program row's finding about its ends' declared classes (`declared_end`,
/// `crate::expect::with_declared`) under `command`: [`EXIT_NO`] for an end in no declared class
/// the case does not expect (`undeclared-end`: the definition does not account for the end) and
/// [`EXIT_UNANSWERED`] for a class not decided (`end-undecided`) when `command` asserts the check
/// (`coverage` and `run --baselines-only`); [`EXIT_UNASKED`] for ends of both classes at one state
/// (`end-classes-overlap`: the definition contradicts itself, which its author must fix) or an
/// incomplete end with no ticket (`unticketed-end`) under every stake (`not_run`); [`EXIT_YES`]
/// for a row without one.
fn declared_status(command: &str, row: &Value) -> u8 {
    row["declared_end"]["finding"]
        .as_str()
        .and_then(|word| crate::determination::status("declared-end", command, word))
        .unwrap_or(EXIT_YES)
}

/// Whether a row reports a record the command could not write (`cache_error`), which fails the
/// command ([`EXIT_UNASKED`]: fix the cache directory): every `cache_error` but
/// [`crate::results::RESULT_CACHE_NO_BUILD`], which says only that no result record is written
/// when kink's build identity is unknown, and leaves the answer and the command whole.
fn record_unwritten(row: &Value) -> bool {
    row["cache_error"]
        .as_str()
        .is_some_and(|error| error != crate::results::RESULT_CACHE_NO_BUILD)
}

/// [`EXIT_UNASKED`] for a row that reports an unwritten record ([`record_unwritten`]), else
/// [`EXIT_YES`].
fn record_status(row: &Value) -> u8 {
    if record_unwritten(row) {
        EXIT_UNASKED
    } else {
        EXIT_YES
    }
}

/// The status of a program's baseline row of a `coverage` or `run --baselines-only` document by
/// its class ([`crate::results::ResultClass`]): `comparable` and `comparable-prefix` [`EXIT_YES`]
/// (a prefix program answers what the baseline computes for the declared observation, up to its
/// horizons, and some channel of it kept an element within its budget: one that kept none is
/// `unknown`, since it observed nothing); `timeout` and `unknown` [`EXIT_UNANSWERED`], since the
/// run has no end kink compares; `rejected` and `accepted` [`EXIT_YES`], since a program whose
/// entry states that it must be rejected before it runs is asked nothing of its baseline (whether
/// admission meets the statement is its expectation, which [`coverage_status`] and [`run_status`]
/// join apart); `refused` and `error` [`EXIT_UNASKED`]; joined with [`EXIT_UNASKED`] for a result
/// record it could not write.
fn program_status(command: &str, row: &Value) -> u8 {
    let class = row["class"]
        .as_str()
        .and_then(|word| crate::determination::status("baseline", command, word))
        .unwrap_or(EXIT_UNASKED);
    exit_join(class, record_status(row))
}

/// The status of a program's baseline row of a `run` or `query` document, whose questions are
/// about the mutations and the patterns: [`EXIT_UNASKED`] for a program refused or failed on the
/// baseline (whose kills or answers could not be asked) or a result record it could not write,
/// else [`EXIT_YES`]. A program that times out or is unknown on the baseline only cannot kill or
/// hit: the rows of the mutations and the patterns already say so. A program whose entry states
/// that it must be rejected before it runs (`rejected` or `accepted`) is skipped, not failed.
fn baseline_status(command: &str, row: &Value) -> u8 {
    let class = row["class"]
        .as_str()
        .and_then(|word| crate::determination::status("baseline", command, word))
        .unwrap_or(EXIT_YES);
    exit_join(class, record_status(row))
}

/// The exit status of a `coverage` document: the corpus ran, every program is comparable and
/// every expectation is met. The join of each program's class ([`program_status`]: a timeout or
/// unknown program covers nothing, so the answer is incomplete), expectation
/// ([`expectation_status`]) and declared ends ([`declared_status`]), [`EXIT_NO`] for a `--verify`
/// mismatch, [`EXIT_UNASKED`] for a flip whose search ended
/// in an error (`kink_status` `error`: a corpus error, a failed run or an unwritten record),
/// [`EXIT_NO`] for a lapsed waiver (`summary.lapsed_waivers`: a `[[waiver]] check =
/// "obligation"` whose item a program covers or that is no obligation, which would turn the
/// item's next regression into `waived` instead of `open`), [`EXIT_NO`] for a failed waiver
/// (`summary.failed_waivers`: an invariant a check showed does not exclude the item, or a cite
/// that is no obligation under `[citations] form = "kk"`; the item is open again),
/// [`EXIT_UNANSWERED`] for a waived item whose reason rests on an invariant no check decided (`summary.waived_by_standing.unchecked`: the
/// corpus is done only by a claim nothing confirmed, so the answer is inconclusive, as an
/// `unknown` program's is), [`EXIT_NO`] for a `[[coverage.pending]]` flip that has lapsed or is
/// not `consistency-open` (`families.flips.pending.lapsed` or `not_pending`), and [`EXIT_UNASKED`]
/// for a refused specification. An open obligation is no finding: coverage states the gap, and the
/// corpus's author decides what to write. A flip is measured as every obligation is
/// ([`crate::determination`]), so an `unknown` flip, like an `undecided` obligation, moves
/// nothing; nor is a refused flip, which is a disagreement between the
/// flips' generator and an admission, not a fault of the corpus.
#[must_use]
pub fn coverage_status(document: &Value) -> u8 {
    if spec_refused(document) || document["lock"]["outcome"] == "refused" {
        return EXIT_UNASKED;
    }
    let programs = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            [
                expectation_status("expectation", "coverage", row),
                declared_status("coverage", row),
            ]
            .into_iter()
            .fold(program_status("coverage", row), exit_join)
        })
        .fold(EXIT_YES, exit_join);
    let flips = document["families"]["flips"]["items"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|item| {
            if item["kink_status"] == "error" {
                EXIT_UNASKED
            } else {
                item["status"]
                    .as_str()
                    .and_then(|word| crate::determination::status("flip", "coverage", word))
                    .unwrap_or(EXIT_YES)
            }
        })
        .fold(EXIT_YES, exit_join);
    let lapsed = if document["summary"]["lapsed_waivers"]
        .as_array()
        .is_some_and(|lapsed| !lapsed.is_empty())
    {
        EXIT_NO
    } else {
        EXIT_YES
    };
    // A failed waiver stands in for nothing, and its item is open again: a finding.
    let failed = if document["summary"]["failed_waivers"]
        .as_array()
        .is_some_and(|failed| !failed.is_empty())
    {
        EXIT_NO
    } else {
        EXIT_YES
    };
    let unchecked = if document["summary"]["waived_by_standing"]["unchecked"]
        .as_u64()
        .is_some_and(|unchecked| unchecked > 0)
    {
        EXIT_UNANSWERED
    } else {
        EXIT_YES
    };
    let pending_finding = if document["families"]["flips"]["pending"]
        .as_object()
        .is_some_and(|pending| {
            pending
                .get("lapsed")
                .and_then(Value::as_array)
                .is_some_and(|lapsed| !lapsed.is_empty())
                || pending
                    .get("not_pending")
                    .and_then(Value::as_array)
                    .is_some_and(|not_pending| !not_pending.is_empty())
        }) {
        EXIT_NO
    } else {
        EXIT_YES
    };
    let assumed_denied = if document["assumptions"]["denied"] == true {
        EXIT_NO
    } else {
        EXIT_YES
    };
    [
        mismatch_status(document),
        lock_status(document),
        lapsed,
        failed,
        unchecked,
        pending_finding,
        assumed_denied,
    ]
    .into_iter()
    .fold(exit_join(programs, flips), exit_join)
}

/// The status of a document's lock: [`EXIT_NO`] when `--locked` found the command would change
/// it (`stale`: a stored record that differs from the live value, as `--verify` reports one),
/// [`EXIT_UNANSWERED`] when `--locked` found no difference but some entry rests on a run the
/// clock stopped (`undecided`: not decided on this host, [`crate::clock`]), [`EXIT_UNASKED`] when
/// it could not be written, else [`EXIT_YES`].
pub(crate) fn lock_status(document: &Value) -> u8 {
    match document["lock"]["status"].as_str() {
        Some("not-written") if document["lock"]["reason"] == "write-failed" => EXIT_UNASKED,
        Some(word) => crate::determination::status("lock", "run", word).unwrap_or(EXIT_YES),
        None => EXIT_YES,
    }
}

/// [`EXIT_NO`] when a document's `mismatches` lists a stored record that differs from the live
/// value (`--verify`), else [`EXIT_YES`].
fn mismatch_status(document: &Value) -> u8 {
    if document["mismatches"]
        .as_array()
        .is_some_and(|mismatches| !mismatches.is_empty())
    {
        EXIT_NO
    } else {
        EXIT_YES
    }
}

/// The status of a mutation of a run document by its `status` and `reason`: `run` asks each
/// mutation's verdict, so every verdict is an answer ([`EXIT_YES`]: `killed`, `survived`,
/// `equivalent`, `unkillable`), whatever verdict the mutation expects, which [`run_status`] joins
/// apart ([`expectation_status`]); `timeout` and `unknown` have none ([`EXIT_UNANSWERED`]);
/// `invalid-mutation` and `not-admitted` name a mutation its author must fix before it is judged
/// ([`EXIT_UNASKED`]), except `not-admitted` with reason [`CONSISTENCY_OPEN`], which has none
/// ([`EXIT_UNANSWERED`]): k-rust's consistency check could not decide a pair of the mutant's
/// equations, a limit of the check, not shown to be the author's error, so it is unjudged as a
/// `timeout` is ([`run_status`] gives a waived one [`EXIT_UNASKED`]); `error` is a finding
/// ([`EXIT_NO`]) when it reports a stored record `--verify` found different from the live one
/// (`outcome-mismatch`, `resolution-mismatch`), and otherwise a failure that left the mutation
/// unjudged ([`EXIT_UNASKED`]: a corpus error, no comparable program, a failed run).
#[must_use]
pub fn mutation_exit_status(status: &str, reason: Option<&str>) -> u8 {
    if status == "error"
        && reason.is_some_and(|reason| {
            reason.starts_with("outcome-mismatch:") || reason == "resolution-mismatch"
        })
    {
        return EXIT_NO;
    }
    if status == "not-admitted" && reason == Some(CONSISTENCY_OPEN) {
        return EXIT_UNANSWERED;
    }
    crate::determination::status("kill", "run", status).unwrap_or(EXIT_UNASKED)
}

/// The reason of a `not-admitted` mutation whose pairs k-rust's consistency check could not
/// decide (kink-campaign `MutantScopeFailure::ConsistencyOpen`): no pair is shown to differ, so
/// the refusal is a limit of the check, not shown to be the author's error
/// ([`mutation_exit_status`]).
pub const CONSISTENCY_OPEN: &str = "consistency-open";

/// Whether a run document's row is a `not-admitted` mutation that a mutation waiver names: the
/// waiver accepts a survival, and a mutant kink did not admit has no verdict to accept, so the
/// waiver is the author's error ([`EXIT_UNASKED`]) whatever the reason, `consistency-open`
/// included, whose row alone has no answer.
fn waived_without_verdict(row: &Value) -> bool {
    row["status"] == "not-admitted" && row["expectation"]["waiver"].is_object()
}

/// Whether a run document's row is a `not-admitted` mutation with reason [`CONSISTENCY_OPEN`]
/// whose `pending` marker holds (`crate::report::pending_expectation`): the row has no answer, and
/// the marker names the ticket whose work would let the check decide the mutant, so the row is
/// accounted for ([`EXIT_YES`]) where it would otherwise be unanswered ([`EXIT_UNANSWERED`]). The
/// row's status and reason are read again here, not only the marker's outcome, so that no other
/// row is ever excused by a member that says it is pending.
fn pending_accounted(row: &Value) -> bool {
    row["status"] == "not-admitted"
        && row["reason"] == CONSISTENCY_OPEN
        && crate::report::pending_holds(&row["expectation"])
}

/// The exit status of a run document, which `run` prints and `report` prints again:
/// - For a run of a mutation list: the join of every mutation's ([`mutation_exit_status`]) and its
///   expectation's ([`expectation_status`]: an unmet one [`EXIT_NO`], an inconclusive one
///   [`EXIT_UNANSWERED`], checked from the row on every run, with or without `--locked`;
///   [`EXIT_UNASKED`] for a waiver of a `not-admitted` row, [`waived_without_verdict`];
///   [`EXIT_YES`] in place of the row's own [`EXIT_UNANSWERED`] for a consistency-open row whose
///   `pending` marker holds, [`pending_accounted`], and [`EXIT_NO`] for a marker that has lapsed),
///   each program's baseline row ([`baseline_status`] and `declared-end` `not_run` errors),
///   `--verify` mismatches, and the lock's status.
/// - For a baselines-only run (`scope == "baselines-only"`): there are no mutations, so each
///   program's baseline class, stated expectation (including lapsed expectation waivers) and
///   declared-end finding are asserted (`reference/checks.toml`, stake `baselines-only`:
///   `does-not-hold` / `undeclared-end` / lapsed waiver [`EXIT_NO`], `inconclusive` /
///   `end-undecided` / `timeout` / `unknown` [`EXIT_UNANSWERED`], `refused` / `error` /
///   `end-classes-overlap` / `unticketed-end` [`EXIT_UNASKED`]), joined with the lock's status
///   and `--verify` mismatches.
/// - [`EXIT_UNASKED`] for a refused specification or lock, or a record, report or lock the run
///   could not write.
#[must_use]
pub fn run_status(document: &Value) -> u8 {
    if spec_refused(document) || document["lock"]["outcome"] == "refused" {
        return EXIT_UNASKED;
    }
    let baselines_only = document["scope"] == crate::search::BASELINES_ONLY;
    let programs = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            if baselines_only {
                [
                    expectation_status("expectation", crate::search::BASELINES_ONLY, row),
                    declared_status(crate::search::BASELINES_ONLY, row),
                ]
                .into_iter()
                .fold(
                    program_status(crate::search::BASELINES_ONLY, row),
                    exit_join,
                )
            } else {
                exit_join(baseline_status("run", row), declared_status("run", row))
            }
        })
        .fold(EXIT_YES, exit_join);
    let mutations = document["mutations"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            let status = if waived_without_verdict(row) {
                EXIT_UNASKED
            } else if pending_accounted(row) {
                EXIT_YES
            } else {
                mutation_exit_status(
                    row["status"].as_str().unwrap_or_default(),
                    row["reason"].as_str(),
                )
            };
            let lapsed = if crate::report::pending_lapsed(&row["expectation"]) {
                EXIT_NO
            } else {
                EXIT_YES
            };
            [
                expectation_status("mutation-expectation", "run", row),
                lapsed,
                record_status(row),
            ]
            .into_iter()
            .fold(status, exit_join)
        })
        .fold(EXIT_YES, exit_join);
    exit_join(
        exit_join(exit_join(programs, mutations), mismatch_status(document)),
        lock_status(document),
    )
}

/// The status of one row of a query document: `query` asks whether each program reaches a state
/// that matches each pattern. `hit` and `no` answer it ([`EXIT_YES`]), except that `no` for a
/// program the pattern claims refutes the claim, a finding ([`EXIT_NO`]); `unknown` has no answer
/// ([`EXIT_UNANSWERED`]); `invalid-pattern` names a pattern its author must fix and `error` a
/// failed search ([`EXIT_UNASKED`]); joined with [`EXIT_UNASKED`] for a pattern record the row
/// says the command could not write.
fn answer_status(row: &Value) -> u8 {
    let answer = row["answer"]
        .as_str()
        .and_then(|word| crate::determination::status("pattern", "query", word))
        .unwrap_or(EXIT_UNASKED);
    let claim = row["claim"]
        .as_str()
        .and_then(|word| crate::determination::status("claim", "query", word))
        .unwrap_or(EXIT_YES);
    exit_join(exit_join(answer, claim), record_status(row))
}

/// The exit status of a query document: the join of every row's ([`answer_status`]), each
/// program's baseline row's ([`baseline_status`] and `declared-end` `not_run` errors) and each
/// obligation's expectation's ([`expectation_status`]: a pattern's `expect = "no"` unmet on a hit
/// [`EXIT_NO`], inconclusive [`EXIT_UNANSWERED`]), [`EXIT_NO`] for a `--verify` mismatch, the
/// lock's ([`lock_status`]: `stale` [`EXIT_NO`], `undecided` [`EXIT_UNANSWERED`]), and
/// [`EXIT_UNASKED`] for a refused specification or lock. An obligation that is open or undecided
/// is no finding in itself: the query states it, and the corpus's author decides what to write.
#[must_use]
pub fn query_status(document: &Value) -> u8 {
    if spec_refused(document) || document["lock"]["outcome"] == "refused" {
        return EXIT_UNASKED;
    }
    let programs = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| exit_join(baseline_status("query", row), declared_status("query", row)))
        .fold(EXIT_YES, exit_join);
    let rows = document["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .map(answer_status)
        .fold(EXIT_YES, exit_join);
    let expectations = document["obligations"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| expectation_status("pattern-expectation", "query", row))
        .fold(EXIT_YES, exit_join);
    [
        mismatch_status(document),
        lock_status(document),
        expectations,
    ]
    .into_iter()
    .fold(exit_join(programs, rows), exit_join)
}

/// The exit status of a fuzz document by its `stopped` ([`crate::fuzz`]): `fuzz` asks whether
/// the template's hole values hold a witness of its job that kink accepts. A witness kink offers
/// (`null`) or a proof that no input has one (`equivalent`: the two definitions denote one
/// theory) answers it ([`EXIT_YES`]). A search that ran its cases and ended without a witness kink
/// accepts (`budget`, `time-limit`, `cancelled`, `domain-exhausted`, `client-refused`,
/// `unconfirmed`, `assembly-mismatch`, `stack-stops`, `open-stops`) leaves the job's own
/// question, whether some input witnesses it, without an answer ([`EXIT_UNANSWERED`]): the
/// caller retries with more cases or time, or with other holes or another template;
/// `domain-exhausted` answers only that this
/// template's holes hold none. A job refused before any case (`refused`, `not-comparable`), a
/// campaign that `aborted`, and one stopped `rejected-out`, whose generated hole values mostly do
/// not read back or violate their sort, so that the template's holes must be fixed before cases
/// can be asked and more cases cannot help, could not ask ([`EXIT_UNASKED`]). A witness of a kill
/// job whose mutation expects to survive (`job.expect` `survive`) is a candidate refutation of
/// that expectation ([`crate::fuzz::refutes_survival`]): a finding ([`EXIT_NO`]) when kink's own
/// run confirmed the kill on the flow as it stands, with no premise `FLOW.toml` lacks; otherwise
/// the claim is neither refuted nor confirmed, and the job is unanswered ([`EXIT_UNANSWERED`]).
#[must_use]
pub fn fuzz_status(document: &Value) -> u8 {
    match document["stopped"].as_str() {
        None if document["stopped"].is_null() && document["job"]["expect"] == "survive" => {
            if crate::fuzz::refutes_survival(&document["program"]) {
                EXIT_NO
            } else {
                EXIT_UNANSWERED
            }
        }
        None if document["stopped"].is_null() => EXIT_YES,
        Some("equivalent") => EXIT_YES,
        Some(
            "budget" | "time-limit" | "cancelled" | "domain-exhausted" | "client-refused"
            | "unconfirmed" | "assembly-mismatch" | "stack-stops" | "open-stops",
        ) => EXIT_UNANSWERED,
        _ => EXIT_UNASKED,
    }
}

/// The `lock` of a run refused before its lock was read (its manifest or its mutation list does
/// not decode): null without `--lock`, else the lock left unwritten for reason `refused`, as a
/// run whose specification is refused gives it.
fn refused_lock(options: &RunOptions) -> Value {
    options.lock.as_deref().map_or(Value::Null, |path| {
        crate::lock::not_written(path, "refused")
    })
}

/// `fuzz` on a decoded manifest.
fn fuzz_command(
    manifest: &FlowManifest,
    templates: &Path,
    request: &FuzzRequest,
    front: &FrontEnd<'_>,
) -> (Value, u8) {
    let templates = match TemplateList::read(templates) {
        Ok(templates) => templates,
        Err(error) => {
            return (
                crate::fuzz::input_refused("TEMPLATES.toml", &error),
                EXIT_UNASKED,
            );
        }
    };
    let (document, ok) = match &request.job {
        FuzzJobRequest::Kill {
            mutation,
            mutations,
        } => {
            let list = match MutationList::read(mutations) {
                Ok(list) => list,
                Err(error) => {
                    return (
                        crate::fuzz::input_refused("MUTATIONS.toml", &error),
                        EXIT_UNASKED,
                    );
                }
            };
            crate::fuzz::fuzz_front(
                manifest,
                &templates,
                &request.template,
                FuzzJob::Kill {
                    list: &list,
                    mutation,
                    path: Some(mutations),
                    flip: false,
                },
                &request.options,
                front,
            )
        }
        FuzzJobRequest::Derived { mutation, list } => crate::fuzz::fuzz_derived(
            manifest,
            &templates,
            &request.template,
            mutation,
            list.as_deref(),
            &request.options,
            front,
        ),
        FuzzJobRequest::Rule { rule, fired } => crate::fuzz::fuzz_front(
            manifest,
            &templates,
            &request.template,
            FuzzJob::Rule {
                rule,
                fired: *fired,
            },
            &request.options,
            front,
        ),
        FuzzJobRequest::Refuted { rule } => crate::fuzz::fuzz_front(
            manifest,
            &templates,
            &request.template,
            FuzzJob::Refuted { rule },
            &request.options,
            front,
        ),
        FuzzJobRequest::Cover { item } => crate::fuzz::fuzz_front(
            manifest,
            &templates,
            &request.template,
            FuzzJob::Cover { item },
            &request.options,
            front,
        ),
        FuzzJobRequest::Pattern { id, patterns } => {
            let list = match crate::pattern::declared_patterns(
                manifest,
                patterns.as_deref(),
                front.krs_patterns,
            ) {
                Ok(list) => list,
                Err(error) => {
                    return (
                        crate::fuzz::input_refused("PATTERNS.toml", &error),
                        EXIT_UNASKED,
                    );
                }
            };
            crate::fuzz::fuzz_front(
                manifest,
                &templates,
                &request.template,
                FuzzJob::Pattern { list: &list, id },
                &request.options,
                front,
            )
        }
    };
    let status = completed(fuzz_status(&document), ok);
    (document, status)
}

/// [`run_command`] of `command` on the manifest at `path`, as kink-flow runs it, on the calling
/// thread; a manifest that does not decode gives the command's refusal
/// ([`FlowCommand::manifest_refused`]).
fn on_manifest(path: &Path, command: &FlowCommand) -> (Value, u8) {
    match FlowManifest::read(path) {
        Err(error) => (command.manifest_refused(&error), EXIT_UNASKED),
        Ok(manifest) => run_command(&manifest, command, &FrontEnd::default()),
    }
}

/// Options of `kink-flow check`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CheckOptions {
    /// A mutation list to resolve against the specification ([`crate::check`]).
    pub mutations: Option<PathBuf>,
    /// The cache directory whose result records decide `unmatched-rule` and `unapplied-rule`;
    /// default `<directory of FLOW.toml>/.kink-flow`. Nothing is written to it.
    pub cache: Option<PathBuf>,
    /// The other flows the command line names beside this one (`check FLOW.toml FLOW.toml...`),
    /// read for the flows on the corpus root, in the order given
    /// ([`crate::check::with_flows`]); empty when it names none.
    pub with: Vec<PathBuf>,
}

fn check_options(args: &[String]) -> Result<CheckOptions, String> {
    let mut options = CheckOptions::default();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Check, arg)?;
        match arg.as_str() {
            "--mutations" if options.mutations.is_none() => {
                let list = args.next().ok_or("--mutations needs a file or directory")?;
                options.mutations = Some(PathBuf::from(list));
            }
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            _ => return Err(repeated(arg)),
        }
    }
    Ok(options)
}

fn output_format(value: Option<&String>) -> Result<OutputFormat, String> {
    let value = value.ok_or("--output needs json or verdicts")?;
    match value.as_str() {
        "json" => Ok(OutputFormat::Json),
        "verdicts" => Ok(OutputFormat::Verdicts),
        _ => Err(format!("--output {value:?}: expected json or verdicts")),
    }
}

fn coverage_options(args: &[String]) -> Result<(CoverageOptions, OutputFormat, bool), String> {
    let mut options = CoverageOptions::default();
    let mut tier = None;
    let mut output = None;
    let mut progress = false;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Coverage, arg)?;
        match arg.as_str() {
            "--output" if output.is_none() => {
                let value = args
                    .next()
                    .ok_or("--output needs json, summary-json, text or verdicts")?;
                output = Some(match value.as_str() {
                    "json" => OutputFormat::Json,
                    "summary-json" => OutputFormat::SummaryJson,
                    "text" => OutputFormat::Text,
                    "verdicts" => OutputFormat::Verdicts,
                    _ => {
                        return Err(format!(
                            "--output {value:?}: expected json, summary-json, text or verdicts"
                        ));
                    }
                });
            }
            "--only" => {
                let id = args.next().ok_or("--only needs a flip id")?;
                if !options.only.contains(id) {
                    options.only.push(id.clone());
                }
            }
            "--try" => {
                let spec = args.next().ok_or("--try needs PROG or FLIP=PROG")?;
                options.try_killers.push(parse_try_killer(spec)?);
            }
            "--tier" if tier.is_none() => {
                let value = args.next().ok_or("--tier needs 1 or 2")?;
                tier = Some(match value.as_str() {
                    "1" => Tier::One,
                    "2" => Tier::Two,
                    _ => return Err(format!("--tier {value:?}: expected 1 or 2")),
                });
            }
            "--depth" if options.depth.is_none() => {
                let value = args.next().ok_or("--depth needs a positive integer")?;
                options.depth = Some(
                    value
                        .parse()
                        .map_err(|_| format!("--depth {value:?}: expected a positive integer"))?,
                );
            }
            "--parser-productions" if !options.parser_productions => {
                options.parser_productions = true;
            }
            "--deny-assumed" if !options.deny_assumed => options.deny_assumed = true,
            "--verify" if !options.verify => options.verify = true,
            "--compile-workers" if options.compile_workers.is_none() => {
                let value = args.next().ok_or("--compile-workers needs a number")?;
                options.compile_workers = Some(
                    value
                        .parse::<usize>()
                        .ok()
                        .filter(|workers| *workers >= 1)
                        .ok_or_else(|| {
                            format!("--compile-workers {value:?}: expected a positive integer")
                        })?,
                );
            }
            "--jobs" if options.jobs.is_none() => options.jobs = Some(jobs_value(args.next())?),
            "--memory-reserve" if options.memory_reserve_kib.is_none() => {
                options.memory_reserve_kib = Some(memory_reserve_value(args.next())?);
            }
            "--progress" if !progress => progress = true,
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--locked" if !options.locked => options.locked = true,
            _ => return Err(repeated(arg)),
        }
    }
    options.tier = tier.unwrap_or_default();
    if options.memory_reserve_kib.is_some() && options.jobs.is_none() {
        return Err(
            "--memory-reserve is the memory --jobs keeps free between jobs: give --jobs".to_owned(),
        );
    }
    if options.locked {
        // `--locked` asks whether a run with the manifest's own settings writes the lock: a run
        // that computes no flip, or another depth, cannot answer it.
        if options.lock.is_none() {
            return Err("--locked compares the run with its lock: give --lock FILE".to_owned());
        }
        if options.tier == Tier::One {
            return Err(
                "--locked compares a run of the manifest's own settings with its lock, \
                        and --tier 1 runs no flip: drop one of them"
                    .to_owned(),
            );
        }
        if options.depth.is_some() {
            return Err(
                "--locked compares a run of the manifest's own settings with its lock, \
                        and --depth replaces [coverage] depth: drop one of them"
                    .to_owned(),
            );
        }
        if options.parser_productions {
            return Err(
                "--locked compares a run of the manifest's own settings with its lock, \
                 and --parser-productions overrides [coverage] parser_productions: set \
                 parser_productions = true in FLOW.toml or drop --parser-productions"
                    .to_owned(),
            );
        }
    }
    if let Some(conflict) = crate::coverage::coverage_options_conflict(&options) {
        return Err(conflict);
    }
    Ok((options, output.unwrap_or_default(), progress))
}

/// Every id of `only` names a mutation of the list at `mutations`, or the usage error naming the
/// first that names none, with the list's ids: a generated grammar set's id selects its rows, and
/// an id under it the row of that id, which only the expansion after admission gives
/// ([`MutationList::names`]). A list that does not decode is refused by the command itself.
fn only_listed(mutations: &Path, only: &[String]) -> Result<(), String> {
    if let Ok(list) = MutationList::read(mutations)
        && let Some(id) = only.iter().find(|id| !list.names(id))
    {
        return Err(format!(
            "--only {id}: no mutation of {} has this id ({})",
            mutations.display(),
            ids(list
                .mutations
                .iter()
                .map(|m| m.id.as_str())
                .chain(list.grammar_sets.iter().map(|set| set.id.as_str())))
        ));
    }
    Ok(())
}

/// `run --candidates FILE`'s list, read once every other option is ([`Candidates::read`]): it
/// is a selection of programs per mutation, so it takes `--full` and `--no-sweep` (no program off
/// a mutation's list runs on it) and no other choice of mutations, programs or killers.
fn candidates_options(
    path: &Path,
    options: &RunOptions,
    mode: RunMode,
    no_sweep: bool,
) -> Result<Candidates, String> {
    let conflict = [
        (mode != RunMode::Search, "--verify or --baselines-only"),
        (!options.only.is_empty(), "--only"),
        (!options.try_killers.is_empty(), "--try"),
        (!options.programs.is_empty(), "--program"),
        (options.programs_from.is_some(), "--programs-from"),
        (!options.from.is_empty(), "--from"),
        (options.locked, "--locked"),
    ]
    .into_iter()
    .find_map(|(given, option)| given.then_some(option));
    if let Some(option) = conflict {
        return Err(format!(
            "--candidates chooses each mutation's programs and the mutations run: drop {option}"
        ));
    }
    if options.schedule != ScheduleMode::Full {
        return Err(
            "--candidates selects the cells of run --full, each mutation's own: give --full"
                .to_owned(),
        );
    }
    if !no_sweep {
        return Err(
            "--candidates runs each mutation on its list and never sweeps the corpus: give \
             --no-sweep"
                .to_owned(),
        );
    }
    Candidates::read(path)
}

fn run_options(args: &[String]) -> Result<(RunOptions, RunMode, OutputFormat, bool), String> {
    let mut options = RunOptions::default();
    let mut candidates: Option<PathBuf> = None;
    let mut no_sweep = false;
    let mut mode = RunMode::Search;
    let mut progress = false;
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Run, arg)?;
        match arg.as_str() {
            "--output" if output.is_none() => output = Some(output_format(args.next())?),
            "--verify" if mode == RunMode::Search => mode = RunMode::Verify,
            "--baselines-only" if mode == RunMode::Search => mode = RunMode::BaselinesOnly,
            "--verify" | "--baselines-only" if (mode == RunMode::Verify) != (arg == "--verify") => {
                return Err("--verify re-proves the records of a run of a list, and \
                            --baselines-only judges no list: give one of them"
                    .to_owned());
            }
            "--compile-workers" if options.compile_workers.is_none() => {
                let value = args.next().ok_or("--compile-workers needs a number")?;
                options.compile_workers = Some(
                    value
                        .parse::<usize>()
                        .ok()
                        .filter(|workers| *workers >= 1)
                        .ok_or_else(|| {
                            format!("--compile-workers {value:?}: expected a positive integer")
                        })?,
                );
            }
            "--no-memo" if options.memo == MemoUse::On => options.memo = MemoUse::Off,
            "--prune" if options.prune.is_none() => {
                options.prune = Some(match args.next().map(String::as_str) {
                    Some("on") => true,
                    Some("off") => false,
                    other => return Err(format!("--prune {other:?}: expected on or off")),
                });
            }
            "--full" if options.schedule == ScheduleMode::FirstKill => {
                options.schedule = ScheduleMode::Full;
            }
            "--only" => {
                let id = args.next().ok_or("--only needs a mutation id")?;
                if !options.only.contains(id) {
                    options.only.push(id.clone());
                }
            }
            "--try" => {
                let spec = args
                    .next()
                    .ok_or("--try needs PROG (with one --only ID) or MUT=PROG")?;
                options.try_killers.push(parse_try_killer(spec)?);
            }
            "--program" => {
                let id = args.next().ok_or("--program needs a program id")?;
                if !options.programs.contains(id) {
                    options.programs.push(id.clone());
                }
            }
            "--programs-from" if options.programs_from.is_none() => {
                let file = args
                    .next()
                    .ok_or("--programs-from needs a summary document")?;
                options.programs_from = Some(PathBuf::from(file));
            }
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--progress" if !progress => progress = true,
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--locked" if !options.locked => options.locked = true,
            "--from" => {
                let file = args.next().ok_or("--from needs a run document")?;
                options.from.push(PathBuf::from(file));
            }
            "--jobs" if options.jobs.is_none() => options.jobs = Some(jobs_value(args.next())?),
            "--memory-reserve" if options.memory_reserve_kib.is_none() => {
                options.memory_reserve_kib = Some(memory_reserve_value(args.next())?);
            }
            "--poll-floor" if options.poll_floor.is_none() => {
                options.poll_floor = Some(poll_floor_value(args.next())?);
            }
            "--candidates" if candidates.is_none() => {
                let file = args.next().ok_or("--candidates needs a file")?;
                candidates = Some(PathBuf::from(file));
            }
            "--no-sweep" if !no_sweep => no_sweep = true,
            _ => return Err(repeated(arg)),
        }
    }
    if options.locked && options.lock.is_none() {
        return Err("--locked compares the run with its lock: give --lock FILE".to_owned());
    }
    if let Some(path) = candidates {
        options.candidates = Some(candidates_options(&path, &options, mode, no_sweep)?);
        // The listed mutations are the run's: as `--only`, so a grammar set's id selects its rows.
        options.only = options
            .candidates
            .iter()
            .flat_map(|listed| listed.rows.keys().cloned())
            .collect();
    } else if no_sweep {
        return Err(
            "--no-sweep runs each mutation on its candidate list alone: give --candidates FILE"
                .to_owned(),
        );
    }
    // The floor of a run of the whole corpus is the corpus's, and its rows are the lock's, so
    // only a selection's floor is the option's to set.
    if options.poll_floor.is_some() && (!options.selects_programs() || mode != RunMode::Search) {
        return Err(
            "--poll-floor sets the floor of polls of a selection's run: give --full and --program \
             or --programs-from"
                .to_owned(),
        );
    }
    if options.memory_reserve_kib.is_some() && options.jobs.is_none() {
        return Err(
            "--memory-reserve is the memory --jobs keeps free between jobs: give --jobs".to_owned(),
        );
    }
    // `--from` runs nothing: it settles the lock with the parts' rows, so it needs a lock, and
    // takes no option that chooses or runs work.
    if !options.from.is_empty() {
        if options.lock.is_none() {
            return Err("--from writes the lock the documents decide: give --lock FILE".to_owned());
        }
        let conflict = [
            (mode != RunMode::Search, "--verify or --baselines-only"),
            (!options.only.is_empty(), "--only"),
            (!options.try_killers.is_empty(), "--try"),
            (options.schedule != ScheduleMode::FirstKill, "--full"),
            (options.selects_programs(), "--program or --programs-from"),
            (output == Some(OutputFormat::Verdicts), "--output verdicts"),
        ]
        .into_iter()
        .find_map(|(given, option)| given.then_some(option));
        if let Some(option) = conflict {
            return Err(format!(
                "--from runs nothing and composes the lock from the documents' rows: drop {option}"
            ));
        }
    }
    if mode == RunMode::BaselinesOnly {
        if let Some(conflict) = crate::search::baselines_only_conflict(&options) {
            return Err(conflict.to_owned());
        }
        // The verdicts rendering is the lock section a run of a list writes, which a
        // baselines-only run neither judges nor writes.
        if output == Some(OutputFormat::Verdicts) {
            return Err(
                "--output verdicts renders the lock section a run of a list writes, \
                        and --baselines-only judges no list: drop --output verdicts"
                    .to_owned(),
            );
        }
    }
    // A selection of programs: the cells of `run --full`, never re-proved or locked; a summary
    // that does not read is a usage error here, an id that names no program of the corpus one
    // the run refuses once the manifest is read (`search::program_selection`).
    if options.selects_programs() {
        if let Some(conflict) =
            crate::search::selection_conflict(options.schedule, mode, options.locked)
        {
            return Err(conflict.to_owned());
        }
        if let Some(path) = &options.programs_from {
            crate::compare::summary::selected_programs(path)?;
        }
    }
    if let Some(conflict) = crate::search::try_killers_conflict(&options, mode) {
        return Err(conflict);
    }
    Ok((options, mode, output.unwrap_or_default(), progress))
}

fn parse_try_killer(spec: &str) -> Result<TryKiller, String> {
    if let Some((mutation, program)) = spec.split_once('=') {
        if mutation.is_empty() || program.is_empty() {
            return Err(format!(
                "--try {spec:?}: expected MUT=PROG with nonempty mutation and program ids"
            ));
        }
        Ok(TryKiller {
            mutation: Some(mutation.to_owned()),
            program: program.to_owned(),
        })
    } else {
        if spec.is_empty() {
            return Err("--try: expected a nonempty program id".to_owned());
        }
        Ok(TryKiller {
            mutation: None,
            program: spec.to_owned(),
        })
    }
}

fn prune_options(
    args: &[String],
) -> Result<(crate::prune::PruneOptions, OutputFormat, bool), String> {
    let mut options = crate::prune::PruneOptions::default();
    let mut output = None;
    let mut progress = false;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Prune, arg)?;
        match arg.as_str() {
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--compile-workers" if options.compile_workers.is_none() => {
                let value = args.next().ok_or("--compile-workers needs a number")?;
                options.compile_workers = Some(
                    value
                        .parse::<usize>()
                        .ok()
                        .filter(|workers| *workers >= 1)
                        .ok_or_else(|| {
                            format!("--compile-workers {value:?}: expected a positive integer")
                        })?,
                );
            }
            "--jobs" if options.jobs.is_none() => options.jobs = Some(jobs_value(args.next())?),
            "--memory-reserve" if options.memory_reserve_kib.is_none() => {
                options.memory_reserve_kib = Some(memory_reserve_value(args.next())?);
            }
            "--progress" if !progress => progress = true,
            "--full" if !options.full => options.full = true,
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--output" if output.is_none() => {
                let value = args.next().ok_or("--output needs json or text")?;
                output = Some(match value.as_str() {
                    "json" => OutputFormat::Json,
                    "text" => OutputFormat::Text,
                    _ => return Err(format!("--output {value:?}: expected json or text")),
                });
            }
            _ => return Err(repeated(arg)),
        }
    }
    if options.memory_reserve_kib.is_some() && options.jobs.is_none() {
        return Err(
            "--memory-reserve is the memory --jobs keeps free between runs: give --jobs".to_owned(),
        );
    }
    Ok((options, output.unwrap_or_default(), progress))
}

fn query_options(args: &[String]) -> Result<(QueryOptions, bool), String> {
    let mut options = QueryOptions::default();
    let mut progress = false;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Query, arg)?;
        match arg.as_str() {
            "--verify" if !options.verify => options.verify = true,
            "--full" if !options.full => options.full = true,
            "--only" => {
                let id = args.next().ok_or("--only needs a pattern id")?;
                if !options.only.contains(id) {
                    options.only.push(id.clone());
                }
            }
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--locked" if !options.locked => options.locked = true,
            "--no-explain" if !options.no_explain => options.no_explain = true,
            "--jobs" if options.jobs.is_none() => options.jobs = Some(jobs_value(args.next())?),
            "--memory-reserve" if options.memory_reserve_kib.is_none() => {
                options.memory_reserve_kib = Some(memory_reserve_value(args.next())?);
            }
            "--progress" if !progress => progress = true,
            _ => return Err(repeated(arg)),
        }
    }
    if options.locked && options.lock.is_none() {
        return Err("--locked compares the query with its lock: give --lock FILE".to_owned());
    }
    if options.memory_reserve_kib.is_some() && options.jobs.is_none() {
        return Err(
            "--memory-reserve is the memory --jobs keeps free between runs: give --jobs".to_owned(),
        );
    }
    Ok((options, progress))
}

fn compare_options(
    args: &[String],
) -> Result<(crate::compare::CompareOptions, OutputFormat, bool), String> {
    let mut options = crate::compare::CompareOptions::default();
    let mut output = None;
    let mut progress = false;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Compare, arg)?;
        match arg.as_str() {
            "--only" => {
                let name = args.next().ok_or("--only needs an implementation's name")?;
                if !options.only.contains(name) {
                    options.only.push(name.clone());
                }
            }
            "--program" => {
                let id = args.next().ok_or("--program needs a program id")?;
                if !options.programs.contains(id) {
                    options.programs.push(id.clone());
                }
            }
            "--programs-from" if options.programs_from.is_none() => {
                let file = args.next().ok_or("--programs-from needs a file")?;
                options.programs_from = Some(PathBuf::from(file));
            }
            "--progress" if !progress => progress = true,
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--locked" if !options.locked => options.locked = true,
            "--jobs" if options.jobs.is_none() => options.jobs = Some(jobs_value(args.next())?),
            "--memory-reserve" if options.memory_reserve_kib.is_none() => {
                options.memory_reserve_kib = Some(memory_reserve_value(args.next())?);
            }
            "--explain" if !options.explain => options.explain = true,
            "--mutations" if options.mutations.is_none() => {
                let list = args.next().ok_or("--mutations needs a mutation list")?;
                options.mutations = Some(PathBuf::from(list));
            }
            "--summary" if options.summary.is_none() => {
                let document = args.next().ok_or("--summary needs a compare document")?;
                options.summary = Some(PathBuf::from(document));
            }
            "--fill" if !options.fill => options.fill = true,
            "--output" if output.is_none() => {
                let value = args.next().ok_or("--output needs json, text or verdicts")?;
                output = Some(match value.as_str() {
                    "json" => OutputFormat::Json,
                    "text" => OutputFormat::Text,
                    "verdicts" => OutputFormat::Verdicts,
                    _ => {
                        return Err(format!(
                            "--output {value:?}: expected json, text or verdicts"
                        ));
                    }
                });
            }
            _ => return Err(repeated(arg)),
        }
    }
    // A summary runs nothing, so it takes no option of a run. `--lock` is the exception: a front
    // end names the corpus record by default (`krs kink compare`), and a summary reads it for
    // nothing.
    if options.summary.is_some() {
        let run = [
            ("--only", !options.only.is_empty()),
            ("--program", !options.programs.is_empty()),
            ("--programs-from", options.programs_from.is_some()),
            ("--progress", progress),
            ("--locked", options.locked),
            ("--jobs", options.jobs.is_some()),
            ("--cache", options.cache.is_some()),
            ("--explain", options.explain),
            ("--mutations", options.mutations.is_some()),
            ("--memory-reserve", options.memory_reserve_kib.is_some()),
        ];
        if let Some((flag, _)) = run.iter().find(|(_, given)| *given) {
            return Err(format!(
                "--summary renders a saved compare document and runs nothing: {flag} is an \
                 option of a run"
            ));
        }
        if output == Some(OutputFormat::Verdicts) {
            return Err(
                "--summary prints the summary as json or text: a verdicts rendering is of the \
                 compare document itself"
                    .to_owned(),
            );
        }
    }
    // A fill keeps answers and judges nothing, so it takes no option of a judgement. `--lock` is
    // accepted and read for nothing, as under `--summary`: a front end names the corpus record by
    // default (`krs kink compare`).
    if options.fill {
        let judging = [
            ("--summary", options.summary.is_some()),
            ("--locked", options.locked),
            ("--explain", options.explain),
            ("--mutations", options.mutations.is_some()),
        ];
        if let Some((flag, _)) = judging.iter().find(|(_, given)| *given) {
            return Err(format!(
                "--fill keeps the implementations' answers and judges nothing: {flag} is an \
                 option of a comparison"
            ));
        }
        if output == Some(OutputFormat::Verdicts) {
            return Err(
                "--fill prints what it ran and kept as json or text: a verdicts rendering is of \
                 a compare document"
                    .to_owned(),
            );
        }
    }
    if options.locked && options.selects_programs() {
        return Err(
            "--locked compares the run with its lock, and a compare on a selection of programs \
             writes no lock: drop --locked or the selection"
                .to_owned(),
        );
    }
    if options.locked && options.lock.is_none() {
        return Err("--locked compares the run with its lock: give --lock FILE".to_owned());
    }
    if options.mutations.is_some() && !options.explain {
        return Err("--mutations names the list --explain reads: give --explain".to_owned());
    }
    if options.memory_reserve_kib.is_some() && options.jobs.is_none() {
        return Err(
            "--memory-reserve is the memory --jobs keeps free between runs: give --jobs".to_owned(),
        );
    }
    if let Some(path) = &options.programs_from {
        crate::compare::summary::programs_from_file(path)?;
    }
    Ok((options, output.unwrap_or_default(), progress))
}

/// `--jobs N|auto` (`compare`, `run`): a positive integer, or the host's available parallelism.
fn jobs_value(value: Option<&String>) -> Result<std::num::NonZeroUsize, String> {
    let value = value.ok_or("--jobs needs a positive integer or auto")?;
    if value == "auto" {
        std::thread::available_parallelism().map_err(|error| {
            format!(
                "--jobs auto: the host's available parallelism is unknown ({error}): give --jobs N"
            )
        })
    } else {
        value
            .parse::<std::num::NonZeroUsize>()
            .map_err(|_| format!("--jobs {value:?}: expected a positive integer or auto"))
    }
}

/// `--memory-reserve GIB` (`compare`, `run`) in KiB ([`gib_in_kib`]).
fn poll_floor_value(value: Option<&String>) -> Result<crate::search::PollFloor, String> {
    let value = value.ok_or("--poll-floor needs corpus or a number of polls")?;
    if value == "corpus" {
        return Ok(crate::search::PollFloor::Corpus);
    }
    match value.parse::<u64>() {
        Ok(polls) if value.bytes().all(|byte| byte.is_ascii_digit()) => {
            Ok(crate::search::PollFloor::Given(polls))
        }
        _ => Err(format!(
            "--poll-floor {value:?}: expected corpus or a number of polls"
        )),
    }
}

fn memory_reserve_value(value: Option<&String>) -> Result<u64, String> {
    let value = value.ok_or("--memory-reserve needs a positive number of GiB")?;
    gib_in_kib(value)
        .ok_or_else(|| format!("--memory-reserve {value:?}: expected a positive number of GiB"))
}

/// A positive decimal number of GiB (`2`, `0.5`; at most nine fractional digits) in KiB,
/// rounded up; `None` for anything else, zero included.
fn gib_in_kib(text: &str) -> Option<u64> {
    const KIB_PER_GIB: u64 = 1024 * 1024;
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = |part: &str| part.bytes().all(|byte| byte.is_ascii_digit());
    if whole.is_empty()
        || !digits(whole)
        || !digits(fraction)
        || fraction.len() > 9
        || (text.contains('.') && fraction.is_empty())
    {
        return None;
    }
    let whole = whole.parse::<u64>().ok()?.checked_mul(KIB_PER_GIB)?;
    let fraction = if fraction.is_empty() {
        0
    } else {
        let scale = 10_u64.pow(u32::try_from(fraction.len()).ok()?);
        (fraction.parse::<u64>().ok()? * KIB_PER_GIB).div_ceil(scale)
    };
    Some(whole.checked_add(fraction)?).filter(|kib| *kib > 0)
}

/// The `--output text` rendering of a document: a `compare` document's lines
/// ([`crate::compare::text`]), else a `coverage` document's summary ([`crate::coverage::text`]).
///
/// # Errors
///
/// When the document has no text rendering.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] == crate::prune::PRUNE_SCHEMA {
        crate::prune::text_rendering(document)
    } else if document["schema"] == crate::compare::COMPARE_SCHEMA {
        crate::compare::text(document)
    } else if document["schema"] == crate::compare::summary::SUMMARY_SCHEMA {
        crate::compare::summary::text(document)
    } else if document["schema"] == crate::compare::fill::FILL_SCHEMA {
        crate::compare::fill::text(document)
    } else if document["schema"] == crate::accept::ACCEPT_SCHEMA {
        crate::accept::text(document)
    } else if document["schema"] == crate::gc::GC_SCHEMA {
        crate::gc::text(document)
    } else {
        crate::coverage::text(document)
    }
}

/// A parsed `kink-flow fuzz` command line (after FLOW.toml and TEMPLATES.toml).
#[derive(Clone, Debug)]
pub struct FuzzRequest {
    pub template: String,
    pub job: FuzzJobRequest,
    pub options: FuzzOptions,
}

/// The job a `kink-flow fuzz` command line names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FuzzJobRequest {
    /// `--kill MUTATION --mutations MUTATIONS.toml`, or `--kill MUTATION` where the front end's
    /// list holds the mutation.
    Kill {
        mutation: String,
        mutations: PathBuf,
    },
    /// `--kill FLIP` where no list given holds the id: a condition flip the front end derives
    /// ([`FrontEnd::derived`]), resolved when the command runs. `list` is the front end's list
    /// that does not hold the id, which a refusal names when no derived flip has it either.
    Derived {
        mutation: String,
        list: Option<PathBuf>,
    },
    /// `--matched RULE` (`fired` false) or `--fired RULE`: a rule's `matched_by` or `fired_by`.
    Rule { rule: String, fired: bool },
    /// `--refuted RULE`: the requirement that the rule's condition is refuted.
    Refuted { rule: String },
    /// `--cover ITEM`: the coverage obligation whose id is `ITEM`.
    Cover { item: String },
    /// `--pattern ID [--patterns PATTERNS.toml]`: the list `--patterns` names, or the front
    /// end's, else (`None`) the patterns the manifest declares.
    Pattern {
        id: String,
        patterns: Option<PathBuf>,
    },
}

fn number(flag: &str, value: Option<&String>) -> Result<u64, String> {
    let value = value.ok_or_else(|| format!("{flag} needs a number"))?;
    value
        .parse::<u64>()
        .map_err(|_| format!("{flag} {value:?}: expected a nonnegative integer"))
}

/// The usage error of a `fuzz` command line that names more than one job.
const ONE_JOB: &str = "give one job: --kill, --matched, --fired, --refuted, --cover or --pattern";

/// `kink-flow fuzz`'s options; a job's list is `--mutations` or `--patterns`, else the front
/// end's `files`.
fn fuzz_options(args: &[String], files: &CommandFiles) -> Result<FuzzRequest, String> {
    let mut options = FuzzOptions::default();
    let (mut template, mut mutation, mut mutations) = (None, None, None);
    let (mut rule, mut pattern, mut patterns, mut fired) = (None, None, None, false);
    let (mut refuted, mut cover) = (false, None);
    let (mut budget, mut seed, mut max_work, mut time_limit) = (None, None, None, None);
    let mut stack_stops = None;
    let mut open_stops = None;
    let (mut one_path, mut no_confirm, mut no_filter) = (false, false, false);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        // A retired flag is refused with what replaced it, though no table lists it.
        if !matches!(arg.as_str(), "--reach" | "--attempts") {
            listed(Verb::Fuzz, arg)?;
        }
        match arg.as_str() {
            "--template" if template.is_none() => {
                template = Some(args.next().ok_or("--template needs a template id")?.clone());
            }
            "--kill" if mutation.is_none() => {
                mutation = Some(args.next().ok_or("--kill needs a mutation id")?.clone());
            }
            "--mutations" if mutations.is_none() => {
                mutations = Some(PathBuf::from(
                    args.next().ok_or("--mutations needs a file or directory")?,
                ));
            }
            // No rule is spelled with a leading `--` (a `FILE:LINE`, a label or a compiled id),
            // so an option there is a missing rule, not a rule kink-flow would then refuse.
            flag @ ("--matched" | "--fired" | "--refuted") => {
                if rule.is_some() || cover.is_some() {
                    return Err(ONE_JOB.into());
                }
                let value = args
                    .next()
                    .filter(|value| !value.starts_with("--"))
                    .ok_or_else(|| format!("{flag} needs a rule"))?;
                rule = Some(value.clone());
                fired = flag == "--fired";
                refuted = flag == "--refuted";
            }
            // No obligation's id starts with `--` (`rule:`, `requirement:`, `syntax:`).
            "--cover" => {
                if rule.is_some() || cover.is_some() {
                    return Err(ONE_JOB.into());
                }
                let value = args
                    .next()
                    .filter(|value| !value.starts_with("--"))
                    .ok_or("--cover needs an obligation's id")?;
                cover = Some(value.clone());
            }
            "--reach" => {
                return Err(
                    "--reach RULE is --matched RULE, and --reach RULE --fired is --fired \
                            RULE: each names the predicate its job targets"
                        .into(),
                );
            }
            "--pattern" if pattern.is_none() => {
                pattern = Some(args.next().ok_or("--pattern needs a pattern id")?.clone());
            }
            "--patterns" if patterns.is_none() => {
                patterns = Some(PathBuf::from(args.next().ok_or("--patterns needs a file")?));
            }
            "--attempts" => {
                return Err(
                    "--attempts: there is no seed retry; when kink refuses the shrunk witness the \
                     unshrunk one is confirmed, and nothing more (fz26 D33)"
                        .into(),
                );
            }
            "--cases" if budget.is_none() => {
                let cases = number("--cases", args.next())?;
                if cases == 0 {
                    return Err("--cases 0: give at least one case".into());
                }
                budget = Some(k_rust_fuzz::Budget::Cases(cases));
            }
            "--work" if budget.is_none() => {
                let work = number("--work", args.next())?;
                if work == 0 {
                    return Err("--work 0: give a positive work budget".into());
                }
                budget = Some(k_rust_fuzz::Budget::Work(work));
            }
            "--seed" if seed.is_none() => seed = Some(number("--seed", args.next())?),
            "--max-work" if max_work.is_none() => {
                let work = number("--max-work", args.next())?;
                if work == 0 {
                    return Err("--max-work 0: give a positive bound".into());
                }
                max_work = Some(work);
            }
            "--time-limit-ms" if time_limit.is_none() => {
                time_limit = Some(number("--time-limit-ms", args.next())?);
            }
            "--stack-stops" if stack_stops.is_none() => {
                let count = number("--stack-stops", args.next())?;
                if count == 0 {
                    return Err("--stack-stops 0: give at least one case".into());
                }
                stack_stops = Some(count);
            }
            "--open-stops" if open_stops.is_none() => {
                let count = number("--open-stops", args.next())?;
                if count == 0 {
                    return Err("--open-stops 0: give at least one case".into());
                }
                open_stops = Some(count);
            }
            "--assume-joined" => {
                let name = args
                    .next()
                    .ok_or("--assume-joined needs a finding's name")?;
                if name.trim().is_empty() {
                    return Err("--assume-joined needs a nonempty name".into());
                }
                if !options.assume_joined.contains(name) {
                    options.assume_joined.push(name.clone());
                }
            }
            "--one-path" if !one_path => one_path = true,
            "--no-confirm" if !no_confirm => no_confirm = true,
            "--no-filter" if !no_filter => no_filter = true,
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--cases" | "--work" => {
                return Err(
                    "--cases and --work each set the campaign's one budget: give one of \
                            them, once"
                        .into(),
                );
            }
            _ => return Err(repeated(arg)),
        }
    }
    let template = template.ok_or("give --template ID")?;
    // A `--cover` job takes the rule job's place in the match below, its operand an item's id.
    let covering = cover.is_some();
    if let Some(item) = cover {
        rule = Some(item);
    }
    let job = match (mutation, rule, pattern) {
        (Some(mutation), None, None) => {
            if patterns.is_some() {
                return Err("--patterns belongs to --pattern".into());
            }
            // `--mutations` names the list; else the front end's list names the mutation when it
            // holds the id, and otherwise the id names a flip the front end derives, resolved
            // when the command runs (only then is the definition's source read).
            match (mutations, files.mutations.clone()) {
                (Some(mutations), _) => FuzzJobRequest::Kill {
                    mutation,
                    mutations,
                },
                (None, Some(list))
                    if MutationList::read(&list)
                        .is_ok_and(|read| !read.mutations.iter().any(|m| m.id == mutation)) =>
                {
                    FuzzJobRequest::Derived {
                        mutation,
                        list: Some(list),
                    }
                }
                (None, Some(mutations)) => FuzzJobRequest::Kill {
                    mutation,
                    mutations,
                },
                (None, None) => FuzzJobRequest::Derived {
                    mutation,
                    list: None,
                },
            }
        }
        (None, Some(rule), None) => {
            if mutations.is_some() || patterns.is_some() {
                return Err("--mutations and --patterns belong to --kill and --pattern".into());
            }
            if covering {
                FuzzJobRequest::Cover { item: rule }
            } else if refuted {
                FuzzJobRequest::Refuted { rule }
            } else {
                FuzzJobRequest::Rule { rule, fired }
            }
        }
        (None, None, Some(id)) => {
            if mutations.is_some() {
                return Err("--mutations belongs to --kill".into());
            }
            if !options.assume_joined.is_empty() {
                return Err(
                    "--assume-joined: a pattern job reads no data end, so it takes no assumed \
                     name"
                        .into(),
                );
            }
            let patterns = patterns.or_else(|| files.patterns.clone());
            FuzzJobRequest::Pattern { id, patterns }
        }
        (None, None, None) => {
            return Err(
                "give the job: --kill MUTATION --mutations MUTATIONS.toml, --matched RULE, \
                        --fired RULE, --refuted RULE, --cover ITEM, or --pattern ID [--patterns \
                        PATTERNS.toml]"
                    .into(),
            );
        }
        _ => return Err(ONE_JOB.into()),
    };
    options.confirm = !no_confirm;
    options.filter = !no_filter;
    if let Some(budget) = budget {
        options.budget = budget;
    }
    options.seed = seed.unwrap_or(0);
    options.max_work = max_work;
    options.time_limit_ms = time_limit;
    if let Some(count) = stack_stops {
        options.stack_stops = count;
    }
    if let Some(count) = open_stops {
        options.open_stops = count;
    }
    if one_path {
        options.paths = k_rust_fuzz::PathMode::OnePath;
    }
    Ok(FuzzRequest {
        template,
        job,
        options,
    })
}

/// `admit`'s options: `--found-by TEXT`, `--reason TEXT` (each a nonempty string, the rule of a
/// case document's `provenance` member), `--cache DIR`, `--mutations MUTATIONS`, `--lock FILE` and
/// `--only ID` (only beside `--mutations`), `--compare` and `--progress`; every other argument
/// that does not begin with `-` is a candidate FILE, in order.
fn admit_options(args: &[String]) -> Result<crate::candidates::AdmitOptions, String> {
    let mut options = crate::candidates::AdmitOptions::default();
    let mut args = args.iter();
    let text = |flag: &str, value: Option<&String>| match value {
        Some(text) if !text.is_empty() => Ok(text.clone()),
        Some(_) => Err(format!(
            "{flag} needs a nonempty text: a case document's provenance states no empty member"
        )),
        None => Err(format!("{flag} needs a text")),
    };
    while let Some(arg) = args.next() {
        if !arg.starts_with('-') {
            options.candidates.push(PathBuf::from(arg));
            continue;
        }
        listed(Verb::Admit, arg)?;
        match arg.as_str() {
            "--found-by" if options.provenance.found_by.is_none() => {
                options.provenance.found_by = Some(text(arg, args.next())?);
            }
            "--reason" if options.provenance.reason.is_none() => {
                options.provenance.reason = Some(text(arg, args.next())?);
            }
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--mutations" if options.mutations.is_none() => {
                let list = args.next().ok_or("--mutations needs a mutation list")?;
                options.mutations = Some(PathBuf::from(list));
            }
            "--lock" if options.lock.is_none() => {
                let file = args.next().ok_or("--lock needs a file")?;
                options.lock = Some(PathBuf::from(file));
            }
            "--only" => {
                let id = args.next().ok_or("--only needs a mutation id")?;
                if !options.only.contains(id) {
                    options.only.push(id.clone());
                }
            }
            "--compare" if !options.compare => options.compare = true,
            "--progress" if !options.progress => options.progress = true,
            _ => return Err(repeated(arg)),
        }
    }
    if !options.only.is_empty() && options.mutations.is_none() {
        return Err(
            "--only needs --mutations: it selects the mutations of the list each candidate is \
             judged on"
                .to_owned(),
        );
    }
    if options.lock.is_some() && options.mutations.is_none() {
        return Err(
            "--lock needs --mutations: the corpus record is read for what the corpus \
                    kills of a mutation list"
                .to_owned(),
        );
    }
    Ok(options)
}

/// `accept`'s options: `--projection NAME` (checked present by [`FlowCommand::parse`]),
/// `--only CASE` (repeatable, each case once), `--cache DIR` and `--output json|text`.
fn accept_options(args: &[String]) -> Result<(crate::accept::AcceptOptions, OutputFormat), String> {
    let mut options = crate::accept::AcceptOptions::default();
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Accept, arg)?;
        match arg.as_str() {
            "--projection" if options.projection.is_empty() => {
                let name = args
                    .next()
                    .filter(|name| !name.is_empty())
                    .ok_or("--projection needs a projection's name")?;
                options.projection.clone_from(name);
            }
            "--only" => {
                let case = args.next().ok_or("--only needs a case's id")?;
                if !options.only.contains(case) {
                    options.only.push(case.clone());
                }
            }
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--output" if output.is_none() => {
                let value = args.next().ok_or("--output needs json or text")?;
                output = Some(match value.as_str() {
                    "json" => OutputFormat::Json,
                    "text" => OutputFormat::Text,
                    _ => return Err(format!("--output {value:?}: expected json or text")),
                });
            }
            _ => return Err(repeated(arg)),
        }
    }
    Ok((options, output.unwrap_or_default()))
}

/// `gc`'s options: `--cache DIR`, `--dry-run`, `--older-than DAYS`, `--all`, and `--output
/// json|text`.
fn gc_options(args: &[String]) -> Result<(crate::gc::GcOptions, OutputFormat), String> {
    let mut options = crate::gc::GcOptions::default();
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Gc, arg)?;
        match arg.as_str() {
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            "--dry-run" if !options.dry_run => options.dry_run = true,
            "--older-than" if options.older_than_days.is_none() => {
                let value = args
                    .next()
                    .ok_or("--older-than needs a positive integer number of days")?;
                let days = value
                    .parse::<std::num::NonZeroU64>()
                    .map_err(|_| format!("--older-than {value:?}: expected a positive integer"))?;
                options.older_than_days = Some(days.get());
            }
            "--all" if !options.all => options.all = true,
            "--output" if output.is_none() => {
                let value = args.next().ok_or("--output needs json or text")?;
                output = Some(match value.as_str() {
                    "json" => OutputFormat::Json,
                    "text" => OutputFormat::Text,
                    _ => return Err(format!("--output {value:?}: expected json or text")),
                });
            }
            _ => return Err(repeated(arg)),
        }
    }
    Ok((options, output.unwrap_or_default()))
}

fn report_options(args: &[String]) -> Result<(ReportOptions, OutputFormat), String> {
    let mut options = ReportOptions::default();
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        listed(Verb::Report, arg)?;
        match arg.as_str() {
            "--output" if output.is_none() => output = Some(output_format(args.next())?),
            "--cache" if options.cache.is_none() => {
                let directory = args.next().ok_or("--cache needs a directory")?;
                options.cache = Some(PathBuf::from(directory));
            }
            _ => return Err(repeated(arg)),
        }
    }
    Ok((options, output.unwrap_or_default()))
}

/// `kink-flow fuzz FLOW.toml TEMPLATES.toml --template ID (--kill MUTATION --mutations
/// MUTATIONS.toml | --matched RULE | --fired RULE | --pattern ID [--patterns PATTERNS.toml]) [options]
/// [--no-confirm] [--no-filter]`: the fuzz document ([`crate::fuzz`]) and the exit status of
/// its `stopped` ([`fuzz_status`]): [`EXIT_YES`] for a witness or `equivalent`, [`EXIT_NO`] for a
/// confirmed witness, needing no premise `FLOW.toml` lacks, of a mutation expected to survive;
/// [`EXIT_UNANSWERED`] when the search ended without a witness kink accepts, or with a witness of
/// such a mutation that does not refute its expectation (unconfirmed, or resting on a premise
/// `FLOW.toml` lacks); [`EXIT_UNASKED`]
/// when an input, the template or the mutation is refused (`refused`), the campaign is
/// `not-comparable`, or it `aborted` (the README's and the guide's table).
pub fn fuzz(manifest: &Path, templates: &Path, request: &FuzzRequest) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Fuzz {
            templates: templates.to_path_buf(),
            request: request.clone(),
        },
    )
}

/// `kink-flow query FLOW.toml PATTERNS.toml [--only ID]... [--verify] [--full] [--lock FILE
/// [--locked]] [--cache DIR]`, the list `patterns` in place of the patterns the manifest declares
/// ([`query_declared`] asks those): the query document (flow F-18, [`crate::query`]) and the exit
/// status ([`query_status`]): the join of every asked (pattern, program)'s answer, `hit` or `no`
/// [`EXIT_YES`], a refuted claim, an unmet `expect`, a stale lock and a `--verify` mismatch
/// [`EXIT_NO`], `unknown`, an inconclusive `expect` and an undecided lock [`EXIT_UNANSWERED`],
/// and `invalid-pattern` or a failed search [`EXIT_UNASKED`]; [`EXIT_UNASKED`] also when the
/// manifest, the pattern list, the lock, the specification or a program is refused or an
/// answer's record or the lock could not be written.
pub fn query(manifest: &Path, patterns: &Path, options: &QueryOptions) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Query {
            patterns: Some(patterns.to_path_buf()),
            options: options.clone(),
            progress: false,
        },
    )
}

/// `kink-flow query FLOW.toml [--only ID]... [...]`: [`query`] of the patterns the manifest
/// declares (`[[patterns]]`, [`crate::pattern::declared_patterns`]), with kink-flow's own front
/// end, which compiles no KRS package.
pub fn query_declared(manifest: &Path, options: &QueryOptions) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Query {
            patterns: None,
            options: options.clone(),
            progress: false,
        },
    )
}

/// The refusal of an `--only` id that names no pattern of `list`.
fn only_refused(list: &PatternList, only: &[String]) -> Result<(), ManifestError> {
    match only
        .iter()
        .find(|id| !list.patterns.iter().any(|p| &p.id == *id))
    {
        None => Ok(()),
        Some(id) => Err(ManifestError::new(
            "--only",
            format!(
                "no pattern of the corpus has the id {id:?} ({})",
                ids(list.patterns.iter().map(|p| p.id.as_str()))
            ),
        )),
    }
}

/// `kink-flow report FLOW.toml [--cache DIR] [--output json|verdicts]`: the run document the last
/// `run` wrote, as `run` printed it, and the status its contents give ([`run_status`]), so that
/// `report` exits on the answer as the run did; or a `kink-flow-report` document saying why there
/// is none (`missing`, `unreadable`) and [`EXIT_UNASKED`], which is also the status when the
/// manifest does not decode. `--output verdicts` renders the same document ([`crate::verdicts`]).
pub fn report(manifest: &Path, options: &ReportOptions) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Report {
            options: options.clone(),
            output: OutputFormat::Json,
        },
    )
}

/// `kink-flow run FLOW.toml MUTATIONS [--only ID]... [--verify] [--lock FILE [--locked]]
/// [--cache DIR]`: the run document (README 5.6, 7.5) and the exit status ([`run_status`]):
/// [`EXIT_YES`] when every selected mutation got its verdict (survivors included); [`EXIT_NO`]
/// when `--verify` found a cached outcome or memo record that differs from a live one, or
/// `--locked` found that the run would change its lock; [`EXIT_UNANSWERED`] when a mutation is
/// `timeout` or `unknown`; [`EXIT_UNASKED`] when the manifest, the mutation list, the lock, the
/// specification or a program is refused, a selected mutation is invalid (`invalid-mutation` or
/// `not-admitted`: [`invalid_mutations`]; a `not-admitted` one with reason [`CONSISTENCY_OPEN`]
/// is [`EXIT_UNANSWERED`] instead, unless a waiver names it), a run failed, a cache file could not be written, no
/// program is comparable, or a baseline run no longer matches its cached result (the run then
/// stops); a run with several of these exits with their [`exit_join`].
pub fn run(manifest: &Path, mutations: &Path, options: &RunOptions) -> (Value, u8) {
    run_mode(manifest, mutations, options, RunMode::Search)
}

/// `kink-flow run` ([`RunMode::Search`]) or `kink-flow run --verify` ([`RunMode::Verify`]);
/// see [`run`].
pub fn run_mode(
    manifest: &Path,
    mutations: &Path,
    options: &RunOptions,
    mode: RunMode,
) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Run {
            mutations: mutations.to_path_buf(),
            options: options.clone(),
            mode,
            output: OutputFormat::Json,
            progress: false,
        },
    )
}

/// The number of a run document's rows whose mutation its author must fix before it is judged:
/// status `invalid-mutation` (it does not resolve, or a front end refused it) or `not-admitted` (its
/// mutant does not compile, may have no model: `inconsistent-mutant` or `consistency-open`, or
/// declares a plain symbol with no stated one value: `plain-one-value`). Every other status is a
/// verdict about the corpus or a fault of the tool or the host, not of the mutation. A
/// `consistency-open` row is counted here, as the document's counts are by status, though its
/// exit status is [`EXIT_UNANSWERED`] ([`mutation_exit_status`]).
pub fn invalid_mutations(document: &Value) -> u64 {
    [crate::search::INVALID_MUTATION, "not-admitted"]
        .iter()
        .map(|status| document["counts"][*status].as_u64().unwrap_or(0))
        .sum()
}

/// `kink-flow coverage FLOW.toml [--tier 1|2] [--depth N] [--verify] [--lock FILE [--locked]]
/// [--cache DIR]`: the coverage document
/// ([`crate::coverage`]) and the exit status ([`coverage_status`]): [`EXIT_YES`] when every
/// program is comparable and meets its expectation, if it has one; [`EXIT_NO`] when an
/// expectation is unmet or `--verify` found a mismatch; [`EXIT_UNANSWERED`] for a program that
/// times out or is unknown, or an expectation that is inconclusive; [`EXIT_UNASKED`] when the
/// manifest, the specification, a `[coverage]` value or a program is refused, a run failed or a
/// record could not be written. An open obligation is not a finding.
pub fn coverage(manifest: &Path, options: &CoverageOptions) -> (Value, u8) {
    on_manifest(
        manifest,
        &FlowCommand::Coverage {
            options: options.clone(),
            output: OutputFormat::Json,
            progress: false,
        },
    )
}

/// `kink-flow check FLOW.toml`: the check document and the exit status.
pub fn check(manifest: &Path) -> (Value, u8) {
    check_with(manifest, &CheckOptions::default())
}

/// `kink-flow check FLOW.toml [--mutations MUTATIONS] [--cache DIR]`: the check document and the
/// exit status, the other flows `options.with` names read ([`crate::check::with_flows`]). With a
/// mutation list, every mutation is also resolved against the admitted specification and no
/// program runs ([`crate::check`]): [`check_corpus_mutations`] then
/// [`check_mutations_document`], with only the other flows read between them.
pub fn check_with(manifest: &Path, options: &CheckOptions) -> (Value, u8) {
    on_manifest(manifest, &FlowCommand::Check(options.clone()))
}

/// `check --mutations` before it is rendered: the admission of the specification and the
/// programs, the mutation list, and, when the specification is admitted and the list decodes, the
/// check of every mutation ([`MutationCheck`]) and the coverage that decided `unmatched-rule` and
/// `unapplied-rule`. A front end adds its own findings to [`Self::mutations`] (the admitted
/// specification is `admission.spec`) and renders with [`check_mutations_document`].
#[derive(Debug)]
pub struct CorpusMutationCheck {
    pub admission: FlowAdmission,
    /// The decoded list, or why it does not decode.
    pub list: Result<MutationList, ManifestError>,
    /// `None` when the specification is refused or the list does not decode.
    pub mutations: Option<MutationCheck>,
    /// `None` when the specification is refused.
    pub coverage: Option<CorpusCoverage>,
}

/// Admit `manifest`'s specification and programs, read the cached coverage (from `cache`, default
/// `.kink-flow/` next to `FLOW.toml`; nothing is written) and check every mutation of `list`;
/// nothing is compiled or run.
pub fn check_corpus_mutations(
    manifest: &FlowManifest,
    list: Result<MutationList, ManifestError>,
    cache: Option<&Path>,
) -> CorpusMutationCheck {
    // A list whose expectations name a projection the flow does not declare is refused, as `run`
    // refuses it.
    let list = list.and_then(|list| list.check_flow(manifest).map(|()| list));
    let cache_dir = crate::results::cache_directory(manifest, cache);
    let mut admission_mismatches = Vec::new();
    let (record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache_dir,
            read_only: true,
            verify: false,
        }),
        crate::memo::MemoUse::On,
        &mut admission_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        return CorpusMutationCheck {
            admission: FlowAdmission {
                record,
                spec: None,
                programs: Vec::new(),
                stop: manifest.stop_value(),
                observe: manifest.observe_value(),
                projections: manifest.projections_value(),
                with: None,
                definition_metrics: None,
            },
            list,
            mutations: None,
            coverage: None,
        };
    };
    let (programs, coverage, definition_metrics) = {
        let mut session = inputs.session(&spec);
        let programs = manifest
            .programs
            .iter()
            .map(|program| session.admit(program))
            .collect::<Vec<_>>();
        let cache = cache_directory(manifest, cache);
        let mut programs = programs;
        crate::check::expect_recorded(&spec, manifest, &session, &cache, &mut programs);
        let metrics =
            crate::check::definition_metrics(&spec, manifest, &session, &cache, &programs);
        let coverage = corpus_coverage(&spec, manifest, &session, &cache, &programs);
        (programs, coverage, metrics)
    };
    let mutations = list
        .as_ref()
        .ok()
        .map(|list| check_mutations(manifest, &spec.loaded, list, Some(&coverage)));
    CorpusMutationCheck {
        admission: FlowAdmission {
            record,
            spec: Some(spec),
            programs,
            stop: manifest.stop_value(),
            observe: manifest.observe_value(),
            projections: manifest.projections_value(),
            with: None,
            definition_metrics,
        },
        list,
        mutations,
        coverage: Some(coverage),
    }
}

/// The document of `check --mutations` and its exit status: the check document
/// ([`check_document`]) with `mutation_list`, `mutations` and `coverage`, and the exit status:
/// [`EXIT_UNASKED`] when the specification, a program or the list is refused, or a mutation is
/// (by resolution or by a finding with `refusal: true`), since each must be fixed before `run`
/// can judge it; else [`EXIT_NO`] when a fact known before any mutant runs makes a verdict
/// impossible ([`FlowAdmission::verdicts_possible`]), the finding `check` exists to make; else
/// [`EXIT_YES`]. Warnings decide no status. Next steps are spelled by `spelling`.
pub fn check_mutations_document(
    checked: &CorpusMutationCheck,
    spelling: &dyn CommandSpelling,
) -> (Value, u8) {
    let mut document = check_document(&checked.admission);
    match &checked.list {
        Err(error) => {
            document["mutation_list"] = json!({"outcome": "refused", "detail": error.to_string()});
        }
        Ok(_) if checked.admission.spec.is_none() => {}
        Ok(_) => {
            document["mutation_list"] = json!({"outcome": "ok", "detail": null});
            if let Some(mutations) = &checked.mutations {
                document["mutations"] = mutations.value();
                // Present only where the list names a generated grammar set (U34h).
                if !mutations.grammar_sets.is_empty() {
                    document["grammar_sets"] = json!(mutations.grammar_sets);
                }
            }
            if let Some(coverage) = &checked.coverage {
                document["coverage"] = coverage.value(spelling);
            }
        }
    }
    let refused = checked.list.is_err()
        || checked
            .mutations
            .as_ref()
            .is_some_and(MutationCheck::refused);
    let status = if refused {
        EXIT_UNASKED
    } else {
        admission_status(&checked.admission)
    };
    (document, status)
}

/// `check`'s `document` and `status` with the flow's `implementations`, each `ok` or refused as
/// `compare` refuses it ([`crate::check::implementations_checked`]), and its `checks` likewise
/// ([`crate::check::checks_checked`]), a refused one joining the status as a question that cannot
/// be asked; a flow that declares neither gives them unchanged.
fn with_implementations(
    manifest: &FlowManifest,
    front: &FrontEnd<'_>,
    (mut document, status): (Value, u8),
) -> (Value, u8) {
    let vocabulary = front
        .implementations
        .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary);
    let mut status = status;
    if let Some(entries) = crate::check::implementations_checked(manifest, vocabulary) {
        status = exit_join(status, crate::check::implementations_status(Some(&entries)));
        document["implementations"] = entries;
    }
    // Each `[[check]]`, `ok` or refused as `compare` refuses it (stage `check`).
    if let Some(entries) = crate::check::checks_checked(manifest, vocabulary) {
        status = exit_join(status, crate::check::implementations_status(Some(&entries)));
        document["checks"] = entries;
    }
    (document, status)
}

/// `kink-flow check FLOW.toml` without a mutation list: admission alone, each case's expectation
/// checked against its current result record in the cache `options` names
/// ([`crate::check::admit_checked`]), the other flows the command line names read
/// ([`crate::check::with_flows`]), and the exit status of the admission ([`admission_status`]);
/// an expectation and a warning decide no exit status, since `check` runs nothing and asks only
/// whether verdicts are possible; the rows of a definition-sourced metric with `max_regression`
/// are the one part read from records that adds a status, `compare`'s metric view statuses
/// ([`crate::check::definition_metric_status`]).
fn check_admission(manifest: &FlowManifest, options: &CheckOptions) -> (Value, u8) {
    let mut admission = crate::check::admit_checked(manifest, options.cache.as_deref());
    crate::check::with_flows(manifest, &options.with, &mut admission);
    let status = admission_status(&admission);
    (check_document(&admission), status)
}

/// The exit status of `check`'s admission: `check` asks whether every verdict the corpus promises
/// is possible before any mutant runs. A refused specification or program, or a refused other
/// flow the command line names, could not be asked about ([`EXIT_UNASKED`]: fix it); a program every baseline run
/// of which is excluded, or a baseline with no data under `[spec] assume_joined`, is the finding
/// that says no ([`EXIT_NO`]); else [`EXIT_YES`] ([`FlowAdmission::verdicts_possible`]). Joined
/// with it ([`exit_join`]), the rows of each definition-sourced metric with `max_regression`, by
/// `compare`'s metric view statuses ([`crate::check::definition_metric_status`]): 1 for a
/// regression beyond the gate, 3 for a case with no baseline or no value, 2 for an unreadable
/// baseline; no other part of `check` decides a status from a record it reads.
fn admission_status(admission: &FlowAdmission) -> u8 {
    if !admission.all_admitted()
        || admission
            .with
            .as_ref()
            .is_some_and(crate::check::FlowsGiven::refused)
    {
        EXIT_UNASKED
    } else {
        exit_join(
            if admission.verdicts_possible() {
                EXIT_YES
            } else {
                EXIT_NO
            },
            crate::check::definition_metric_status(admission.definition_metrics.as_ref()),
        )
    }
}

/// The check document's members, and under the Z3 profile `z3` ([`crate::with_z3_build`]); every
/// document a verb gives for a manifest that does not decode is built from it
/// ([`Verb::manifest_refused`]), so each names the build as the verb's own documents do.
fn header(spec: Value, programs: Vec<Value>, data: Value, result: Value) -> Value {
    crate::with_z3_build(json!({
        "schema": "kink-flow-check",
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "spec": spec,
        "programs": programs,
        "data": data,
        "result": result,
        "mutation_list": null,
        "mutations": null,
        "coverage": null,
    }))
}

/// The document of a manifest that does not decode: the spec is refused at stage
/// `manifest` with the error, which names the key or program.
pub fn manifest_refused(error: &ManifestError) -> Value {
    header(
        json!({
            "outcome": "refused",
            "stage": "manifest",
            "reason": "invalid-manifest",
            "detail": error.to_string(),
            "files": [],
            "exclusion": null,
            "short_circuit": null,
            "baseline_findings": null,
        }),
        Vec::new(),
        Value::Null,
        Value::Null,
    )
}

/// The check document of an admission. `spec.exclusion` is the definition exclusion of the admitted
/// specification ([`crate::exclusion::definition_exclusion`], null when there is none or the
/// specification is refused), and `spec.short_circuit` the rules its short-circuit analysis flags
/// ([`crate::exclusion::short_circuit`], null when it flags none), which make no program
/// `excluded`: a run of such a definition is judged by its own list of readings. A program is `ok`,
/// `refused` (stage, reason and detail of the refusal), or `excluded`: admitted, but every run of
/// it on the baseline is excluded before it runs (stage `definition` or `initial-state`, the
/// exclusion's name as reason, and why). `data` is the baseline's full critical-pair check under
/// `[spec] assume_joined`, as the run, `coverage` and `query` documents print it (kink-native
/// `DataFacts::value`), and `spec.baseline_findings` says why the baseline has no data
/// ([`baseline_findings`]); `result` names the slots and the cells the programs' second slot
/// compares ([`crate::observed::ResultProjection::value`]); all three are null when the
/// specification is refused.
pub fn check_document(admission: &FlowAdmission) -> Value {
    let record = &admission.record;
    let refusal = record.refusal.as_ref();
    let exclusion = admission
        .spec
        .as_ref()
        .filter(|spec| spec.exclusions.definition_exclusion().is_some())
        .map_or(Value::Null, |spec| {
            crate::exclusion::definition_exclusion(
                spec,
                &crate::evidence::EndReader::of(&spec.compiled),
            )
        });
    let short_circuit = admission
        .spec
        .as_ref()
        .filter(|spec| spec.exclusions.short_circuit_flagged())
        .map_or(Value::Null, |spec| {
            crate::exclusion::short_circuit(spec, &crate::evidence::EndReader::of(&spec.compiled))
        });
    let spec = json!({
        "outcome": if refusal.is_some() { "refused" } else { "admitted" },
        "stage": refusal.map(|r| &r.stage),
        "reason": refusal.map(|r| &r.reason),
        "detail": refusal.map(|r| &r.detail),
        "files": record
            .files
            .iter()
            .map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()}))
            .collect::<Vec<_>>(),
        "exclusion": exclusion,
        "short_circuit": short_circuit,
        "baseline_findings": admission
            .spec
            .as_ref()
            .map_or(Value::Null, |spec| baseline_findings(&spec.data)),
    });
    let programs = admission
        .programs
        .iter()
        .map(|program| match (&program.outcome, &program.exclusion) {
            // A program rejected before it runs, as its entry states (met), or admitted though
            // its entry states it is not (unmet): neither is refused, and neither runs.
            (Err(refusal), _) if program.rejected.is_some() => json!({
                "id": program.id,
                "outcome": "rejected",
                "stage": refusal.stage,
                "reason": refusal.reason,
                "detail": refusal.detail,
            }),
            (Ok(_), _) if program.rejected.is_some() => json!({
                "id": program.id,
                "outcome": "accepted",
                "stage": null,
                "reason": null,
                "detail": null,
            }),
            (Err(refusal), _) => json!({
                "id": program.id,
                "outcome": "refused",
                "stage": refusal.stage,
                "reason": refusal.reason,
                "detail": refusal.detail,
            }),
            (Ok(_), Some(exclusion)) => json!({
                "id": program.id,
                "outcome": "excluded",
                "stage": exclusion.scope.name(),
                "reason": exclusion.exclusion.name(),
                "detail": exclusion.detail(),
            }),
            (Ok(_), None) => json!({
                "id": program.id,
                "outcome": "ok",
                "stage": null,
                "reason": null,
                "detail": null,
            }),
        })
        .zip(&admission.programs)
        .map(|(mut row, program)| {
            // A case's expectation (`crate::expect`); absent without one.
            if let Some(expectation) = &program.expectation {
                row["expectation"] = expectation.clone();
            }
            // A case's provenance, shown as stated; absent without one.
            if let Some(provenance) = &program.provenance {
                row["provenance"] = provenance.value();
            }
            // The case's warnings (`unread-scope`); absent without one.
            if !program.warnings.is_empty() {
                row["warnings"] = program
                    .warnings
                    .iter()
                    .map(crate::check::CaseWarning::value)
                    .collect();
            }
            row
        })
        .collect();
    let data = admission
        .spec
        .as_ref()
        .map_or(Value::Null, |spec| spec.data.value());
    let result = admission
        .spec
        .as_ref()
        .map_or(Value::Null, |spec| spec.result.value());
    let mut document = header(spec, programs, data, result);
    // Absent without a stop, so a document without one is the document it was before stops.
    if let Some(stop) = &admission.stop {
        document["stop"] = stop.clone();
    }
    // The resolved observation declaration; absent without `[observe]`.
    if let Some(observe) = &admission.observe {
        document["observe"] = observe.clone();
    }
    // What the runs compare their states up to where they look for a return; absent without
    // `[observe]` or an admitted specification (Foldiboy round 4, R4-2).
    if let Some(cycle_cells) = admission
        .spec
        .as_ref()
        .and_then(|spec| spec.cycle_cells.as_ref())
    {
        document["cycle_cells"] = crate::report::cycle_cells_value(cycle_cells);
    }
    // The other flows the command line names; absent without one.
    if let Some(with) = &admission.with {
        document["with"] = with.value();
    }
    // The projections the flow declares; absent without `[[projection]]`.
    if let Some(projections) = &admission.projections {
        document["projections"] = projections.clone();
    }
    // Each definition-sourced metric's cases against their baselines; absent without one.
    if let Some(metrics) = &admission.definition_metrics {
        document["definition_metrics"] = metrics.clone();
    }
    document
}

/// Why the baseline has no data under `[spec] assume_joined`, so that no mutation can have a
/// verdict but `unknown` (`baseline-findings`) and no query a `no`: null when it has data, else
/// `{detail, findings, incomplete}`. `findings` lists each finding no name assumes,
/// `{name, verdict, description, next}`, `next` being what to do about it
/// ([`finding_next`]); `incomplete` is null, or `{detail, next}` when the check did not read the
/// whole definition (kink-native `DataFacts::incomplete`); `detail` says both in one text,
/// naming at most [`crate::exclusion::DETAIL_CAUSES`] findings.
#[must_use]
pub fn baseline_findings(data: &kink_native::data::DataFacts) -> Value {
    if data.has_data() {
        return Value::Null;
    }
    let unnamed = data.unnamed();
    let incomplete = data.incomplete();
    let mut reasons = Vec::new();
    if !unnamed.is_empty() {
        reasons.push(format!(
            "has {} finding(s) that [spec] assume_joined leaves unnamed",
            unnamed.len()
        ));
    }
    if let Some(why) = &incomplete {
        reasons.push(format!("did not read the whole definition ({why})"));
    }
    let mut items = unnamed
        .iter()
        .map(|finding| {
            format!(
                "{} ({}: {}): {}",
                finding.name.as_deref().map_or_else(
                    || "a finding with no name".to_owned(),
                    |name| format!("`{name}`")
                ),
                finding.verdict.name(),
                finding.description,
                finding_next(finding)
            )
        })
        .collect::<Vec<_>>();
    let shown = items.len().min(crate::exclusion::DETAIL_CAUSES);
    let more = items.len() - shown;
    items.truncate(shown);
    if more > 0 {
        items.push(format!("and {more} more (findings)"));
    }
    if incomplete.is_some() {
        items.push(format!(
            "for what the check did not read: {INCOMPLETE_NEXT}"
        ));
    }
    json!({
        "detail": format!(
            "the baseline's full critical-pair check {}, so no end of the definition is data: \
             every mutation with a program to run is unknown (baseline-findings) and no query \
             answers no; {}",
            reasons.join(" and "),
            items.join("; ")
        ),
        "findings": unnamed
            .iter()
            .map(|finding| json!({
                "name": finding.name,
                "verdict": finding.verdict.name(),
                "description": finding.description,
                "next": finding_next(finding),
            }))
            .collect::<Vec<_>>(),
        "incomplete": incomplete.map(|why| json!({"detail": why, "next": INCOMPLETE_NEXT})),
    })
}

/// What to do when the full critical-pair check did not read the whole definition: no name
/// assumes what the check did not read, so only k-rust's checker can remove it.
const INCOMPLETE_NEXT: &str = "report it: it is a limit of k-rust's checker, and no [spec] \
                               assume_joined name can assume a part of the definition the check \
                               did not read";

/// What to do about a finding that `[spec] assume_joined` leaves unnamed, by what it is
/// (kink-native `FindingVerdict`): a name assumes the finding away, so naming it is right only
/// where the definition is right and the checker could not show it. A decided finding is a fact
/// about the definition as written and no name assumes it (admission refuses one,
/// `decided`); a genuine one has a ground input with two normal forms, so a name would be a
/// premise known to be false; an undecided one may be a limit of the checker, which the author
/// reviews; a finding with no name cannot be named at all.
#[must_use]
pub fn finding_next(finding: &kink_native::data::NamedFinding) -> String {
    use kink_native::data::FindingVerdict;
    let Some(name) = &finding.name else {
        return "fix the definition: the finding has no name, so no [spec] assume_joined entry \
                assumes it"
            .to_owned();
    };
    match finding.verdict {
        FindingVerdict::Decided => "fix the definition: a decided finding is a fact about the \
                                    definition as written, which no [spec] assume_joined name \
                                    assumes"
            .to_owned(),
        FindingVerdict::Genuine => format!(
            "fix the definition: a ground input of this pair has two normal forms, so the pair \
             does not join; [spec] assume_joined refuses `{name}` (decided), a premise known to \
             be false"
        ),
        FindingVerdict::Undecided => format!(
            "review it: if the definition is right here and the checker only could not show it \
             (the pair joins, the equation agrees with its hook or applies as written, the \
             precondition is met), name `{name}` in [spec] assume_joined; otherwise fix the \
             definition"
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A value the option parsers accept for the value name `name` of a listed option.
    fn value(name: &str) -> &'static str {
        match name {
            "cost|corpus" => "cost",
            "json|verdicts"
            | "json|text|verdicts"
            | "json|summary-json|text|verdicts"
            | "json|text" => "json",
            "1|2" => "1",
            "N" | "W" | "S" | "T" | "DAYS" => "1",
            _ => "value",
        }
    }

    /// Every option a verb's table lists is one its parser accepts: given alone with a value of
    /// its kind, no option is an unexpected argument (the parser may still ask for the rest of
    /// the command line). With [`listed`], which refuses every flag the table does not list, the
    /// table and the parser accept the same flags.
    #[test]
    fn every_listed_option_is_one_the_parser_accepts() {
        for verb in Verb::ALL {
            for option in verb.options() {
                let mut args = vec![option.flag().to_owned()];
                if let Some((_, name)) = option.spelling.split_once(' ') {
                    args.push(value(name).to_owned());
                }
                let error = match verb {
                    Verb::Check => check_options(&args).err(),
                    Verb::Coverage => coverage_options(&args).err(),
                    Verb::Run => run_options(&args).err(),
                    Verb::Report => report_options(&args).err(),
                    Verb::Query => query_options(&args).err(),
                    Verb::Fuzz => fuzz_options(&args, &CommandFiles::default()).err(),
                    Verb::Compare => compare_options(&args).err(),
                    Verb::Prune => prune_options(&args).err(),
                    Verb::Admit => admit_options(&args).err(),
                    Verb::Accept => accept_options(&args).err(),
                    Verb::Gc => gc_options(&args).err(),
                };
                assert!(
                    !error.as_deref().is_some_and(|error| {
                        error.starts_with("unexpected argument")
                            || error.starts_with("invalid option")
                    }),
                    "{} {args:?}: {error:?}",
                    verb.as_str()
                );
            }
            let unlisted = ["--unlisted".to_owned()];
            let error = match verb {
                Verb::Check => check_options(&unlisted).err(),
                Verb::Coverage => coverage_options(&unlisted).err(),
                Verb::Run => run_options(&unlisted).err(),
                Verb::Report => report_options(&unlisted).err(),
                Verb::Query => query_options(&unlisted).err(),
                Verb::Fuzz => fuzz_options(&unlisted, &CommandFiles::default()).err(),
                Verb::Compare => compare_options(&unlisted).err(),
                Verb::Prune => prune_options(&unlisted).err(),
                Verb::Admit => admit_options(&unlisted).err(),
                Verb::Accept => accept_options(&unlisted).err(),
                Verb::Gc => gc_options(&unlisted).err(),
            };
            assert_eq!(error.as_deref(), Some("invalid option '--unlisted'"));
        }
    }

    /// `check` and `prune` name several flows by their manifests (PJ-31), and every command line
    /// of one flow parses as before: `prune FLOW.toml MUTATIONS [PATTERNS.toml]` takes a list
    /// operand, which no manifest can be (a list has no top-level `spec`), and `prune FLOW.toml`
    /// alone, or followed by manifests, names flows; `check FLOW.toml FLOW.toml...` names the
    /// other flows of the check. No verb takes `--with`.
    #[test]
    fn check_and_prune_name_flows_by_their_manifests() {
        let dir =
            std::env::temp_dir().join(format!("kink-flow-flow-operands-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let flow = dir.join("FLOW.toml");
        let other = dir.join("OTHER.toml");
        let list = dir.join("MUTATIONS.toml");
        let patterns = dir.join("PATTERNS.toml");
        std::fs::write(&flow, "[spec]\nentry = \"a.k\"\nmain_module = \"A\"\n").unwrap();
        std::fs::write(&other, "[spec]\nentry = \"b.k\"\nmain_module = \"B\"\n").unwrap();
        std::fs::write(&list, "[[mutation]]\nid = \"m\"\n").unwrap();
        std::fs::write(&patterns, "[[pattern]]\nid = \"p\"\n").unwrap();
        let args = |rest: &[&Path]| {
            rest.iter()
                .map(|path| path.display().to_string())
                .collect::<Vec<_>>()
        };
        let line = |verb: &str, rest: &[&Path], tail: &[&str]| {
            std::iter::once(verb.to_owned())
                .chain(args(rest))
                .chain(tail.iter().map(|arg| (*arg).to_owned()))
                .collect::<Vec<_>>()
        };
        assert!(is_flow_manifest(&flow) && !is_flow_manifest(&list) && !is_flow_manifest(&dir));
        let given = line("prune", &[&flow, &list, &patterns], &["--full"]);
        let (verb, manifest, files, flows, rest) = operands(&given).unwrap();
        assert_eq!((verb, manifest), (Verb::Prune, flow.clone()));
        assert_eq!(files.mutations, Some(list.clone()));
        assert_eq!(files.patterns, Some(patterns.clone()));
        assert!(flows.is_empty());
        assert_eq!(rest, ["--full"]);
        let given = line("prune", &[&flow, &other], &["--output", "text"]);
        let (_, _, files, flows, rest) = operands(&given).unwrap();
        assert_eq!(files.mutations, None);
        assert_eq!(flows, [flow.clone(), other.clone()]);
        assert_eq!(rest, ["--output", "text"]);
        let given = line("prune", &[&flow], &["--full"]);
        let (_, _, files, flows, _) = operands(&given).unwrap();
        assert_eq!((files.mutations, flows), (None, vec![flow.clone()]));
        let given = line("check", &[&flow, &other, &flow], &["--cache", "c"]);
        let (verb, _, _, flows, rest) = operands(&given).unwrap();
        assert_eq!(verb, Verb::Check);
        assert_eq!(flows, [flow.clone(), other.clone(), flow.clone()]);
        assert_eq!(rest, ["--cache", "c"]);
        let given = line("check", &[&flow], &[]);
        assert!(operands(&given).unwrap().3.is_empty());
        assert!(
            Verb::ALL
                .into_iter()
                .all(|verb| !verb.options().iter().any(|o| o.flag() == "--with"))
        );
        assert_eq!(
            check_options(&["--with".to_owned(), "x".to_owned()])
                .err()
                .as_deref(),
            Some("invalid option '--with'")
        );
        assert!(verb_help(Verb::Check).contains("check FLOW.toml [FLOW.toml]..."));
        assert!(verb_help(Verb::Prune).contains("[FLOW.toml]..."));
        assert_eq!(joint_status([EXIT_YES, EXIT_NO]), EXIT_NO);
        assert_eq!(joint_status([EXIT_UNANSWERED, EXIT_UNASKED]), EXIT_UNASKED);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// `accept --only` keeps each case once, in order; `--projection` is required and given once.
    #[test]
    fn accept_takes_one_projection_and_its_cases_once() {
        let args = [
            "--only",
            "b",
            "--projection",
            "p",
            "--only",
            "a",
            "--only",
            "b",
        ]
        .map(str::to_owned);
        let (options, output) = accept_options(&args).unwrap();
        assert_eq!(options.projection, "p");
        assert_eq!(options.only, ["b", "a"]);
        assert_eq!(output, OutputFormat::Json);
        let twice = ["--projection", "p", "--projection", "q"].map(str::to_owned);
        assert_eq!(
            accept_options(&twice).err().as_deref(),
            Some("--projection specified more than once")
        );
        let error = FlowCommand::parse("accept", CommandFiles::default(), &[]).unwrap_err();
        assert!(
            error.starts_with("accept needs --projection NAME"),
            "{error}"
        );
    }

    /// `compare --jobs N` takes a positive integer, given once; without it, one run at a time.
    #[test]
    fn compare_jobs_is_a_positive_integer() {
        let parse = |args: &[&str]| {
            compare_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        assert_eq!(parse(&[]).unwrap().0.jobs, None);
        assert_eq!(
            parse(&["--jobs", "3"]).unwrap().0.jobs,
            std::num::NonZeroUsize::new(3)
        );
        // `auto` is the host's available parallelism, resolved once.
        assert_eq!(
            parse(&["--jobs", "auto"]).unwrap().0.jobs,
            std::thread::available_parallelism().ok()
        );
        for (args, refusal) in [
            (
                &["--jobs", "0"][..],
                "--jobs \"0\": expected a positive integer or auto",
            ),
            (
                &["--jobs", "two"][..],
                "--jobs \"two\": expected a positive integer or auto",
            ),
            (
                &["--jobs", "1.5"][..],
                "--jobs \"1.5\": expected a positive integer or auto",
            ),
            (
                &["--jobs", "-2"][..],
                "--jobs \"-2\": expected a positive integer or auto",
            ),
            (
                &["--jobs", "Auto"][..],
                "--jobs \"Auto\": expected a positive integer or auto",
            ),
            (&["--jobs"][..], "--jobs needs a positive integer or auto"),
            (
                &["--jobs", "2", "--jobs", "3"][..],
                "--jobs specified more than once",
            ),
        ] {
            assert_eq!(parse(args).err().as_deref(), Some(refusal), "{args:?}");
        }
    }

    /// `compare --summary DOCUMENT` runs nothing, so it takes no option of a run but the `--lock`
    /// a front end names by default, and prints json or text; `parse` refuses a file that is not
    /// one.
    #[test]
    fn compare_summary_takes_no_option_of_a_run() {
        let parse = |args: &[&str]| {
            compare_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (options, output, progress) = parse(&[
            "--summary",
            "c.json",
            "--lock",
            "kink.lock",
            "--output",
            "text",
        ])
        .unwrap();
        assert_eq!(options.summary, Some(PathBuf::from("c.json")));
        assert_eq!(output, OutputFormat::Text);
        assert!(!progress);
        for run in [
            &["--only", "a"][..],
            &["--program", "p1"],
            &["--programs-from", "list.txt"],
            &["--progress"],
            &["--locked", "--lock", "kink.lock"],
            &["--jobs", "2"],
            &["--cache", "dir"],
            &["--explain"],
            &["--mutations", "m.toml"],
            &["--memory-reserve", "2"],
            &["--locked"],
        ] {
            let args = [&["--summary", "c.json"][..], run].concat();
            let error = parse(&args).unwrap_err();
            assert!(
                error.starts_with("--summary renders a saved compare document"),
                "{args:?}: {error}"
            );
        }
        assert!(
            parse(&["--summary", "c.json", "--output", "verdicts"])
                .unwrap_err()
                .starts_with("--summary prints the summary as json or text")
        );
        let missing = [
            "--summary".to_owned(),
            "/nonexistent/compare.json".to_owned(),
        ];
        assert_eq!(
            FlowCommand::parse("compare", CommandFiles::default(), &missing).unwrap_err(),
            "/nonexistent/compare.json is not a file"
        );
    }

    /// `compare --memory-reserve GIB` takes a positive decimal number of GiB, given once and
    /// with `--jobs`, read in KiB rounded up; without it the reserve is a tenth of the total.
    #[test]
    fn compare_memory_reserve_is_a_positive_number_of_gib_with_jobs() {
        let parse = |args: &[&str]| {
            compare_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let reserve = |value: &str| {
            parse(&["--jobs", "2", "--memory-reserve", value])
                .unwrap()
                .0
                .memory_reserve_kib
        };
        assert_eq!(parse(&["--jobs", "2"]).unwrap().0.memory_reserve_kib, None);
        assert_eq!(reserve("4"), Some(4 * 1024 * 1024));
        assert_eq!(reserve("0.5"), Some(512 * 1024));
        assert_eq!(reserve("1.25"), Some(1280 * 1024));
        assert_eq!(reserve("0.000000001"), Some(1));
        assert_eq!(
            parse(&["--jobs", "auto", "--memory-reserve", "8"])
                .unwrap()
                .0
                .memory_reserve_kib,
            Some(8 * 1024 * 1024)
        );
        for value in [
            "0",
            "0.0",
            "-1",
            "",
            ".5",
            "5.",
            "1e3",
            "inf",
            "NaN",
            "2G",
            "1.0000000001",
        ] {
            assert_eq!(
                parse(&["--jobs", "2", "--memory-reserve", value])
                    .err()
                    .as_deref(),
                Some(
                    format!("--memory-reserve {value:?}: expected a positive number of GiB")
                        .as_str()
                ),
                "{value:?}"
            );
        }
        for (args, refusal) in [
            (
                &["--jobs", "2", "--memory-reserve"][..],
                "--memory-reserve needs a positive number of GiB",
            ),
            (
                &["--memory-reserve", "4"][..],
                "--memory-reserve is the memory --jobs keeps free between runs: give --jobs",
            ),
            (
                &[
                    "--jobs",
                    "2",
                    "--memory-reserve",
                    "4",
                    "--memory-reserve",
                    "5",
                ][..],
                "--memory-reserve specified more than once",
            ),
        ] {
            assert_eq!(parse(args).err().as_deref(), Some(refusal), "{args:?}");
        }
    }

    /// A listed option given twice is refused as a repetition, never as an option the verb does
    /// not take; `--cases` and `--work` set one budget, so either after the other is refused for
    /// that.
    #[test]
    fn a_repeated_option_is_refused_as_given_more_than_once() {
        let twice = ["--cache", "a", "--cache", "b"].map(str::to_owned);
        for verb in Verb::ALL {
            let error = match verb {
                Verb::Check => check_options(&twice).err(),
                Verb::Coverage => coverage_options(&twice).err(),
                Verb::Run => run_options(&twice).err(),
                Verb::Report => report_options(&twice).err(),
                Verb::Query => query_options(&twice).err(),
                Verb::Fuzz => fuzz_options(&twice, &CommandFiles::default()).err(),
                Verb::Compare => compare_options(&twice).err(),
                Verb::Prune => prune_options(&twice).err(),
                Verb::Admit => admit_options(&twice).err(),
                Verb::Accept => accept_options(&twice).err(),
                Verb::Gc => gc_options(&twice).err(),
            };
            assert_eq!(
                error.as_deref(),
                Some("--cache specified more than once"),
                "{}",
                verb.as_str()
            );
        }
        let budgets = ["--cases", "5", "--work", "9"].map(str::to_owned);
        assert_eq!(
            fuzz_options(&budgets, &CommandFiles::default())
                .err()
                .as_deref(),
            Some("--cases and --work each set the campaign's one budget: give one of them, once")
        );
    }

    /// `coverage` accepts `--jobs`, `--memory-reserve`, `--compile-workers`, and `--progress`,
    /// mirroring `run`'s validation and `shows_progress`.
    #[test]
    fn coverage_parses_jobs_compile_workers_and_progress() {
        let parse = |args: &[&str]| {
            coverage_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (options, output, progress) = parse(&[
            "--jobs",
            "3",
            "--memory-reserve",
            "2",
            "--compile-workers",
            "2",
            "--progress",
            "--output",
            "text",
        ])
        .unwrap();
        assert_eq!(options.jobs, std::num::NonZeroUsize::new(3));
        assert_eq!(options.memory_reserve_kib, Some(2 * 1024 * 1024));
        assert_eq!(options.compile_workers, Some(2));
        assert_eq!(output, OutputFormat::Text);
        assert!(progress);

        let command = FlowCommand::parse(
            "coverage",
            CommandFiles::default(),
            &["--progress".to_owned()],
        )
        .unwrap();
        assert!(command.shows_progress());

        assert_eq!(
            parse(&["--memory-reserve", "2"]).err().as_deref(),
            Some("--memory-reserve is the memory --jobs keeps free between jobs: give --jobs")
        );
        assert_eq!(
            parse(&["--compile-workers", "0"]).err().as_deref(),
            Some("--compile-workers \"0\": expected a positive integer")
        );
    }

    /// `compare` accepts repeatable `--program ID`, `--programs-from FILE`, and `--progress`,
    /// refuses `--locked` with a selection, and reports `shows_progress()` (suppressed under
    /// `--summary`).
    #[test]
    fn compare_parses_program_selection_and_progress() {
        let dir = std::env::temp_dir().join(format!(
            "kink-flow-compare-cli-opts-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let list = dir.join("programs.txt");
        std::fs::write(&list, "# comment\n\np2\np1\np2\n").unwrap();
        let list_arg = list.display().to_string();

        let parse = |args: &[&str]| {
            compare_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (options, output, progress) = parse(&[
            "--program",
            "p1",
            "--program",
            "p2",
            "--program",
            "p1",
            "--programs-from",
            &list_arg,
            "--lock",
            "kink.lock",
            "--progress",
            "--output",
            "text",
        ])
        .unwrap();
        assert_eq!(options.programs, ["p1", "p2"]);
        assert_eq!(options.programs_from, Some(list.clone()));
        assert!(options.selects_programs());
        assert_eq!(output, OutputFormat::Text);
        assert!(progress);

        let command = FlowCommand::parse(
            "compare",
            CommandFiles::default(),
            &["--program".to_owned(), "p1".to_owned(), "--progress".to_owned()],
        )
        .unwrap();
        assert!(command.shows_progress());

        let summary_file = dir.join("compare.json");
        std::fs::write(&summary_file, "{}").unwrap();
        let summary_command = FlowCommand::parse(
            "compare",
            CommandFiles::default(),
            &["--summary".to_owned(), summary_file.display().to_string()],
        )
        .unwrap();
        assert!(!summary_command.shows_progress());

        let locked_err = parse(&["--program", "p1", "--lock", "kink.lock", "--locked"])
            .unwrap_err();
        assert!(
            locked_err.contains("--locked") && locked_err.contains("selection"),
            "{locked_err}"
        );
        let fill_ok = parse(&["--fill", "--program", "p1", "--progress"]).unwrap();
        assert!(fill_ok.0.fill);
        assert_eq!(fill_ok.0.programs, ["p1"]);
        assert!(fill_ok.2);

        let missing = [
            "--programs-from".to_owned(),
            "/nonexistent/programs.txt".to_owned(),
        ];
        assert!(
            FlowCommand::parse("compare", CommandFiles::default(), &missing)
                .unwrap_err()
                .contains("cannot read it")
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn gc_parses_options_and_multi_flow_operands() {
        let args = [
            "--cache",
            "shared",
            "--dry-run",
            "--older-than",
            "14",
            "--all",
            "--output",
            "text",
        ]
        .map(str::to_owned);
        let (options, output) = gc_options(&args).unwrap();
        assert_eq!(options.cache, Some(PathBuf::from("shared")));
        assert!(options.dry_run);
        assert_eq!(options.older_than_days, Some(14));
        assert!(options.all);
        assert_eq!(output, OutputFormat::Text);

        let zero = ["--older-than", "0"].map(str::to_owned);
        assert_eq!(
            gc_options(&zero).err().as_deref(),
            Some("--older-than \"0\": expected a positive integer")
        );

        let line = ["gc", "a/FLOW.toml", "b/FLOW.toml", "--cache", "shared"].map(str::to_owned);
        let (verb, manifest, _, flows, rest) = operands(&line).unwrap();
        assert_eq!(verb, Verb::Gc);
        assert_eq!(manifest, PathBuf::from("a/FLOW.toml"));
        assert_eq!(
            flows,
            vec![PathBuf::from("a/FLOW.toml"), PathBuf::from("b/FLOW.toml")]
        );
        assert_eq!(rest, ["--cache", "shared"]);
        assert!(USAGE.contains(&format!("kink-flow {}", Verb::Gc.synopsis())));
    }

    #[test]
    fn coverage_parses_deny_assumed_and_allows_locked() {
        let parse = |args: &[&str]| {
            coverage_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (options, _, _) = parse(&["--deny-assumed"]).unwrap();
        assert!(options.deny_assumed);
        let (locked_options, _, _) =
            parse(&["--deny-assumed", "--lock", "kink.lock", "--locked"]).unwrap();
        assert!(locked_options.deny_assumed);
        assert!(locked_options.locked);
        assert_eq!(
            parse(&["--deny-assumed", "--deny-assumed"])
                .err()
                .as_deref(),
            Some("--deny-assumed specified more than once")
        );
        assert!(Verb::Coverage.synopsis().contains("[--deny-assumed]"));
        assert!(USAGE.contains(&format!("kink-flow {}", Verb::Coverage.synopsis())));
    }

    /// `query` and `prune` accept `--jobs N|auto` and `--memory-reserve GIB`, and `query` accepts
    /// `--progress` (reporting `shows_progress()`).
    #[test]
    fn query_and_prune_parse_jobs_memory_reserve_and_progress() {
        let parse_query = |args: &[&str]| {
            query_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (qopts, qprogress) = parse_query(&[
            "--jobs",
            "3",
            "--memory-reserve",
            "2",
            "--progress",
            "--full",
        ])
        .unwrap();
        assert_eq!(qopts.jobs, std::num::NonZeroUsize::new(3));
        assert_eq!(qopts.memory_reserve_kib, Some(2 * 1024 * 1024));
        assert!(qopts.full);
        assert!(qprogress);
        assert_eq!(
            parse_query(&["--jobs", "auto"]).unwrap().0.jobs,
            std::thread::available_parallelism().ok()
        );
        assert_eq!(
            parse_query(&["--memory-reserve", "2"]).err().as_deref(),
            Some("--memory-reserve is the memory --jobs keeps free between runs: give --jobs")
        );
        assert_eq!(
            parse_query(&["--jobs", "2", "--jobs", "3"]).err().as_deref(),
            Some("--jobs specified more than once")
        );
        assert_eq!(
            parse_query(&["--progress", "--progress"]).err().as_deref(),
            Some("--progress specified more than once")
        );
        let qcmd = FlowCommand::parse(
            "query",
            CommandFiles::default(),
            &["--progress".to_owned()],
        )
        .unwrap();
        assert!(qcmd.shows_progress());

        let parse_prune = |args: &[&str]| {
            prune_options(&args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>())
        };
        let (popts, poutput, pprogress) = parse_prune(&[
            "--jobs",
            "2",
            "--memory-reserve",
            "1.5",
            "--progress",
            "--output",
            "text",
        ])
        .unwrap();
        assert_eq!(popts.jobs, std::num::NonZeroUsize::new(2));
        assert_eq!(popts.memory_reserve_kib, Some(1536 * 1024));
        assert_eq!(poutput, OutputFormat::Text);
        assert!(pprogress);
        assert_eq!(
            parse_prune(&["--jobs", "auto"]).unwrap().0.jobs,
            std::thread::available_parallelism().ok()
        );
        assert_eq!(
            parse_prune(&["--memory-reserve", "2"]).err().as_deref(),
            Some("--memory-reserve is the memory --jobs keeps free between runs: give --jobs")
        );
        assert_eq!(
            parse_prune(&["--jobs", "2", "--jobs", "3"]).err().as_deref(),
            Some("--jobs specified more than once")
        );
    }
}
