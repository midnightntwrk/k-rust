// reference-k-direct: the leg "reference K, run directly" (GOAL-DAG L2): a program's KORE text (a
// case's kompiled definition, or a native text) run by the reference Haskell backend
// (reference-k.pin) from the program's start, with no kore.k in between, and its answer written in
// kore.k's vocabulary so that kink compares it with every other leg.
//
//   bun adapters/reference-k-direct.mts      (kink runs it in native/, one request on stdin)
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF, PGM and MODULE, each
// `{"$text": ..}`:
//   DEF     the case's kompiled definition.kore, as text (the program document binds it with
//           `$file`, as every native implementation reads it). The adapter writes it to a file of
//           its temporary directory for the reference tools. Nothing here checks which text it is:
//           the program document's manifest does (L2-DESIGN, "Hold check"). Its sha256 is recorded
//           as the identity of the text that ran (evidence, below). A DEF the binding cannot read
//           as a KORE definition is could-not-apply.
//   PGM     the program's start, as its document binds it (the start.kore every implementation
//           reads: a kompiled case's ground start of t439, written by the start builder, never
//           the init application; a native text's start as written; README.md, "Readings").
//   MODULE  the module whose theory runs (CASE, or the native text's module).
//
// A text k-rust finds invalid. This leg reports what the reference backend observes, so k-rust's
// own judgement of a text (the binding's validity(), kore-syntax.md's conditions) decides no answer
// here, and the adapter never consults it: an answer read from it would be k-rust's verdict
// recorded as the reference's, so that this leg agreed with krust and kore.k, which read the same
// judgement, by construction, which is no evidence of either. A text the binding parses is given
// to the backend as any text is, and the backend's own load is its first verdict: a refusal is
// could-not-apply backend-refused with its words, an acceptance runs on. Where step 0's
// rewrites, which the backend needs to run the text as it is meant (below), stop on a text, the
// server is still given DEF after the rewrites made before the refused one (each keeps DEF's
// meaning, and 0c's hypothesis is never among them), only to load it: a refusal is
// backend-refused, its words first, then the text it was given and step 0's reason (n21, n22,
// n26 and n31, which k-rust finds invalid and step 0c stops on, ErrorVerify); a load is
// could-not-apply adapter-refused with the binding's reason, saying the server loads DEF, so that
// the rewrite of the adapter's own, not the backend, stops the run. The adapter answers by itself
// only where it can form no request at all, and then says so, adapter-refused, never as a verdict
// of the backend: a DEF the binding does not parse (no MODULE, PGM or rewrite can be read on it);
// a MODULE DEF does not declare exactly once (its moduleNames(): c82-mainmod-t462-module-absent
// declares none, n23-dup-module twice), before any tool runs, since the server loads the theory
// MODULE names; and, once the server has loaded DEF, a PGM that does not read against MODULE
// (patternViolation: t463-start-not-valid-pattern), which is no state to give its simplify.
//
// The run (L2-DESIGN, "Rulings (a8, 2026-11-26)" and "Hold check"):
//   0. DEF's form (a8, 2026-11-29, "Haskell answers on hand-written cases"). The server and
//      kore-exec are given DEF after two rewrites of its form, each made by the binding
//      (addHasDomainValuesNative, then wrapRewriteSidesNative) and each keeping its meaning:
//      `hasDomainValues{}()` on each sort declaration that carries `hook{}(..)` (by
//      kk:t405-hook-attribute D a hooked sort's domain values are keyed on its hook, and
//      kk:t440-hookless-token-dv reaches no hooked sort, so the attribute states nothing new there;
//      a hookless sort is never touched, since there t440 leaves open what it would state), and
//      each side φ of each rewrite axiom written `\and{S}(\top{S}(), φ)`, which denotes what φ
//      denotes in every model; except a left side `\and{S}(L, Q)` holding a requires clause Q
//      (`\equals{T,S}(c, \dv{T}("true"))`), written `\and{S}(Q, L)` (reported
//      requires-moved-first; one already so, requires-first), the same set since `\and` denotes
//      intersection, which is commutative. Neither is a hypothesis about a backend: the text run
//      means what DEF means. A rewrite the binding refuses (a `\rewrites` off an axiom's spine) or a text it
//      cannot rewrite stops step 0: the server is given DEF after the rewrites before it, only to
//      load it, and the answer is its refusal or, where it loads, could-not-apply adapter-refused
//      with the binding's reason (A text k-rust finds invalid, above), resting on no start. The
//      reading of PGM, of the start and of each final against MODULE stays on DEF as given (both
//      rewrites keep its symbols, sorts and meaning, so a pattern reads against one as against the
//      other), and the request's DEF is what the evidence's `definition_sha256` names.
//      Then a third rewrite, which takes a named hypothesis (owner, 2026-11-29, "Hand-written
//      controls become K-shaped; Haskell takes the named hypothesis meanwhile"): constructor{}()
//      on each symbol declared neither function nor constructor whose own marks show no
//      evaluation (markFreeConstructorsNative), so that the backend, which runs only K-shaped
//      KORE, reads the text. That reads every such symbol as a free constructor, which the text
//      may leave unstated: where the binding marked a symbol (`hypothesis` not null), every answer
//      given on the text lists `assumes: ["free-constructors"]` (FREE_CONSTRUCTORS, the name
//      agreed with kink; never the binding's string, which only the evidence line holds). Every
//      symbol it would mark whose result sort's declaration carries `hook{}(..)` is left
//      unmarked instead, whatever attributes it carries (mark result-sort-hook, FORMRW-3): the
//      sort hook fixes the sort's elements (kk:t405-hook-attribute D, (6), (12)), constructor{}()
//      would make the symbol one of the sort's generators (kk:t396-ctor-attribute-alone, the
//      statement and (13)), and none of the attributes a free constructor is consistent with
//      (functional, total, injective, ..) states that it generates one; such a symbol takes no
//      hypothesis. The symbols it leaves unmarked, each with the mark that kept it
//      (sortInjection, unit, anywhere, idem, result-sort-hook), are the evidence line's `left`
//      and the metric form-free-constructors-left; those kept by any mark but result-sort-hook
//      are KK-KSHAPE's controls (TICKETS.toml). A text it refuses (an unmarked symbol
//      with an attribute it does not know, or a symbol to be marked that an axiom's \equals
//      equates: c113-t407-not-meet-closed) stops step 0 as above: the server is given DEF after
//      0a and 0b, and where it loads, the answer is adapter-refused with the binding's reason,
//      which names the sentence.
//      The answer records the rewrites: a final's `metrics` counts them (formMetrics, reported by
//      kink and compared by no view here), the reason of every other answer given after them ends
//      with the same counts, and the evidence line (below) holds the lists in full.
//   1. PGM is read by the binding (parseKoreNative) and against DEF's MODULE (patternViolation),
//      once the server has loaded DEF; one that does not read is could-not-apply adapter-refused
//      (A text k-rust finds invalid, above).
//   2. The start: the reference RPC server, the plain Haskell backend's kore-rpc over DEF (as
//      step 0 rewrote it) and MODULE, `simplify` on PGM; its result is the start. The server is kore-rpc and not
//      kore-rpc-booster because the booster's loader takes only definitions whose every symbol is
//      declared a constructor or a function, which a KORE text need not state (a symbol declared
//      with no attribute is neither); the leg runs a text as written, so it may not load it
//      through a loader that adds or requires a hypothesis. A simplify the backend refuses (an RPC
//      error, e.g. a pattern its verifier rejects) is could-not-apply with the backend's message.
//      PGM is the start already (no init application is asked to be evaluated), so simplify only
//      takes it to the reference's own normal form under the theory's functions; no rewrite runs.
//      The start must read against MODULE (condition 1 of a8's Q2 ruling), or the case is
//      could-not-apply. Both terms are recorded (evidence, below).
//   3. A FINAL search from the start by kore-exec over DEF and MODULE, at DEPTH steps, for
//      `\and{S}(X:S, \top{S}())`, S the start's sort (kore-exec reads a search pattern only as a
//      conjunction, GlobalMain.hs mainParseSearchPattern). Its result is read by the binding
//      (searchSolutionsNative), each solution a configuration C, bare or under a predicate P.
//      A bare one is the state C, as kore-exec gave it. One under P is the state \and{S}(C, P):
//      a predicate denotes every element of its sort or none, so the conjunction denotes C's
//      elements where P holds and nothing elsewhere, which is what the solution states. It is a
//      conditioned final, one term under conditions, which finals-answer.mts's doneAnswer takes
//      and brings to the end's normal form (../../SCHEMA.md 2.3, CONDNF), as kore.k writes its
//      conditioned ends (kk:t423). The conjunction is built as KORE JSON from the binding's two
//      documents, as the search pattern is, and read against MODULE at S before any backend is
//      given it (one that does not read fails the run, exit 1). P stands at the sort of the
//      solution's own conjunction, which kore-exec writes at the search pattern's sort S; a P at
//      another sort would denote the same, but writing it at S would rewrite the sort of every
//      connective in it, for which the binding has no means, so that is could-not-apply
//      `adapter-cannot-hold-constrained-final:`, the adapter's limit (no case is known). c182
//      (\ceil(f(c)), which CONDNF absorbs into e(f(c))) and predicate-alone (a fixture: b where
//      p(c) is true, a where it is not) are such finals (ticket
//      REFERENCE-K-DIRECT-CONSTRAINED-FINAL, closed).
//      kore-exec's own report of an internal error (exit 1, its `Error (ErrorException)` entry and
//      its bug-report archive; internalError, below) is could-not-apply,
//      `backend-internal-error: kore-exec: <its stderr, scrubbed>`: e.g. `Expected function-like
//      term` (Step.hs:241) on texts whose symbols are declared with no attribute (c1-t409-alone).
//   4. No-successor check. A FINAL search's depth bound is silent: kore-exec's pickFinal takes every
//      node of out-degree 0, and a node cut at the bound is one, so a cut leaf comes back as a
//      solution with no warning. So each solution is given to the server's `execute` at
//      max-depth 1, and it is a final only where the answer is `stuck` at depth 0: no rewrite
//      applies to it. A solution under a predicate is given as its conjunction (step 3), never as
//      its bare configuration, since the predicate may rule out a step the configuration alone
//      takes (predicate-alone: the bare a steps by r, \and(a, \not(p(c) = true)) is stuck). The server is the kore backend, the engine that ran the search, so the two
//      judge the solution by one implementation. Any other answer (`depth-bound`,
//      `branching`, ...) means the search was cut there, and the case is `exhausted`. A solution
//      the server refuses as input (execute answers JSON-RPC Invalid params, code -32602) is
//      could-not-apply, `backend-internal-error:`: the backend refuses a state of its own making.
//      The solution is kore-exec's, the same backend's, passed on as it gave it (or, under a
//      predicate, its two parts conjoined at S and read against MODULE there), so the refusal is
//      no fault of the adapter's reading or writing: the backend's search produces a configuration
//      its own server rejects. c820, run twice: kore-exec's solution holds a String \dv of U+FFFD
//      (its value of chr(55296); a surrogate is no Unicode scalar value, and the backend's text
//      holds the replacement character in its place), which the server refuses as input, and it
//      refuses the same state in its own execute reply when that is fed back unchanged, so the
//      server rejects its own execute state too. (The server's KORE JSON reader takes \dv strings
//      of Latin-1 characters only, haskell-backend kore-rpc-types Kore/Syntax/Json/Types.hs
//      checkLatin1Range; the measurement above is what this rests on.)
//      A solution the server fails on (execute answers kore-rpc's Runtime error, code -32002) is
//      could-not-apply `backend-internal-error:` too, its code and message kept: the backend fails
//      on a state of its own making. Established by measurement: c115, c134, c1511 and c1512, each
//      a constrained solution whose predicate is a \not(\equals ..), sent three times each, each on
//      a fresh server (2026-11-30), gave that error at that execute every time, its data byte-equal
//      but for the work directory's name. Any other error of the execute is no answer (exit 1),
//      since nothing establishes that it is the backend's and not the host's.
//      A FINAL search that answers \bottom (no solution) states no final, which this leg cannot
//      claim of a ground start; kore-exec answers so on a theory with no rewrite axiom
//      (c111-guard-hookless-items). So the start itself is then given to the server's `execute` at
//      max-depth 1: `stuck` at depth 0 says no rewrite applies to it, so it is a node of out-degree
//      0, the one final of the run; `vacuous` at depth 0 says its one step leads to no
//      configuration, so the run reaches no final and the end is done(.Set) (VACUOUS: c08, c10).
//      A solution that answers `vacuous` at depth 0 likewise adds no final. One further shape is
//      answered (UNDECIDED, c403, c511, c832, c833, each run twice): the start answers
//      `depth-bound` at depth 1 with one state, and that state, given to execute at max-depth 1,
//      answers `stuck` at depth 0. Then the start is no final (a rewrite applies to it) and its set
//      is not shown empty (the server holds the state its step reaches; it is not `vacuous`), and
//      the server finds no rewrite from that state, so by execute it is the run's one final; yet
//      the FINAL search, which kore-exec defines as every node of out-degree 0 matched by
//      X:S /\ \top, reports none. (kore-exec run without a search ends at that state too; a STAR
//      search from the start reports the start alone.) The backend's two replies disagree on
//      whether that state is a final configuration: done(.Set) would take the search's side,
//      done(SetItem(state)) execute's, and choosing either would be a reading of this adapter's
//      own. The adapter read and wrote each step as for any case; it is the backend that
//      contradicts itself on the run's end. So the answer is could-not-apply,
//      `backend-internal-error:` naming the three replies, never an end. Any other answer leaves
//      the empty result unexplained, and the run fails (exit 1).
//      A one-step search (kore-exec --searchType ONE) cannot make this check: kore-exec gives a
//      state no rule rewrites a child, its Remaining node, which is the state itself, so a
//      one-step search from a final returns the final, never \bottom (fixture
//      one-step-search-from-final, c100's ok(1)), and a rule `P => P` would give the same.
//   5. The finals, each read and printed through the binding, become the answer cell
//      `done(SetItem(p1) ..)` (finals-answer.mts, the vocabulary every finals leg shares): each is
//      first read against MODULE at the start's sort (patternViolation), and only then is the end
//      taken to its normal form of PGM, the start, whose free variables it keeps
//      (normalizeEndKoreSpelling: each Float in kore.k's spelling, then normalizeEnd, ../../SCHEMA.md
//      2.3 CONDNF; the plain normalizeEnd, with a note, where the binding refuses to respell:
//      koreSpelled) and its shape checked. The evidence line holds the
//      raw finals, `floats` and `float_spelling_refused`.
//      A final that fails either is a defect of the run, no final of the text (exit 1).
//
// The answer:
//   finals F1..Fn        {"end": "final", "cells": {"answer": done(..)}, "readings": [..],
//                        "metrics": {formMetrics.., "finals-under-predicate": k}, "assumes":
//                        ["free-constructors"] where step 0 marked a symbol}; n = 0 (done(.Set))
//                        where every node is vacuous (step 4); k the finals that came from a
//                        solution under a predicate (FINALS_UNDER_PREDICATE), a mark for a reader
//                        that the end's conditions are the backend's, compared by no view;
//   could-not-apply      {"end": "could-not-apply", "reason": ..}, the reason starting with exactly
//                        one prefix of REASON_PREFIXES, chosen by the phase that stopped the run,
//                        never by reading a message: `backend-refused:` the server refused to load
//                        DEF (it exited before it listened, with no memory bound reached; DEF as
//                        step 0 rewrote it, or after the rewrites before one step 0 refused) or an
//                        RPC error on PGM's simplify; `backend-internal-error:` kore-exec's report
//                        of an internal error, the server's refusal of a solution of its own
//                        backend's search as input or its Runtime error on one (step 4), or the
//                        backend's two replies
//                        disagreeing on the end (UNDECIDED, step 4);
//                        `adapter-cannot-hold-constrained-final:` a
//                        solution whose predicate is at another sort than the end's, which the
//                        adapter has no means to write at it (step 3), described without KORE text;
//                        `adapter-refused:` where the adapter forms no request or its own rewrite
//                        stops the run: a DEF the binding does not parse, a MODULE DEF does not
//                        declare exactly once, a form rewrite the binding refuses (step 0) on a
//                        DEF the server loads, a PGM or a start that does not read against MODULE.
//                        After the prefix the backend's own message is kept raw: never read for
//                        meaning, because only reading it could tell a refusal of an invalid text
//                        from one of a form the backend does not take, and that would be a reading
//                        of this adapter's own. The prefix's word, without its colon, is also the
//                        answer's `class` member. could-not-apply splits nothing (landing 7);
//   exhausted            {"end": "exhausted", "reason": ..}: a solution with a successor (the
//                        search's DEPTH cut it), or the GHC heap bound (below): only bounds the
//                        definition and the adapter's fixed limits decide, so the answer is a
//                        function of the request and the build and may be cached.
// `readings`: every answer that rests on the start lists START_READING,
// `kk:t439-kompiled-start#initializer-value`: on a kompiled case the start is the value of the
// top cell's initializer with the counter at 0, which is that reading of t439 (an input-level
// hypothesis, kink-flow README "readings"). That is each answer given once the start is built:
// final, exhausted, and could-not-apply of a start that does not read. An answer given before
// there is a start (a DEF that does not parse, a MODULE that names no one theory, a load refusal,
// a step 0 refusal, a PGM that does not read, the server's heap bound while loading, a simplify
// of PGM the backend refuses) rests on no start and lists `[]`.
// The backend is given no reading of an open parameter.
//
// A run that gives no answer exits 1 with its reason on stderr, which kink reports as a failed run:
// kore-exec exiting nonzero without its report of an internal error (any other exit status or
// exception, e.g. an I/O error of the host) or outliving LIFETIME_S, an empty search result step 4
// does not explain, a kill at the scope's MemoryMax, an RPC error on a solution other than Invalid
// params, the server ending during a request,
// a final that does not read against MODULE at the start's sort or whose
// end's normal form has no end's shape, a final kore.k's grammar does not read. A malformed request, or a request
// of another protocol, exits 2; so does a K that is not the pin's.
//
// Memory, as scripts/reference-memory-guard.sh bounds a reference job: each reference process (the
// server, each kore-exec) in its own `systemd-run --user --scope` with MemoryMax 16G and no swap,
// judged by the scope's own memory.events (an oom_kill count above 0, read inside the scope before
// it ends: OOMPolicy=continue), or, with no user manager, under an RLIMIT_AS of 24 GiB; under nice
// 19; GHCRTS `-N1 -M8G`, the GHC heap reporting `heap overflow` or `Heap exhausted` past it. The
// heap bound is `exhausted`. A kill at the scope's MemoryMax is a failed run (exit 1): what reaches
// it depends on the host's accounting, so it is no answer to cache. An exit status alone is never
// read as a bound.
//
// The adapter has no clock that answers: a stop by the clock is kink's `time_ms`, which gives no
// answer. So that no reference process outlives a kill of the adapter (each runs in a scope of its
// own), each runs under `timeout` at LIFETIME_S; a process ended there gives no answer either.
//
// The reference tools resolve as the RPC gate's do (scripts/reference-rpc-differential.sh): from
// `dirname "$K_KOMPILE"`, else `command -v kompile`, with K_KORE_RPC and K_KORE_EXEC overriding
// kore-rpc and kore-exec. Each must be the pin's own executable of that name (reference-k.pin
// `store`): the file it resolves to (realpath) must be the one the pinned store's bin/kore-rpc,
// resp. bin/kore-exec, resolves to, whatever path names it; so a K_KORE_RPC naming
// kore-rpc-booster, another build, or another oracle exits 2, so the leg runs one server only. Its
// identity names one environment variable, KORE_K_BINDING, whose file kink digests: the binding
// makes step 0's rewrites, so a rebuilt binding is another build of the leg. None found, the pin's K
// absent, DEF absent, or KORE_K_BINDING / KORE_K_KRUST_DEFINITION unset: {"end": "unavailable"}.
//
// Evidence: with REFERENCE_K_DIRECT_EVIDENCE=FILE, one JSON line per run is appended to FILE: the
// premise (`definition_sha256`, of DEF's bytes; `init` and `start`, each `{text, sha256}`, the text
// the binding's canonical KORE print of the term and the sha256 of that text's UTF-8 bytes;
// `start_by`, "simplify"), the text run (`run_definition_sha256`, of the rewritten DEF's bytes, and
// `form`, step 0's two `applied` lists as the binding reports them), the guard, and the end. It is
// never part of the answer.
// With REFERENCE_K_DIRECT_RECORD=FILE the run's backend transcript (every request's reply, as the
// backend gave it) is written to FILE: the fixtures of reference-k-direct.test.mts are such files.
//
// No KORE or K is read, composed or compared here as text: the binding reads and prints every
// term. The two terms built here are each built as KORE JSON (the binding has no pattern
// constructor) from documents the binding gave: the search pattern, which the binding prints, and
// a constrained solution's conjunction (step 3), which the binding reads against MODULE.

import { createRequire } from "node:module";
import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as net from "node:net";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, FinalUnread, type FinalsBinding, type KoreKDefinition } from "./finals-answer.mts";

const PROTOCOL = "kink-implementation/6";
const VARIABLES = ["DEF", "PGM", "MODULE"] as const;
export const DEPTH = 100000; // FLOW.toml's [budget] max_depth: the search's step bound
const LIFETIME_S = 300; // each reference process's lifetime, the proposed row's time_ms; never an answer
const SEARCH_VARIABLE = "X";
const GHCRTS = "-N1 -M8G";
const SCOPE_MEMORY_MAX = "16G";
const FALLBACK_VIRTUAL_KIB = 25165824;
const PORT_WAIT_MS = 120000;

const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const repository = path.resolve(native, "../../../..");

// ---------------------------------------------------------------------------------------------
// The binding's surface this adapter uses.

export interface ObjectDefinition {
  patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  moduleNames(): string[];
  normalizeEnd(sortJson: string, finalsJson: string[], startJson: string): string[];
  normalizeEndKoreSpelling(sortJson: string, finalsJson: string[], startJson: string): string;
}

export interface Binding extends FinalsBinding {
  parseKoreNative(source: string): { text: string; json: string };
  parseKoreDefinitionNative(source: string): ObjectDefinition;
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  searchSolutionsNative(resultJson: string, variable: string): string;
  // Step 0's rewrites of a definition's text (kore::form_rewrites), each `{text, applied}` as JSON;
  // markFreeConstructorsNative's adds `hypothesis` and `left`.
  addHasDomainValuesNative(text: string): string;
  wrapRewriteSidesNative(text: string): string;
  markFreeConstructorsNative(text: string): string;
}

// ---------------------------------------------------------------------------------------------
// Step 0: DEF's form.

// One side's report: a rewrite reached, at `rewrite` among its axiom's rewrites.
export type SideWrap = { module: string; sentence: number; rewrite: number; sort: string; left: "wrapped" | "already-wrapped" | "requires-moved-first" | "requires-first"; right: "wrapped" | "already-wrapped" };
export type DomainValuesAdded = { module: string; sentence: number; sort: string };
// markFreeConstructors' reports: a symbol given constructor{}(), and one left unmarked with the mark
// that keeps it from the hypothesis (sortInjection, unit, anywhere, idem, ..), as the binding names it.
export type ConstructorMarked = { module: string; sentence: number; symbol: string; hypothesis: string };
export type ConstructorLeft = { module: string; sentence: number; symbol: string; mark: string };
export interface Marks {
  hypothesis: string | null; // the binding's name of the hypothesis, non-null exactly when a symbol was marked
  applied: ConstructorMarked[];
  left: ConstructorLeft[];
}
export interface Form {
  text: string; // DEF as the server and kore-exec read it
  domainValues: DomainValuesAdded[];
  sides: SideWrap[];
  marks: Marks;
}

// The name an answer gives the hypothesis step 0c takes, in its `assumes` (agreed with kink): every
// symbol declared neither function nor constructor is a free constructor. The binding's own name
// for it goes to the evidence line only.
export const FREE_CONSTRUCTORS = "free-constructors";

// The counts an answer records of step 0 (a final's `metrics`; the end of any other reason).
export function formMetrics(form: Form): Record<string, number> {
  const sides = form.sides.flatMap((s) => [s.left, s.right]);
  return {
    "form-has-domain-values-added": form.domainValues.length,
    "form-rewrite-sides-wrapped": sides.filter((s) => s === "wrapped").length,
    "form-rewrite-sides-already-wrapped": sides.filter((s) => s === "already-wrapped").length,
    "form-rewrite-requires-moved-first": sides.filter((s) => s === "requires-moved-first").length,
    "form-rewrite-requires-first": sides.filter((s) => s === "requires-first").length,
    "form-free-constructors-marked": form.marks.applied.length,
    "form-free-constructors-left": form.marks.left.length,
  };
}

// Step 0 stopped where the binding refused a rewrite: `reason` is the adapter's own could-not-apply
// reason, adapter-refused with the binding's words (no start is built: readings []), given
// only once the backend has loaded `text` (header, "A text k-rust finds invalid"); `text` is DEF
// after the rewrites made before the refused one, each keeping DEF's meaning (0c, the hypothesis,
// is never in it, since it is the last), and `after` names them.
export type FormRefusal = { reason: string; text: string; after: string };

// DEF after addHasDomainValues, then wrapRewriteSides, then markFreeConstructors, or the
// FormRefusal where the binding refuses one.
export function formRewrites(binding: Binding, defText: string): Form | FormRefusal {
  const refused = (what: string, e: unknown, text: string, after: string): FormRefusal => ({
    reason: `${ADAPTER_REFUSED} DEF's form: ${what}: ${e instanceof Error ? e.message : e}`, text, after,
  });
  let added: { text: string; applied: DomainValuesAdded[] };
  try {
    added = JSON.parse(binding.addHasDomainValuesNative(defText));
  } catch (e) {
    return refused("hasDomainValues at its hooked sorts could not be added", e, defText, "as given");
  }
  let wrapped: { text: string; applied: SideWrap[] };
  try {
    wrapped = JSON.parse(binding.wrapRewriteSidesNative(added.text));
  } catch (e) {
    return refused("its rewrite sides could not be written \\and{S}(\\top{S}(), _)", e, added.text, "after step 0a (hasDomainValues)");
  }
  let marked: { text: string } & Marks;
  try {
    marked = JSON.parse(binding.markFreeConstructorsNative(wrapped.text));
  } catch (e) {
    // The binding's reason names the sentence (an unknown attribute on an unmarked symbol, or a
    // to-be-marked symbol an axiom's \equals equates: c113-t407-not-meet-closed).
    return refused("its unmarked symbols could not be marked free constructors", e, wrapped.text, "after steps 0a and 0b (hasDomainValues, the side wraps)");
  }
  return {
    text: marked.text, domainValues: added.applied, sides: wrapped.applied,
    marks: { hypothesis: marked.hypothesis, applied: marked.applied, left: marked.left },
  };
}

// An answer given on DEF as step 0 rewrote it, recording the rewrites: a final's `metrics`, the
// end of another answer's reason, and `assumes` where step 0c marked a symbol. `unavailable` is a
// fact of the host, given on no text.
function recordForm(a: Answer, form: Form | undefined): Answer {
  if (!form || a.end === "unavailable") return a;
  const counts = formMetrics(form);
  const assumes = form.marks.hypothesis !== null ? { assumes: [FREE_CONSTRUCTORS] } : {};
  if (a.end === "final") return { ...a, ...assumes, metrics: { ...a.metrics, ...counts } };
  const said = Object.entries(counts).map(([k, v]) => `${k} ${v}`).join(", ");
  return { ...a, ...assumes, reason: `${a.reason} (on DEF after its form rewrites: ${said})` };
}

// ---------------------------------------------------------------------------------------------
// The backend: what the reference was asked and what it gave. The live backend is the server and
// kore-exec; a recorded one replays a transcript.

// The GHC heap bound, reached by a reference process.
export type Halt = { halt: "heap"; detail: string };
// A JSON-RPC reply, `result` or `error`, as the server sent it.
export type RpcReply = { result?: any; error?: any };
// `stderr` scrubbed (scrubLog); `bugReport`: kore-exec wrote its bug-report archive.
export type SearchReply = { exit: number; output: string | null; stderr: string; bugReport?: boolean };
export type Opened = { listening: true } | { refused: string } | Halt;

export interface Backend {
  open(): Promise<Opened>;
  simplify(stateJson: string): Promise<RpcReply | Halt>;
  execute(stateJson: string, maxDepth: number): Promise<RpcReply | Halt>;
  search(startKore: string, patternKore: string): Promise<SearchReply | Halt>;
  close(): Promise<void>;
}

// A reference process's log, made the same at every run and free of a host path: it names this
// run's scratch directory and prefixes each line of its own log with its pid, and both differ
// between runs, so they are replaced. Only that log prefix and the directory's literal text are
// touched; the rest is kept as the process wrote it.
export function scrubLog(log: string, dir: string, executable: "kore-rpc" | "kore-exec"): string {
  return log.split(dir).join("<workdir>").replace(new RegExp(`^${executable}: \\[\\d+\\] `, "gm"), `${executable}: `);
}

// kore-exec's own report of an internal error (haskell-backend kore/src/Kore/BugReport.hs,
// withBugReport): an exception other than an exit, an interrupt or a missing file is printed on
// stderr, the bug-report archive `kore-exec.tar.gz` is written to the working directory (the
// default --bug-report option writes it only then, and says `Created bug report:`), and the exit
// status is 1. Of those exceptions only the backend's own internal-error entries in INTERNAL_ERRORS
// are read as its limit: each is raised by the backend's own code on what it was given, so the same
// text gives the same report at every run (c1-t409-alone and c33-list-middle-frame, each run twice:
// the same report but for the pid). Any other exception (an I/O error of the host, ...) is no such
// fact and fails the run.
//   ErrorException               an `error` call (e.g. Step.hs:241 `Expected function-like term`,
//                                Axiom.hs:304 on an owise equation with a priority);
//   ErrorRewritesInstantiation   a rule's unification left its variables uncovered
//                                (RewriteStep.hs:268 checkSubstitutionCoverage, `Error! Please
//                                report this.`).
const INTERNAL_ERRORS = ["ErrorException", "ErrorRewritesInstantiation"];
export function internalError(r: SearchReply): boolean {
  return r.exit === 1 && r.output === null && r.bugReport === true && r.stderr.includes("Created bug report:")
    && INTERNAL_ERRORS.some((entry) => r.stderr.startsWith(`kore-exec: Error (${entry}):`));
}

// Only the heap bound is a halt; any other reply is read as the backend's own.
const isHalt = (x: unknown): x is Halt => typeof x === "object" && x !== null && (x as { halt?: unknown }).halt === "heap";

export class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}
export function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

export type Answer =
  | { end: "final"; cells: { answer: string }; readings: string[]; metrics?: Record<string, number>; assumes?: string[] }
  | { end: "could-not-apply" | "exhausted" | "unavailable"; reason: string; readings: string[]; assumes?: string[]; class?: string };

// The prefix of every could-not-apply reason, one per answer, saying whose limit it is; the rest of
// the reason is kept raw and is never read for meaning (header, "The answer"). The same word, without
// its colon, is the answer's `class` member (kink's could-not-apply class), so a reader of the lock
// needs no reason text to group the answers; the prefix stays for people reading the reason.
//   backend-refused:        the backend refuses the text: the server does not load DEF, or it
//                           refuses PGM's simplify;
//   backend-internal-error: the backend's own report of an internal error on the text, or the
//                           backend contradicting itself: its server refuses a solution its own
//                           search gave or fails on one (Runtime error), or its two replies
//                           disagree on the end (UNDECIDED);
//   adapter-cannot-hold-constrained-final: a solution's predicate at another sort than the end's,
//                           which this adapter cannot write at the end's sort (step 3);
//   adapter-refused:        the adapter's own reading or rewriting of the request stops it where
//                           the backend has given no verdict against it: a DEF the binding does
//                           not parse, a MODULE DEF does not declare exactly once, a PGM that does
//                           not read against MODULE (the server having loaded DEF), a form rewrite
//                           the binding refuses (the server having loaded DEF without it), a start
//                           that does not read against MODULE.
export const BACKEND_REFUSED = "backend-refused:";
export const BACKEND_INTERNAL_ERROR = "backend-internal-error:";
export const ADAPTER_CONSTRAINED_FINAL = "adapter-cannot-hold-constrained-final:";
export const ADAPTER_REFUSED = "adapter-refused:";
export const REASON_PREFIXES = [BACKEND_REFUSED, BACKEND_INTERNAL_ERROR, ADAPTER_CONSTRAINED_FINAL, ADAPTER_REFUSED] as const;

export interface Premise {
  init: { text: string; sha256: string };
  start: { text: string; sha256: string };
  start_by: "simplify";
}

const sha256 = (bytes: string | Buffer) => createHash("sha256").update(bytes).digest("hex");
const term = (text: string) => ({ text, sha256: sha256(Buffer.from(text, "utf8")) });
// The class is the prefix this adapter itself wrote (never a backend's words), so a reason with
// none is a defect of the adapter (exit 1), not an answer.
export function reasonClass(reason: string, prefixes: readonly string[] = REASON_PREFIXES): string {
  const prefix = prefixes.find((p) => reason.startsWith(p));
  if (prefix === undefined) fail(1, `a could-not-apply reason without one of ${prefixes.join(" ")}: ${reason.slice(0, 80)}`);
  return prefix.slice(0, -1);
}
const couldNotApply = (reason: string): Answer => ({ end: "could-not-apply", reason, readings: [], class: reasonClass(reason) });
const exhausted = (reason: string): Answer => ({ end: "exhausted", reason, readings: [] });
const haltAnswer = (h: Halt, during: string): Answer => exhausted(`${during}: ${h.detail}`);
// A KORE JSON v1 document of a term the server holds as `{format, version, term}`.
const documentOf = (doc: unknown) => JSON.stringify(doc);

// ---------------------------------------------------------------------------------------------
// The leg's logic, over any backend.

export interface Run {
  binding: Binding;
  object: ObjectDefinition; // DEF read by the binding
  module: string;
  pgm: string;
  koreK: () => KoreKDefinition;
  backend: Backend;
  premise?: (p: Premise) => void;
  form?: Form; // step 0's rewrites of DEF, which the backend was given; recorded on the answer
  // Step 0 refused instead: the backend was given the refusal's `text`, only to see whether it loads
  // it (header, "A text k-rust finds invalid").
  formRefused?: FormRefusal;
  spelling?: (s: Spelling) => void; // step 5's Float respelling, for the evidence line
}

// Step 5's normal form, each Float \dv at a FLOAT.Float-hooked sort written in kore.k's spelling of
// its value (a8's ruling (d); normalizeEndKoreSpelling, a NaN or an infinity kept as written), so
// that this leg's Floats and kore.k's are one spelling of one value. Where the binding refuses to
// respell (a Float above range or unreadable), the end takes the plain normal form, that Float kept
// as the backend wrote it, and the refusal is recorded (`refused`). The fallback holds for every
// refusal of the respelling, the binding's other two included (a \dv at an undeclared sort or at
// a sort variable): doneAnswer reads each final against MODULE at the end's sort before it takes
// the normal form, and a final that reads there has no \dv at a sort MODULE does not declare and
// no sort variable, so those two cannot come from a final that passed; where one did, the plain
// normal form keeps the final as the backend wrote it, which is what the leg claims of it.
export type Spelling = { raw: string[]; floats: unknown[]; refused: string | null };
function koreSpelled(r: Run, finals: { json: string }[]): ObjectDefinition {
  const raw = finals.map((f) => r.binding.printKoreNative(f.json));
  return {
    patternViolation: (module, json, sort) => r.object.patternViolation(module, json, sort),
    moduleNames: () => r.object.moduleNames(),
    normalizeEnd: (sortJson, finalsJson, startJson) => {
      try {
        const out = JSON.parse(r.object.normalizeEndKoreSpelling(sortJson, finalsJson, startJson)) as { finals: string[]; floats: unknown[] };
        r.spelling?.({ raw, floats: out.floats, refused: null });
        return out.finals;
      } catch (e) {
        // The plain normal form first: a refusal it shares (a final with a free variable the start
        // lacks, an unbound name) is no refusal to respell, and is not recorded as one.
        const plain = r.object.normalizeEnd(sortJson, finalsJson, startJson);
        r.spelling?.({ raw, floats: [], refused: e instanceof Error ? e.message : String(e) });
        return plain;
      }
    },
    normalizeEndKoreSpelling: (s, f, start) => r.object.normalizeEndKoreSpelling(s, f, start),
  };
}

// MODULE names the theory the server loads and against which every pattern is read; a MODULE DEF
// does not declare exactly once names no one theory, so the adapter can form no request of the
// backend (header, "A text k-rust finds invalid"): could-not-apply adapter-refused, the adapter's
// reason, never a verdict of the backend. The count is taken from the binding's module names,
// never from a message (c82-mainmod-t462-module-absent declares none, n23-dup-module twice).
export function moduleRefusal(object: ObjectDefinition, module: string): Answer | null {
  const declared = object.moduleNames().filter((name) => name === module).length;
  if (declared === 1) return null;
  return couldNotApply(
    declared === 0
      ? `${ADAPTER_REFUSED} DEF declares no module ${module}, so the adapter forms no request of the backend`
      : `${ADAPTER_REFUSED} DEF declares the module ${module} ${declared} times, so MODULE names no one theory and the adapter forms no request of the backend`,
  );
}

// PGM, read by the binding; a text that is no KORE pattern is no request of this protocol (exit 2).
export function readPgm(binding: Binding, pgm: string): { text: string; json: string } {
  try {
    return binding.parseKoreNative(pgm);
  } catch (e) {
    fail(2, `the request's PGM is no KORE pattern: ${e instanceof Error ? e.message : e}`);
  }
}

// PGM, read by the binding and against MODULE: one that does not read is no state the adapter can
// give the server's simplify (t463-start-not-valid-pattern), could-not-apply adapter-refused.
type Init = { json: string; text: string };

function readInit(r: Run): Init | Answer {
  const init = readPgm(r.binding, r.pgm);
  const reading = readAgainst(r, init.json, "PGM");
  if (reading.answer) return reading.answer;
  return { json: init.json, text: init.text };
}

// A pattern read against MODULE: its sort, or the could-not-apply answer where it does not read.
function readAgainst(r: Run, json: string, what: string): { sort?: unknown; answer?: Answer } {
  let reading: { sort: unknown; violation: unknown };
  try {
    reading = JSON.parse(r.object.patternViolation(r.module, json));
  } catch (e) {
    return { answer: couldNotApply(`${ADAPTER_REFUSED} ${what} cannot be read against module ${r.module} of DEF: ${e instanceof Error ? e.message : e}`) };
  }
  if (reading.violation !== null) {
    return { answer: couldNotApply(`${ADAPTER_REFUSED} ${what} does not read against module ${r.module} of DEF: ${JSON.stringify(reading.violation)}`) };
  }
  return { sort: reading.sort };
}

// The start (step 2): the reference's simplify of PGM.
async function start(r: Run, init: Init): Promise<{ json: string; by: "simplify" } | Answer> {
  const simplified = await r.backend.simplify(init.json);
  if (isHalt(simplified)) return haltAnswer(simplified, "the reference's simplify of PGM");
  if (simplified.error !== undefined) return couldNotApply(`${BACKEND_REFUSED} the reference's simplify of PGM: ${JSON.stringify(simplified.error)}`);
  return { json: documentOf(simplified.result?.state), by: "simplify" };
}

export const START_READING = "kk:t439-kompiled-start#initializer-value";

// A final's metric (header, "The answer"): how many of its finals came from a solution kore-exec
// gave under a predicate (step 3), counted before the normal form. Evidence for a reader, compared
// by no view: a row that differs from kore.k's and counts some may differ only in how a condition
// is spelled past CONDNF's laws, which this adapter cannot tell (if it could, the normal form
// would hold it). It says nothing of the finals the normal form leaves conditioned: CONDNF may
// absorb a predicate (c182's \ceil(f(c))).
export const FINALS_UNDER_PREDICATE = "finals-under-predicate";

// The server's answer `vacuous` at depth 0 to execute at max-depth 1: the state's one step was
// taken and leads to no configuration (a rule applies to it and its result denotes nothing, as in
// c08 and c10, whose applied rule's right side divides by zero), or the state itself denotes
// nothing. Either way the state is no final configuration (a rule applies to it, or there is no
// configuration: kk:t06-final-configuration) and no configuration is reached from it, so it adds
// no final to the end; the end of a run whose every node is such is the end with no final,
// done(.Set). That is the end the controls argue for this shape: c703-rhs-bottom-blocks and
// c12-t03-false-ensures, a rule that applies with a result that has no value, end at {} under
// rule-blocks-with-undefined-result's decided default applied-blocks (kk:t03-applied-rule-blocks),
// the strict run's reading, which c08's and c10's documents state as well (RETIRE-CASES.toml). A
// backend that took the other reading would have stepped by the next rule, not ended vacuous.
export const VACUOUS = "vacuous";
// JSON-RPC's code for params the server could not take (header, step 4).
export const INVALID_PARAMS = -32602;
// kore-rpc's code for a failure of its own while it answers a request, "Runtime error" (header,
// step 4).
export const KORE_RPC_RUNTIME_ERROR = -32002;

const onStart = (a: Answer): Answer => (a.end === "unavailable" ? a : { ...a, readings: [START_READING] });

export async function runLeg(r: Run): Promise<Answer> {
  // A MODULE that names no one theory of DEF: no request is formed, so no text was given to the
  // backend, and the answer records no rewrite and takes no hypothesis (respond() answers it so too,
  // before step 0).
  const noModule = moduleRefusal(r.object, r.module);
  if (noModule) return noModule;
  return recordForm(await runLegOnForm(r), r.form);
}

// The order is the header's ("A text k-rust finds invalid"): what the adapter needs to form any
// request (MODULE, runLeg), then the backend's load of DEF, its first verdict on the text, and only then
// what blocks the adapter's own run (step 0's refusal, a PGM that does not read), so that wherever
// the backend can be asked, its verdict is the answer.
async function runLegOnForm(r: Run): Promise<Answer> {
  const given = r.formRefused ? ` (the server was given DEF ${r.formRefused.after}, step 0 having stopped at the adapter's own rewrite, ${r.formRefused.reason.slice(ADAPTER_REFUSED.length + 1)})` : "";
  const opened = await r.backend.open();
  if (isHalt(opened)) return haltAnswer(opened, `the reference server, loading DEF${given}`);
  if ("refused" in opened) return couldNotApply(`${BACKEND_REFUSED} ${opened.refused}${given}`);
  if (r.formRefused) {
    return couldNotApply(`${r.formRefused.reason} (the server loads DEF ${r.formRefused.after}: it is the adapter's rewrite that stops the run, not the backend)`);
  }
  const init = readInit(r);
  if ("end" in init) return init;
  const begun = await start(r, init);
  if ("end" in begun) return begun;
  return onStart(await fromStart(r, init, begun));
}

// Steps 3 to 5, from a built start: every answer here rests on it (START_READING).
async function fromStart(r: Run, init: Init, begun: { json: string; by: "simplify" }): Promise<Answer> {
  const startReading = readAgainst(r, begun.json, "the reference's start");
  if (startReading.answer) return startReading.answer;
  if (startReading.sort === null || startReading.sort === undefined) fail(1, "the reference's start has no sort the binding can know");
  const startText = r.binding.printKoreNative(begun.json);
  r.premise?.({ init: term(init.text), start: term(startText), start_by: begun.by });

  // Step 3: \and{S}(X:S, \top{S}()), built as KORE JSON and printed by the binding.
  const sort = startReading.sort;
  const pattern = r.binding.printKoreNative(JSON.stringify({
    format: "KORE", version: 1,
    term: { tag: "And", sort, patterns: [{ tag: "EVar", name: SEARCH_VARIABLE, sort }, { tag: "Top", sort }] },
  }));
  const searched = await r.backend.search(startText, pattern);
  if (isHalt(searched)) return haltAnswer(searched, `kore-exec's FINAL search at depth ${DEPTH}`);
  // kore-exec's report of an internal error is the backend's limit on this text, kept raw.
  if (internalError(searched)) return couldNotApply(`${BACKEND_INTERNAL_ERROR} kore-exec: ${searched.stderr}`);
  if (searched.exit !== 0 || searched.output === null) fail(1, `kore-exec's search exited ${searched.exit}:\n${String(searched.stderr ?? "").slice(-4000)}`);
  let solutions: { configuration: unknown; predicate: unknown }[];
  try {
    solutions = JSON.parse(r.binding.searchSolutionsNative(r.binding.parseKoreNative(searched.output).json, SEARCH_VARIABLE));
  } catch (e) {
    fail(1, `kore-exec's search result does not read as solutions for ${SEARCH_VARIABLE}: ${e instanceof Error ? e.message : e}`);
  }
  // Step 3b: each solution as the state it states. A bare binding is its configuration, as
  // kore-exec gave it. A solution under a predicate P is the configuration C where P holds, which
  // is the pattern \and{S}(C, P) (a predicate denotes every element of its sort or none, so the
  // conjunction denotes C's elements where P holds and nothing elsewhere): a conditioned final,
  // which doneAnswer takes as a term under conditions and brings to CONDNF (../../SCHEMA.md 2.3).
  // It is built as KORE JSON, as step 3's pattern is, from the two documents the binding gave, and
  // read against MODULE at S before the server is given it, so that any refusal of it there is the
  // backend's (step 4). The predicate stands at the sort of the solution's own conjunction
  // (searchSolutionsNative); one at another sort than S denotes the same, but writing it at S would
  // rewrite every connective's sort in it, which the binding offers no means for: that is this
  // adapter's limit, could-not-apply `adapter-cannot-hold-constrained-final:` (no such case is
  // known: kore-exec writes its result at the search pattern's sort).
  const states: { json: string; constrained: boolean }[] = [];
  for (const [i, s] of solutions.entries()) {
    if (s.predicate === null) {
      states.push({ json: JSON.stringify(s.configuration), constrained: false });
      continue;
    }
    const sortJson = JSON.stringify(sort);
    const atSort = JSON.parse(r.object.patternViolation(r.module, JSON.stringify(s.predicate), sortJson)) as { violation: unknown; sortMatches: boolean | null };
    if (atSort.violation !== null) fail(1, `solution ${i}'s predicate does not read against module ${r.module}: ${JSON.stringify(atSort.violation)}`);
    if (atSort.sortMatches !== true) {
      return couldNotApply(
        `${ADAPTER_CONSTRAINED_FINAL} solution ${i} of kore-exec's FINAL search carries a predicate at another sort than the end's, ` +
          `and the adapter has no means to write a predicate at another sort`,
      );
    }
    const json = documentOf({
      format: "KORE", version: 1,
      term: { tag: "And", sort, patterns: [(s.configuration as { term: unknown }).term, (s.predicate as { term: unknown }).term] },
    });
    const reading = JSON.parse(r.object.patternViolation(r.module, json, sortJson)) as { violation: unknown; sortMatches: boolean | null };
    if (reading.violation !== null || reading.sortMatches !== true) {
      fail(1, `solution ${i}, its configuration under its predicate, does not read against module ${r.module} at the end's sort: ${JSON.stringify(reading.violation)}`);
    }
    states.push({ json, constrained: true });
  }

  // An empty search result is explained only by the start itself: kore-exec answers \bottom where
  // the theory has no rewrite axiom (c111), and where the start's one step leads to nothing (c08,
  // c10). So the server is asked what the start's step gives: `stuck` at depth 0 makes it the
  // run's one final; `vacuous` at depth 0 (VACUOUS, below) makes the end one with no final;
  // anything else leaves the empty result unexplained, and it is no answer.
  const finals: { json: string; constrained?: boolean }[] = [];
  if (solutions.length === 0) {
    const next = await r.backend.execute(begun.json, 1);
    if (isHalt(next)) return haltAnswer(next, "the reference's execute of the start at max-depth 1");
    if (next.error !== undefined) fail(1, `the reference's execute of the start at max-depth 1: ${JSON.stringify(next.error)}`);
    const { reason, depth } = next.result ?? {};
    if (reason === "stuck" && depth === 0) finals.push({ json: begun.json });
    else if (reason === "depth-bound" && depth === 1 && next.result?.state?.term && !(next.result["next-states"]?.length > 0)) {
      // UNDECIDED (header, step 4): the start's one successor, if the server finds it stuck.
      const after = await r.backend.execute(JSON.stringify(next.result.state.term), 1);
      if (isHalt(after)) return haltAnswer(after, "the reference's execute of the start's successor at max-depth 1");
      if (after.error === undefined && after.result?.reason === "stuck" && after.result?.depth === 0) {
        return couldNotApply(
          `${BACKEND_INTERNAL_ERROR} the backend's replies disagree on the end: kore-exec's FINAL search at depth ${DEPTH} found no final (\\bottom), ` +
            `yet execute at max-depth 1 steps the start to one state at depth 1 ("depth-bound") and answers "stuck" at depth 0 from that state`,
        );
      }
      fail(1, `kore-exec's FINAL search result is empty (\\bottom), yet execute at max-depth 1 from the start answers "depth-bound" at depth 1, and from that state ${JSON.stringify(after.error ?? { reason: after.result?.reason, depth: after.result?.depth })}: no final state is no claim this leg can state`);
    } else if (!(reason === VACUOUS && depth === 0)) {
      fail(1, `kore-exec's FINAL search result is empty (\\bottom), yet execute at max-depth 1 from the start answers ${JSON.stringify(reason)} at depth ${JSON.stringify(depth)}: no final state is no claim this leg can state`);
    }
  }

  // Step 4: each solution has no successor. One whose step leads to nothing (VACUOUS) is no final
  // either and reaches none, so it adds nothing to the end.
  // A constrained solution is executed as its conjunction, never as its bare configuration: the
  // predicate may rule out a step the configuration alone would take.
  for (const [i, { json, constrained }] of states.entries()) {
    const next = await r.backend.execute(json, 1);
    if (isHalt(next)) return haltAnswer(next, `the reference's execute of solution ${i} at max-depth 1`);
    const given = constrained
      ? "its configuration under its predicate, as kore-exec gave both, conjoined at the end's sort and read against MODULE there"
      : "passed on as kore-exec gave it";
    // The server refuses, as input, a solution its own backend's search gave (header, step 4: c820).
    if (next.error?.code === INVALID_PARAMS) {
      return couldNotApply(
        `${BACKEND_INTERNAL_ERROR} the server refuses solution ${i} of kore-exec's own search, ${given}: its execute at max-depth 1 answers Invalid params ` +
          `(${JSON.stringify({ code: next.error.code, message: next.error.message })})`,
      );
    }
    // The server fails on a solution its own backend's search gave: kore-rpc's RuntimeError (header,
    // step 4: c1511). Established, not assumed: c115, c134, c1511 and c1512 each sent three times,
    // each on a fresh server (2026-11-30), gave this error at this execute every time, its data
    // byte-equal but for the work directory's name. So it is the backend's observation of its own
    // failure, not a host's, and its code and message are kept. Any other error here stays no
    // answer: nothing establishes it.
    if (next.error?.code === KORE_RPC_RUNTIME_ERROR) {
      return couldNotApply(
        `${BACKEND_INTERNAL_ERROR} the server fails on solution ${i} of kore-exec's own search, ${given}: its execute at max-depth 1 answers Runtime error ` +
          `(${JSON.stringify({ code: next.error.code, message: next.error.message })})`,
      );
    }
    if (next.error !== undefined) fail(1, `the reference's execute of solution ${i} at max-depth 1: ${JSON.stringify(next.error)}`);
    const { reason, depth } = next.result ?? {};
    if (reason === VACUOUS && depth === 0) continue;
    if (reason !== "stuck" || depth !== 0) {
      return exhausted(
        `solution ${i} of the FINAL search at depth ${DEPTH} is no final: execute at max-depth 1 from it answers ${JSON.stringify(reason)} at depth ${JSON.stringify(depth)}, so the search's depth bound cut it`,
      );
    }
    finals.push({ json, constrained });
  }

  // Step 5: the finals read against MODULE at the start's sort, then the end's normal form, each
  // Float in kore.k's spelling (koreSpelled). The end is PGM's (init), the start kore.k and every
  // other leg run and the written end is stated of, so its free variables are the ones the normal
  // form keeps; the reference's simplify of it (begun) is only how this leg reaches the search.
  try {
    const spelled = koreSpelled(r, finals);
    const done = doneAnswer(r.binding, r.koreK(), spelled, { module: r.module, sort: JSON.stringify(sort), start: init.json }, finals);
    return { end: "final", cells: { answer: done.text }, readings: [], metrics: { [FINALS_UNDER_PREDICATE]: finals.filter((f) => f.constrained).length } };
  } catch (e) {
    if (e instanceof FinalUnread) fail(1, e.message);
    throw e;
  }
}

// ---------------------------------------------------------------------------------------------
// The live backend: kore-rpc and kore-exec under the memory guard's limits.

interface Tools {
  rpc: string;
  exec: string;
}

export class Unavailable extends Error {}

export function tools(): Tools {
  const pin = Bun.TOML.parse(fs.readFileSync(path.join(native, "reference-k.pin"), "utf8")) as Record<string, string>;
  const kompile = process.env.K_KOMPILE || Bun.which("kompile");
  if (!kompile || !fs.existsSync(kompile)) throw new Unavailable("no reference kompile: K_KOMPILE is unset and kompile is not on PATH");
  const bin = path.dirname(kompile);
  const pinned = path.join(pin.store, "bin");
  if (!fs.existsSync(pinned)) throw new Unavailable(`the pinned K ${pin.store} is not on this host`);
  const versionFile = path.join(pin.store, "lib", "kframework", "version");
  if (fs.readFileSync(versionFile, "utf8").trim() !== pin.version) fail(2, `${versionFile} is not version ${pin.version}`);
  const rpc = process.env.K_KORE_RPC || path.join(bin, "kore-rpc");
  const exec = process.env.K_KORE_EXEC || path.join(bin, "kore-exec");
  // Each tool is the pinned store's executable of its name: the same file, by realpath.
  for (const [tool, name, variable] of [[rpc, "kore-rpc", "K_KORE_RPC"], [exec, "kore-exec", "K_KORE_EXEC"]] as const) {
    if (!fs.existsSync(tool)) throw new Unavailable(`missing reference executable ${tool}`);
    const own = path.join(pinned, name);
    if (!fs.existsSync(own)) throw new Unavailable(`the pinned K ${pin.store} has no ${name}`);
    if (fs.realpathSync(tool) !== fs.realpathSync(own)) fail(2, `${variable} ${tool} is not the pinned K's ${name} (${own})`);
  }
  return { rpc, exec };
}

// The shell body that runs "$@" inside the guard and records, under NAME, its pid, exit, wall time
// and the scope's memory.events (read inside the scope before it ends).
const body = (name: string) =>
  'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); start=$(date +%s%N); ' +
  `nice -n 19 "$@" > ${name}.stdout 2> ${name}.stderr & child=$!; echo $child > ${name}.pid; wait $child; echo $? > ${name}.exit; ` +
  `echo $(( ($(date +%s%N) - start) / 1000000 )) > ${name}.wall; ` +
  `if [ -r "/sys/fs/cgroup$cg/memory.events" ]; then cat "/sys/fs/cgroup$cg/memory.events" > ${name}.events; fi`;

const SCOPE = ["--user", "--scope", "--quiet", "--collect", "-p", `MemoryMax=${SCOPE_MEMORY_MAX}`, "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue"];

let guardKind: "systemd-scope" | "rlimit-as" | undefined;
function guard(): "systemd-scope" | "rlimit-as" {
  guardKind ??= spawnSync("systemd-run", [...SCOPE, "--", "true"], { stdio: "ignore" }).status === 0 ? "systemd-scope" : "rlimit-as";
  return guardKind;
}

// Starts argv under the guard in dir, recording under name; the wrapper's process.
function startGuarded(dir: string, name: string, argv: string[]) {
  const env = { ...process.env, GHCRTS };
  if (guard() === "systemd-scope") {
    return spawn("systemd-run", [...SCOPE, `--unit=reference-k-direct-${name}-${process.pid}-${Date.now()}`, "--", "bash", "-c", body(name), "_", ...argv], { cwd: dir, env, stdio: "ignore" });
  }
  return spawn("bash", ["-c", `ulimit -v ${FALLBACK_VIRTUAL_KIB} || exit 2; ${body(name)}`, "_", ...argv], { cwd: dir, env, stdio: "ignore" });
}

const readIn = (dir: string, f: string) => (fs.existsSync(path.join(dir, f)) ? fs.readFileSync(path.join(dir, f), "utf8") : null);

// The heap bound a recorded process reached, if any; a kill at the scope's MemoryMax fails the run.
export function memoryHalt(dir: string, name: string): Halt | null {
  const events = readIn(dir, `${name}.events`);
  if (events !== null) {
    for (const line of events.split("\n")) {
      const [key, value] = line.trim().split(/\s+/);
      if (key === "oom_kill" && Number(value) > 0) fail(1, `${name}: the scope's MemoryMax ${SCOPE_MEMORY_MAX} was reached (memory.events oom_kill ${value})`);
    }
  }
  const log = `${readIn(dir, `${name}.stdout`) ?? ""}${readIn(dir, `${name}.stderr`) ?? ""}`;
  if (log.includes("heap overflow") || log.includes("Heap exhausted")) return { halt: "heap", detail: `the GHC heap bound was reached (GHCRTS=${GHCRTS})` };
  return null;
}

const exited = (p: ReturnType<typeof spawn>) =>
  new Promise<void>((resolve) => (p.exitCode !== null || p.signalCode !== null ? resolve() : p.once("exit", () => resolve())));

export class LiveBackend implements Backend {
  private server?: ReturnType<typeof spawn>;
  private port?: number;
  private nextId = 1;
  constructor(
    private tools: Tools, private dir: string, private definition: string, private module: string,
    private depth = DEPTH, // the search's bound; another only to record a cut search for the fixtures
  ) {}


  async open(): Promise<Opened> {
    // Under `timeout` at LIFETIME_S, as kore-exec is: the server's scope is not the adapter's, so a
    // stop of the adapter by kink's time_ms would otherwise leave it running.
    this.server = startGuarded(this.dir, "server", [
      "timeout", "-k", "5", `${LIFETIME_S}s`, this.tools.rpc, this.definition, "--module", this.module, "--server-port", "0",
    ]);
    const started = Date.now();
    for (;;) {
      if (readIn(this.dir, "server.exit") !== null || this.server.exitCode !== null) {
        await exited(this.server);
        const halt = memoryHalt(this.dir, "server");
        if (halt) return halt;
        // Scrubbed (scrubLog), so the recorded reason is the same at every run.
        const log = scrubLog(`${readIn(this.dir, "server.stdout") ?? ""}${readIn(this.dir, "server.stderr") ?? ""}`, this.dir, "kore-rpc");
        return { refused: log || `the server exited ${readIn(this.dir, "server.exit")?.trim()} before it listened` };
      }
      if (Date.now() - started > PORT_WAIT_MS) fail(1, `the reference server did not listen within ${PORT_WAIT_MS} ms`);
      const probe = spawnSync("bash", ["-c", `source "${repository}/scripts/reference-server-port.sh"; reference_server_port ${this.server.pid}`], { encoding: "utf8" });
      if (probe.status === 0) {
        this.port = Number(probe.stdout.trim());
        return { listening: true };
      }
      if (probe.status === 2) fail(1, `the reference server listens on several ports: ${probe.stderr}`);
      await Bun.sleep(100);
    }
  }

  private async call(method: string, params: unknown): Promise<RpcReply | Halt> {
    const id = this.nextId++;
    const reply = await new Promise<string | "closed">((resolve) => {
      const socket = net.connect(this.port!, "127.0.0.1");
      const chunks: Buffer[] = [];
      socket.on("data", (d: Buffer) => {
        chunks.push(d);
        if (d.includes(10)) {
          socket.end();
          const all = Buffer.concat(chunks);
          resolve(all.subarray(0, all.indexOf(10)).toString("utf8"));
        }
      });
      socket.on("error", () => resolve("closed"));
      socket.on("close", () => resolve("closed"));
      socket.write(JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n");
    });
    if (reply === "closed") {
      await Promise.race([exited(this.server!), Bun.sleep(2000)]);
      const halt = memoryHalt(this.dir, "server");
      if (halt) return halt;
      fail(1, `the reference server ended during ${method}:\n${(readIn(this.dir, "server.stderr") ?? "").slice(-4000)}`);
    }
    const parsed = JSON.parse(reply) as { id?: unknown; result?: unknown; error?: unknown };
    if (parsed.id !== id) fail(1, `the server answered request ${JSON.stringify(parsed.id)} to request ${id}`);
    return parsed.error !== undefined ? { error: parsed.error } : { result: parsed.result };
  }

  simplify(stateJson: string) {
    return this.call("simplify", { state: JSON.parse(stateJson) });
  }
  execute(stateJson: string, maxDepth: number) {
    return this.call("execute", { state: JSON.parse(stateJson), "max-depth": maxDepth });
  }

  async search(startKore: string, patternKore: string): Promise<SearchReply | Halt> {
    fs.writeFileSync(path.join(this.dir, "start.kore"), startKore);
    fs.writeFileSync(path.join(this.dir, "search.kore"), patternKore);
    const run = startGuarded(this.dir, "exec", [
      "timeout", "-k", "5", `${LIFETIME_S}s`, this.tools.exec, this.definition, "--module", this.module,
      "--pattern", "start.kore", "--search", "search.kore", "--searchType", "FINAL", "--depth", String(this.depth), "--output", "final.kore",
    ]);
    await exited(run);
    const exit = readIn(this.dir, "exec.exit");
    if (exit === null) fail(1, `kore-exec's guard ended before its exit was recorded (${guard()})`);
    const halt = memoryHalt(this.dir, "exec");
    if (halt) return halt;
    if (Number(exit.trim()) === 124) fail(1, `kore-exec's search outlived its lifetime of ${LIFETIME_S} s`);
    return {
      exit: Number(exit.trim()), output: readIn(this.dir, "final.kore"),
      stderr: scrubLog(readIn(this.dir, "exec.stderr") ?? "", this.dir, "kore-exec"),
      bugReport: fs.existsSync(path.join(this.dir, "kore-exec.tar.gz")),
    };
  }

  async close(): Promise<void> {
    const pid = readIn(this.dir, "server.pid");
    if (pid !== null) {
      try {
        process.kill(Number(pid.trim()), "SIGTERM");
      } catch {}
    }
    if (this.server) await Promise.race([exited(this.server), Bun.sleep(5000)]);
  }
}

// Records every reply of a backend, in order, for the fixtures.
export type Transcript = { call: string; args?: unknown; reply: unknown }[];
export class RecordingBackend implements Backend {
  readonly transcript: Transcript = [];
  constructor(private inner: Backend) {}
  private async note<T>(call: string, args: unknown, reply: Promise<T>): Promise<T> {
    const value = await reply;
    this.transcript.push({ call, args, reply: value });
    return value;
  }
  open() {
    return this.note("open", undefined, this.inner.open());
  }
  simplify(stateJson: string) {
    return this.note("simplify", undefined, this.inner.simplify(stateJson));
  }
  execute(stateJson: string, maxDepth: number) {
    return this.note("execute", { maxDepth }, this.inner.execute(stateJson, maxDepth));
  }
  search(startKore: string, patternKore: string) {
    return this.note("search", undefined, this.inner.search(startKore, patternKore));
  }
  close() {
    return this.inner.close();
  }
}

// ---------------------------------------------------------------------------------------------
// The request.

function readRequest(stdin: string): Map<string, string> {
  let request: { protocol?: unknown; inputs?: Record<string, { $text?: unknown }> };
  try {
    request = JSON.parse(stdin);
  } catch (e) {
    fail(2, `the request is no JSON: ${e}`);
  }
  if (request.protocol !== PROTOCOL) fail(2, `the request's protocol is ${JSON.stringify(request.protocol)}`);
  const inputs = new Map<string, string>();
  for (const name of VARIABLES) {
    const text = request.inputs?.[name]?.$text;
    if (typeof text !== "string") fail(2, `the request has no text input ${name}`);
    inputs.set(name, text);
  }
  return inputs;
}

async function respond(stdin: string): Promise<Answer> {
  const inputs = readRequest(stdin);
  const defText = inputs.get("DEF")!;
  const defBytes = Buffer.from(defText, "utf8");
  let object: ObjectDefinition;
  let binding: Binding;
  let found: Tools;
  let form: Form | undefined;
  let formRefused: FormRefusal | undefined;
  try {
    const bindingPath = process.env.KORE_K_BINDING;
    const krust = process.env.KORE_K_KRUST_DEFINITION;
    if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("KORE_K_BINDING does not name the binding's .node file");
    if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
    binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
    for (const f of ["searchSolutionsNative", "parseKoreDefinitionNative", "addHasDomainValuesNative", "wrapRewriteSidesNative", "markFreeConstructorsNative"] as const) {
      if (typeof binding[f] !== "function") throw new Unavailable(`the binding ${bindingPath} has no ${f}`);
    }
    try {
      object = binding.parseKoreDefinitionNative(defText);
    } catch (e) {
      return couldNotApply(`${ADAPTER_REFUSED} DEF does not read as a KORE definition: ${e instanceof Error ? e.message : e}`);
    }
    if (typeof object.moduleNames !== "function") throw new Unavailable(`the binding ${bindingPath}'s definitions have no moduleNames`);
    // A MODULE that names no one theory of DEF: no request of the backend can be formed, so the
    // answer needs no reference tool (runLeg makes the same check first).
    const noModule = moduleRefusal(object, inputs.get("MODULE")!);
    if (noModule) return noModule;
    const rewritten = formRewrites(binding, defText);
    if ("reason" in rewritten) formRefused = rewritten;
    else form = rewritten;
    found = tools();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-direct-"));
  const definition = path.join(dir, "definition.kore");
  // The server and kore-exec read DEF as step 0 rewrote it; where step 0 stopped, the server is
  // given DEF after the rewrites before the refused one, only to load it (runLeg).
  const runText = form?.text ?? formRefused!.text;
  fs.writeFileSync(definition, runText);
  const live = new LiveBackend(found, dir, definition, inputs.get("MODULE")!);
  const backend = process.env.REFERENCE_K_DIRECT_RECORD ? new RecordingBackend(live) : live;
  let premise: Premise | undefined;
  let spelling: Spelling | undefined;
  let answer: Answer | undefined;
  try {
    answer = await runLeg({
      binding, object, module: inputs.get("MODULE")!, pgm: inputs.get("PGM")!, backend,
      koreK: () => binding.openRunnableDefinitionNative(process.env.KORE_K_KRUST_DEFINITION!),
      premise: (p) => (premise = p), form, formRefused, spelling: (s) => (spelling = s),
    });
    return answer;
  } finally {
    await backend.close();
    if (backend instanceof RecordingBackend) fs.writeFileSync(process.env.REFERENCE_K_DIRECT_RECORD!, JSON.stringify(backend.transcript, null, 1) + "\n");
    const evidence = process.env.REFERENCE_K_DIRECT_EVIDENCE;
    if (evidence) {
      const line = {
        definition_sha256: sha256(defBytes), module: inputs.get("MODULE"), ...premise,
        run_definition_sha256: sha256(Buffer.from(runText, "utf8")),
        form: form ? { domain_values: form.domainValues, sides: form.sides, free_constructors: form.marks } : null,
        form_refused: formRefused ? { after: formRefused.after, reason: formRefused.reason } : null,
        raw_finals: spelling?.raw ?? null, floats: spelling?.floats ?? null, float_spelling_refused: spelling?.refused ?? null,
        guard: guardKind, end: answer?.end ?? "failed",
      };
      fs.appendFileSync(evidence, JSON.stringify(line) + "\n");
    }
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  try {
    process.stdout.write(JSON.stringify(await respond(fs.readFileSync(0, "utf8"))) + "\n");
  } catch (e) {
    if (!(e instanceof Failure)) throw e;
    process.stderr.write(`reference-k-direct: ${e.message}\n`);
    process.exitCode = e.code;
  }
}
