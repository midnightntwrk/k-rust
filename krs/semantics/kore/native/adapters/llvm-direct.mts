// llvm-direct: the leg "LLVM backend, run directly": a program's KORE text (a native control's text,
// or a case's kompiled definition) compiled by the pinned K's LLVM backend (llvm-direct.pin) and run
// from the program's start by its search interpreter, with no kore.k in between, its finals written
// in kore.k's vocabulary (finals-answer.mts) so that kink compares it with every other leg.
//
//   bun adapters/llvm-direct.mts      (kink runs it in native/, one request on stdin)
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF, PGM and MODULE, each
// `{"$text": ..}`, as reference-k-direct.mts reads them (DEF the program document's `$file`, PGM its
// start as written, MODULE the module whose theory runs).
//
// The owner's decision (a8, 2026-11-29, relayed to the lane LLVMLEG; kink's bisection on c320):
// the LLVM backend's code generator takes a hand-written text only after four changes of its form,
// each needed (the bisection removed each in turn and codegen then failed). The first three keep
// what the text means; the fourth makes the leg's answers hold under a named hypothesis.
//   0i. Before them, the named identities (a8, 2026-11-29, "LLVM wrap: named identities only"):
//       the binding rewrites a text into a shape the backend takes only by a named matching-logic
//       identity, each argued in k-rust-kore's form_rewrites::Identity, in this order:
//       nameLeftSideTopsNative (`c(\top{S}())` on a rule's left side ≡ `c(V:S)`, V fresh,
//       top-argument-fresh-variable, kk:t124; `\and(\top, a)` ≡ `a` at an argument,
//       and-top-left-unit / and-top-right-unit; c705, c706), terminateEquationArgumentsNative
//       (`φ` ≡ `\and(φ, \top)` at the bare \in ending an equation's argument conjunction; c10),
//       bindMembershipVariablesNative (`\in(X, P)` ≡ `\in(X, \and(P, X))`, X an element variable
//       named on the equation's right or in its requires; c24, c840) and
//       dropUnappliedAliasesNative (an alias holding \mu, \nu or \next that no pattern of DEF or
//       of PGM applies is dropped; c95). None changes a model, so 0i keeps what DEF means; each
//       place one applied is listed in `identities` (by the identity's name, the sentence's
//       position in DEF) and counted in the metric form-identities-applied. The first three add
//       and remove no sentence, and the alias step runs last, so every position named is DEF's.
//       Each later step's positions are read from the text it was given. A rewrite the binding
//       refuses is could-not-apply, adapter-refused, with its reason.
//   0a. hasDomainValues{}() on each sort declaration that carries hook{}(..), and each side φ of
//       each rewrite axiom written \and{S}(\top{S}(), φ), but a left side \and{S}(L, Q) holding a
//       requires clause Q written \and{S}(Q, L) (the binding's addHasDomainValuesNative and
//       wrapRewriteSidesNative, as reference-k-direct.mts step 0 argues: neither changes a model).
//   0b. The prelude's SortK, SortKItem, inj (sortInjection{}()) and inj's simplification axiom
//       written before the module's first sentence (addKPreludeNative): new names, and the axiom is
//       a claim (kk:t217-simp-ens), so every model of the text extends to one of the result. A
//       case's own declaration of SortK, SortKItem, inj, kseq or dotk, or its own inj axiom, that is
//       identical to the prelude's single one is reused, not written again (`applied` lists it as
//       `kind: "reused"` after the written ones; nothing left to write, the text is unchanged). The
//       binding refuses a text that is not one module or declares one of those names otherwise
//       than the prelude does; that is could-not-apply, adapter-refused, with the binding's reason.
//       Before the binding is asked, a case's declaration of kseq or dotk whose attributes are
//       only keys the backend does not read on a constructor (constructor, functional, injective:
//       K_SEQUENCE_UNREAD_KEYS argues it from the backend's source) gets the prelude's attribute
//       list (replaceKoreAttributesNative), so the binding's equality check, which compares the
//       signature too, reuses it; the backend compiles the same constructor either way, so the
//       text run is DEF's own to it. Each such declaration is listed in `aligned` (its keys as
//       written) and counted in the metric llvm-prelude-attributes-aligned. A declaration of
//       SortK or SortKItem with a key the backend reads as the sort's category (a hook, or
//       hasDomainValues or token without one: K_SORT_READ_KEYS) is another sort to the backend
//       than the prelude's, so it stays refused, and the reason names the key.
//       Every sentence moves as many places later as the prelude wrote sentences, so the
//       stated-fact positions of 0c are read from the text after this step.
//   0c. The skip attribute. Each axiom of the text that holds no \rewrites and that the binding's
//       stated-fact reader recognises as a stated fact (statedFactAxiomsNative: `fact` not null,
//       its form one-value, one-value-at, apart or one-way) gets non-executable{}() appended to its
//       attribute list (replaceKoreAttributesNative over the list toJson gives; one fixed attribute,
//       whatever the fact's form). one-value-at is the one-value sentence written at some instances
//       of a sort-parametric symbol only (k-rust-kore's StatedFact::OneValueAt: an axiom is stated
//       of every instance of the sort variables it binds, kk:t454-sort-parametric-hook-signature
//       [ruling.kore] (3), and of no other instance): the same fact at fewer instances, which the
//       hypothesis below implies wherever it implies one-value, and which gives a function no
//       value the backend must compile, as one-value gives none (c3440's rr, kompile's subsort
//       axioms of inj at each pair). The LLVM backend leaves an axiom with that attribute out of what it
//       compiles (llvm-backend lib/ast/AST.cpp, kore_axiom_declaration::is_required), and it does
//       not compile stated facts at all otherwise (kink's bisection: codegen aborts on them).
//       An axiom with no recognised fact (a function's equation, an erratum, a named silence, a
//       simplification, the prelude's inj axiom, a sort's no-junk axiom: K-shaped texts such as c7's
//       and c320's write one, \or of the sort's constructor terms, with constructor{}(), which
//       is_required leaves out by that attribute) is NOT marked: an equation gives a function its
//       value, which the backend must compile, and dropping it would rest the answer on more than
//       the hypothesis below. Such an axiom the backend cannot compile is its own answer (step 2).
//       The decision's words are "the case's own non-rule axioms"; this adapter marks the subset
//       that states facts of symbols, for the reason just given (reported to the owner).
//   The hypothesis. With its stated facts skipped, the backend reads every symbol declared without
//   function{}() as a free constructor: injective, apart from every other such symbol, one value
//   at every argument. Its answers therefore hold under that hypothesis, named here: EVERY
//   NON-FUNCTION SYMBOL IS A FREE CONSTRUCTOR. Where a text states those facts, the hypothesis
//   agrees with the text; where a text leaves them unstated, a split between this leg and the
//   others is read as the hypothesis, not as a defect of kore.k. It is the decided hypothesis of
//   every answer this leg gives, so every answer but `unavailable` lists it as
//   `assumes: ["free-constructors"]` (ASSUMES; the name agreed with kink, whose protocol carries
//   `assumes` beside the catalogue reading ids of `readings`). No catalogue reading states it, so
//   HYPOTHESIS, the readings it would add, stays empty. The count of skipped axioms is the metric
//   `llvm-stated-facts-skipped`.
//
// The request (requestRefusal, before step 0): the adapter forms a request of the backend only
// where MODULE names exactly one module of DEF and PGM is a KORE pattern that reads against it;
// otherwise it answers could-not-apply, adapter-refused, saying which. It refuses no request for
// DEF's validity by k-rust's checker (k-rust's judgement, not the backend's: an answer resting on
// it would agree with kore.k by construction); such a DEF goes on to step 0 like any other, where
// the form steps may refuse it (a text of several modules at 0b), and step 4 reads validity() only
// to tell an unread final of an invalid text (adapter-refused) from one of a valid text (exit 1).
//
// The run:
//   1. PGM, read by the binding against DEF's MODULE (requestRefusal), and its sort there.
//   2. Codegen: llvm-kompile-matching on the text of step 0 with heuristic qbaL and threshold 0 (the
//      decision trees), then llvm-kompile of the text and those trees as object type `search`, the
//      interpreter that collects every final. Acceptance is codegen's: the interpreter is built
//      (llvm-kompile exits 0 and wrote it). The matching step's exit status is recorded and never
//      read as acceptance (kink's bisection: matching exits 0 on texts codegen then fails on).
//      A refusal is the backend's own report that it does not take the text, given as an ordinary
//      exit status (any nonzero status no signal's death gives, ordinaryFailure); a death by a
//      signal is no refusal (a8's ruling, 2026-11-29, on c712). A codegen that exits with an
//      ordinary status and one of the signatures CODEGEN_REFUSALS names (the linker's report of an
//      undefined hook function, c751-c758: the text declares a symbol with a hook, e.g.
//      BYTES.decodeBytes, whose function the backend's runtime library does not define, so no
//      interpreter of the text can be linked; the KORE scanner's report of a character outside its
//      lexicon, n33 and c1332: a raw character in a string literal, status 255) is
//      could-not-apply, `backend-refused: llvm-kompile: <its log, scrubbed>`, where the matching
//      step exited 0 and the log names no std::bad_alloc (codegenRefused). A codegen that dies by
//      SIGABRT or SIGSEGV (llvm-kompile's wrapper passes on its child's death as 128 + the signal,
//      134 or 139, and its log names the death, CODEGEN_DEATHS: kink's bisection on c320's text
//      with its facts unmarked, an uncaught std::out_of_range, an abort, a segmentation fault;
//      c712, recorded, a segmentation fault) where the matching step exited 0 and the log names no
//      std::bad_alloc is could-not-apply, `aborted: <the signal and exit>`
//      (codegenSignalled): the compiler's process ended by an abort or a fault on the text it
//      was given, as the interpreter's death on the start is the interpreter's (3); where in the
//      process, the adapter cannot tell (header, `aborted`). The reason keeps the log only where it holds
//      the C++ runtime's report of an uncaught exception, which names the failure; a bare signal's
//      log holds only the wrapper's line, which depends on the host's core settings. Unlike the run's, the build's limits are not
//      recorded: codegen runs under the host's stack limit, so a compiler recursion deeper than
//      that limit would be read as the text's (reported, not settled). A matching
//      step that exits 1 is the backend's refusal only by a signature of MATCHING_REFUSALS (a8's
//      ruling, 2026-11-29): its log's abort site (the exception's class and the first frame in the
//      backend's code) is an arm's, and DEF as written holds that arm's shape, a construct outside
//      the shapes the backend's readers take, read through the binding (matchingRefused); that is
//      could-not-apply, `backend-refused: llvm-kompile-matching, signature <arm> (..): <the logs>`.
//      Its exit status alone, or its site alone, is never a refusal: the same sites also stop
//      texts a named identity brings inside those shapes. Any other failure gives no answer
//      (exit 1).
//   3. The run: the interpreter on the start (PGM as the binding prints it) at depth -1, which the
//      search reads as no bound (llvm-backend runtime/util/search.cpp take_search_steps: a finite
//      depth counts states taken from the queue and drops the queue silently where it reaches 0,
//      so a finite bound could cut the set of finals with no sign). Without --statistics the output
//      file holds exactly one pattern (runtime/util/ConfigurationPrinter.cpp print_configurations:
//      `\or{SortGeneratedTopCell{}}(..)` of the finals, `\bottom{SortGeneratedTopCell{}}()` for none),
//      so nothing is cut from it. A run that does not end is kink's time_ms (LIFETIME_S here kills
//      the process), never an answer. An interpreter that dies with the C++ runtime's report of an
//      uncaught exception that is no std::bad_alloc (runCrashed) is could-not-apply,
//      `aborted: <its exit and log>`, but for one report whose site is known: the throw of
//      `Called finish_rewriting with no output file specified` (runStuckFunctionCall) is a stuck
//      function call the search interpreter cannot report, could-not-apply
//      `backend-internal-error: stuck function call in search mode cannot be reported: ..` (a8
//      2026-12-04; REASON_PREFIXES names the site). An interpreter that codegen built and that
//      dies on the start by SIGABRT, SIGSEGV or SIGFPE (exit 134, 139 or 136) is could-not-apply,
//      `aborted: <the signal and exit>` (runSignalled), only where the run's limits
//      are the adapter's own, fixed and recorded, and no host's: the run had the systemd scope's
//      guard (no RLIMIT_AS, so no allocation refused by an address-space limit that varies with the
//      host; a kill at MemoryMax is SIGKILL and memory.events fails the run before this is read)
//      and the stack limit RUN_STACK_KIB, 1 GiB (`ulimit -s` before the interpreter starts, the
//      limit it then had recorded as `stack`). A finite stack can itself give SIGSEGV, to a
//      recursion deeper than 1 GiB holds; so the claim is not that no limit could cause the
//      signal, but that under one fixed limit, the same on every host, the death is determined by
//      the text, the build and that limit, and is the interpreter's on its input: a backend that
//      needs more than 1 GiB of stack for one start has failed on it. The interpreter also runs
//      with the core-size limit 0: no core is ever read, and with the stack limit lifted the host's
//      core handler took about three minutes per death (c35, c266) against two seconds without a
//      core. c266 aborts and c35 faults on the same start at every run: under the host's 8 MiB
//      default, with the limit lifted, and under 1 GiB (2026-11-29, at least twice each), so neither
//      death is a stack overflow that 1 GiB brings on. Elsewhere (the RLIMIT_AS fallback, or a
//      stack limit the hard limit does not allow) such a death gives no answer (exit 1). The reason
//      omits the log: around a signal it holds only `timeout`'s line about a core dump, which
//      depends on the host's core settings.
//   4. The end, read by the binding (normalizeLlvmEndKoreSpellingNative over the text run; a8's
//      ruling (d)): the finals it denotes, each once, each Float domain value at a FLOAT.Float-
//      hooked sort written in kore.k's spelling of its value, a NaN or an infinity kept as written.
//      The binding is given the start's sort (step 1): the interpreter prints a term's sort from the
//      place the term fills, and a final fills none, so it writes `(null)` for a final's own sort
//      (a `\dv`'s sort: c80; an injection's target: c440, c442, c443, c701, c702). Every final of
//      a search from a start at sort S is at S (each `\rewrites{S}` relates two patterns of S), so
//      the binding reads that `(null)` as S; a `(null)` anywhere else it refuses, naming the final.
//      S is the sort of the start as the interpreter is given it, which here is PGM itself (step
//      3 wraps nothing); an adapter that wraps the start must pass the wrapped start's sort and
//      unwrap only after the fill.
//      Where the binding refuses to respell one (above range, unreadable), the end is read by
//      normalizeLlvmEndNative instead, keeping that Float as the backend wrote it, and the refusal
//      is the evidence line's `float_spelling_refused` (with `floats` and the raw end); then finals-answer.mts
//      reads each against MODULE at the start's sort, takes the end's normal form of PGM, the
//      start, whose free variables it keeps, and builds `done(..)`. A search with no bound always ends with at least one final, so an end with none
//      is no answer (exit 1), as is a final that does not read, with two exceptions, each an
//      adapter-refused could-not-apply:
//        - the end is a KORE pattern (parseKoreNative reads it) and both readers refuse it: the
//          binding cannot write it as kore.k's answer, e.g. a Float \dv with no canonical text
//          (c460 `0.100000000e1p24x1`, no format of exponent width 1; c464 `..p24x0`); the reason
//          is the binding's, which names the value. An end that is no KORE pattern at all stays no
//          answer (exit 1): that is the end reader's gap, not a fact of the text. Of the two
//          Floats named, `..p24x0` names no element (a format field of 0) and `..p24x1` a value of
//          a format k-rust does not compute (a field of 1); the binding reports both as
//          `unreadable`, telling them apart only in its message's text, which this adapter does
//          not read, so both stay adapter-refused (reported to the owner);
//        - a final does not read against MODULE (FinalUnread) and DEF itself is no valid KORE text
//          by the binding (validity(), not null): the backend ran a text the binding refuses
//          (t412-ill-sorted-application), so the adapter writes no end of it; the reason names
//          the binding's violation of DEF and the final's. The adapter cannot tell from this
//          whether the backend's final follows from the ill-sorted text or is ill-sorted of its own;
//          on a valid DEF an unread final stays no answer (exit 1).
//
// The answer:
//   final            {"end": "final", "cells": {"answer": done(..)}, "readings": [..], "metrics"}
//   could-not-apply  the reason starts with exactly one prefix of REASON_PREFIXES: `adapter-refused:`
//                    DEF that does not read, a request it cannot form (MODULE not one module of
//                    DEF, PGM no pattern of MODULE), a form step the binding refuses (0i, 0a,
//                    0b), an end the binding cannot write, or an unread final of an invalid DEF (4);
//                    `backend-refused:` codegen's refusal, or the matching step's refusal by
//                    signature (2); `aborted:` codegen's death by a signal (2),
//                    or the interpreter's crash on the start (3), naming the signal and the site
//                    where the log names one; `backend-internal-error:` the interpreter's abort on
//                    a stuck function call, which the search mode cannot report (3, below); after
//                    it the reason as given, kept raw.
// `assumes`: ["free-constructors"] on every answer but `unavailable` (header, "The hypothesis").
// `readings`: HYPOTHESIS on every answer from step 0c on, and START_READING
// (`kk:t439-kompiled-start#initializer-value`, as reference-k-direct lists it) on every answer
// that rests on the start (the run's).
// `metrics` of a final: the form counts (form-identities-applied, form-has-domain-values-added,
// form-rewrite-sides-wrapped, form-rewrite-sides-already-wrapped, form-rewrite-requires-moved-first,
// form-rewrite-requires-first, llvm-prelude-sentences-added, llvm-prelude-sentences-reused,
// llvm-prelude-attributes-aligned, llvm-stated-facts-skipped)
// and llvm-floats-canonicalised (Float domain values the backend wrote in another text than the
// canonical one); no view compares them. Every other answer's reason ends with the form counts.
//
// A run that gives no answer exits 1 with its reason on stderr: a codegen failure of no known
// signature (a matching abort that matches no arm included), a run that exits nonzero (but as step 3 answers) or outlives LIFETIME_S, a kill at the
// scope's MemoryMax, a build or run the host stopped by a signal (llvm-direct-run.mts byTheHost:
// SIGKILL, SIGTERM, SIGHUP, SIGINT; such a call states no reply, so none is recorded), an end that is no KORE pattern, an end with no final, a final that does not
// read. A malformed
// request exits 2, and so does a tool that is not the pin's.
//
// Memory and time, as reference-k-direct.mts bounds a reference process: each process in its own
// `systemd-run --user --scope` with MemoryMax 16G and no swap (judged by memory.events), or, with no
// user manager, under an RLIMIT_AS of 24 GiB; under nice 19; under `timeout` at LIFETIME_S.
//
// The tools resolve from `dirname "$K_KOMPILE"` (else `command -v kompile`), K_LLVM_KOMPILE and
// K_LLVM_KOMPILE_MATCHING overriding; each must resolve (realpath) to the pinned store's executable
// of its name, and llvm-backend-version must print the pin's `llvm_backend`. The binding is the
// .node file LLVM_DIRECT_BINDING names: this leg's own variable, apart from L2's KORE_K_BINDING
// and L3's KRUST_DIRECT_BINDING. LLVM_DIRECT_BINDING or KORE_K_KRUST_DEFINITION unset:
// {"end": "unavailable"}.
//
// Memoized calls (kink's `calls`, calls.mts; FLOW.toml): the backend's two calls, `build` and
// `run`, are one session started from the text built under this host's guard and stack limit
// (MemoBackend: `{backend, definition_sha256, syntax_sha256, guard, stack}`), each recorded by kink under
// that session, the earlier request and its own bytes, and the leg's `calls.identity`: the run
// side (llvm-direct-run.mts: the tools and the live backend) and llvm-direct.pin. Everything else
// (the binding's step 0 rewrites, the reading of the end, the answer) runs live on every compare,
// so a rebuilt binding re-derives the answer from the same records and makes a call only where
// its rewrites changed the text built or the start. The tools are found at the first call made
// live; a tool or the pinned K absent there is no reply (`unavailable`), never recorded.
//
// Evidence: with LLVM_DIRECT_EVIDENCE=FILE one JSON line per run is appended: DEF's sha256, the run
// text's sha256, the form reports (identities, domain values, sides, prelude sentences, the skipped axioms
// each with its fact, the unmarked non-rule axioms each with its fact, erratum and silence), the
// floats, the guard and the end. With LLVM_DIRECT_RECORD=FILE the backend's replies (codegen's and
// the run's, logs scrubbed) are written to FILE: the fixtures of llvm-direct.test.mts are such files.
//
// No KORE or K is read, composed or compared here as text: the binding reads, rewrites and prints
// every text and term. The one term built here is the attribute non-executable{}(), as KORE JSON.

import { createRequire } from "node:module";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { doneAnswer, FinalUnread, type FinalsBinding, type KoreKDefinition } from "./finals-answer.mts";
import { Calls, callsOf, Lines, requestText, Stopped } from "./calls.mts";
import { serve, SERVE_FLAG, type Row } from "./serve.mts";
import {
  fail, Failure, guardUsed, HEURISTIC, limits, LiveBackend, RUN_STACK_KIB, scrubLog, SEARCH_DEPTH, THRESHOLD, tools, Unavailable,
  type Backend, type BuildReply, type Limits, type RunReply, type Step, type Tools,
} from "./llvm-direct-run.mts";

export { fail, Failure, HEURISTIC, LiveBackend, RUN_STACK_KIB, scrubLog, SEARCH_DEPTH, THRESHOLD, tools, Unavailable };
export type { Backend, BuildReply, Limits, RunReply, Step };

const PROTOCOL = "kink-implementation/6";
const VARIABLES = ["DEF", "PGM", "MODULE"] as const;
export const SKIP_ATTRIBUTE = "non-executable";

// The named hypothesis (header, "The hypothesis"): its catalogue reading ids, none yet.
export const HYPOTHESIS: readonly string[] = [];
export const START_READING = "kk:t439-kompiled-start#initializer-value";

// Codegen failures read as the backend's refusal of the text (step 2), each with an ordinary exit
// status; a signature is the fragments its log holds, all of them:
// - the linker's report of a hook function the runtime library does not define (ld.lld,
//   c751-c758: hook_BYTES_decodeBytes);
// - the KORE scanner's report of a character its lexicon has no token for. llvm-kompile-codegen
//   reads the text with that scanner, whose last rule takes any character no other rule takes,
//   `<*>. { error(*loc, std::string("Unknown token \"") + yytext + std::string("\"\n")); }`, and
//   whose error() writes `"Scanner error at " << loc << ": " << err_message` and calls exit(-1),
//   status 255 (k/llvm-backend/src/main/native/llvm-backend/lib/parser/KOREScanner.l:109, :126-129,
//   at the pinned K's commit). It is the backend's statement of the limit of what it reads, made
//   by the process itself, never a death. n33 (a raw non-ASCII character in a string literal) and
//   c1332 (a raw tab in one). The scanner's other error() reports are unobserved and unlisted.
export const CODEGEN_REFUSALS: readonly (readonly string[])[] = [
  ["undefined symbol: hook_"],
  ["Scanner error at ", ": Unknown token \""],
];
// Codegen's deaths by a signal (step 2), read as its abort on the text (`aborted`): the
// status llvm-kompile's wrapper passes on (128 + the signal) and the reports of that death its log
// holds, each observed: kink's bisection on c320's text (v1, v3, v4-noK: an uncaught
// std::out_of_range, then the wrapper's `Aborted`; v2: an abort; v3: a segmentation fault) and
// c712 (the wrapper's `Segmentation fault`, llvm-direct.fixtures/c712.transcript.json).
export const CODEGEN_DEATHS: Record<number, { signal: string; reports: readonly string[] }> = {
  134: { signal: "SIGABRT", reports: ["terminate called after throwing an instance of", "Aborted"] },
  139: { signal: "SIGSEGV", reports: ["Segmentation fault"] },
};
// The largest signal number on this host (Linux: SIGRTMAX, 64, as `kill -l SIGRTMAX` prints it;
// os.constants.signals lists no realtime signal, so it cannot give the bound).
export const SIGNAL_MAX = 64;
// An ordinary exit status: a process that ended by itself, with a failure. The guard's shell
// records a death by signal n as 128 + n (`wait`), and `timeout` and llvm-kompile's wrapper pass
// a child's status on unchanged, so 129 to 128 + SIGNAL_MAX is a signal's death and no ordinary
// status. Any other nonzero status is one no signal gives: a process's own exit(n), taken mod
// 256, as the KORE scanner's exit(-1) is 255.
export const ordinaryFailure = (exit: number) => exit > 0 && !(exit > 128 && exit <= 128 + SIGNAL_MAX);


// ---------------------------------------------------------------------------------------------
// The binding's surface.

export interface ObjectDefinition {
  moduleNames(): string[];
  patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  normalizeEnd(sortJson: string, finalsJson: string[], startJson: string): string[];
  toJson(pretty?: boolean): string;
  validity(): string | null; // the first validity violation of the text, as JSON, or null
}

export interface Binding extends FinalsBinding {
  parseKoreDefinitionNative(source: string): ObjectDefinition;
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  addHasDomainValuesNative(text: string): string;
  wrapRewriteSidesNative(text: string): string;
  nameLeftSideTopsNative(text: string): string;
  terminateEquationArgumentsNative(text: string): string;
  bindMembershipVariablesNative(text: string): string;
  dropUnappliedAliasesNative(text: string, also: string[]): string;
  addKPreludeNative(text: string): string;
  statedFactAxiomsNative(text: string): string;
  replaceKoreAttributesNative(text: string, edits: { module?: string; index?: number; attributes: string }[]): string;
  normalizeLlvmEndNative(definitionText: string, endText: string, sortJson?: string): string;
  normalizeLlvmEndKoreSpellingNative(definitionText: string, endText: string, sortJson?: string): string;
}

// A Float domain value of the end as the backend wrote it and as written in kore.k's spelling.
export type FloatSpelled = { sort: string; written: string; canonical: string };

const REQUIRED = [
  "parseKoreNative", "printKoreNative", "parseKoreDefinitionNative", "openRunnableDefinitionNative",
  "addHasDomainValuesNative", "wrapRewriteSidesNative", "addKPreludeNative", "statedFactAxiomsNative",
  "replaceKoreAttributesNative", "normalizeLlvmEndNative", "normalizeLlvmEndKoreSpellingNative",
  "nameLeftSideTopsNative", "terminateEquationArgumentsNative", "bindMembershipVariablesNative", "dropUnappliedAliasesNative",
] as const;

// ---------------------------------------------------------------------------------------------
// Step 0: the text's form.

// One place step 0i applied a named identity: `sentence` is its position in DEF.
export type IdentityApplied = { module: string; sentence: number; identity: string; statement: string; sort: string; name: string | null };
// `left` is requires-moved-first or requires-first where the left side holds a requires clause
// (written first, or first already: reference-k-direct.mts step 0).
export type SideWrap = { module: string; sentence: number; rewrite: number; sort: string; left: "wrapped" | "already-wrapped" | "requires-moved-first" | "requires-first"; right: "wrapped" | "already-wrapped" };
export type DomainValuesAdded = { module: string; sentence: number; sort: string };
export type SentenceAdded = { module: string; sentence: number; kind: string; name: string | null };
// `instance`: for form one-value-at only, the sort arguments the axiom applies the symbol at, as KORE
// (the binding's KoreStatedFact).
export type Fact = { form: string; symbols: string[]; instance?: string[] };
export type FactAxiom = { module: string; sentence: number; fact: Fact | null; erratum: string | null; silence: { entry: string; point: string } | null };
// An axiom given the skip attribute; `already`: it carried it as written.
export type Skipped = { module: string; sentence: number; fact: Fact; already: boolean };

export interface Form {
  text: string; // the text the backend compiles
  identities: IdentityApplied[];
  domainValues: DomainValuesAdded[];
  sides: SideWrap[];
  prelude: SentenceAdded[];
  aligned: Aligned[]; // the case's kseq and dotk whose attribute lists step 0b wrote as the prelude's
  skipped: Skipped[];
  unmarked: FactAxiom[]; // the non-rule axioms of the case left as written (no recognised fact)
}

export function formMetrics(form: Form): Record<string, number> {
  const sides = form.sides.flatMap((s) => [s.left, s.right]);
  return {
    "form-identities-applied": form.identities.length,
    "form-has-domain-values-added": form.domainValues.length,
    "form-rewrite-sides-wrapped": sides.filter((s) => s === "wrapped").length,
    "form-rewrite-sides-already-wrapped": sides.filter((s) => s === "already-wrapped").length,
    "form-rewrite-requires-moved-first": sides.filter((s) => s === "requires-moved-first").length,
    "form-rewrite-requires-first": sides.filter((s) => s === "requires-first").length,
    "llvm-prelude-sentences-added": form.prelude.filter((s) => s.kind !== "reused").length,
    "llvm-prelude-sentences-reused": form.prelude.filter((s) => s.kind === "reused").length,
    "llvm-prelude-attributes-aligned": form.aligned.length,
    "llvm-stated-facts-skipped": form.skipped.length,
  };
}

const message = (e: unknown) => (e instanceof Error ? e.message : String(e));

// Step 0i: the named identities, in the header's order, over DEF; `starts` are the pattern texts
// read with it (PGM), which an alias must not be applied in to be dropped.
export function identityRewrites(binding: Binding, defText: string, starts: string[]): { text: string; applied: IdentityApplied[] } | Answer {
  const steps: [string, (text: string) => string][] = [
    ["the \\top arguments of its rules' left sides could not be named", (t) => binding.nameLeftSideTopsNative(t)],
    ["its equations' argument conjunctions could not be ended by \\top", (t) => binding.terminateEquationArgumentsNative(t)],
    ["its equations' membership variables could not be bound", (t) => binding.bindMembershipVariablesNative(t)],
    ["its unapplied aliases could not be dropped", (t) => binding.dropUnappliedAliasesNative(t, starts)],
  ];
  let text = defText;
  const applied: IdentityApplied[] = [];
  for (const [what, rewrite] of steps) {
    try {
      const result = JSON.parse(rewrite(text)) as { text: string; applied: IdentityApplied[] };
      text = result.text;
      applied.push(...result.applied);
    } catch (e) {
      return couldNotApply(`${ADAPTER_REFUSED} DEF's form: ${what}: ${message(e)}`, []);
    }
  }
  return { text, applied };
}

// Steps 0i to 0c, or the could-not-apply answer where the binding refuses one. `starts`: as for
// identityRewrites.
export function formRewrites(binding: Binding & ShapeQueries, defText: string, starts: string[]): Form | Answer {
  const identities = identityRewrites(binding, defText, starts);
  if ("end" in identities) return identities;
  let added: { text: string; applied: DomainValuesAdded[] };
  try {
    added = JSON.parse(binding.addHasDomainValuesNative(identities.text));
  } catch (e) {
    return couldNotApply(`${ADAPTER_REFUSED} DEF's form: hasDomainValues at its hooked sorts could not be added: ${message(e)}`, []);
  }
  let wrapped: { text: string; applied: SideWrap[] };
  try {
    wrapped = JSON.parse(binding.wrapRewriteSidesNative(added.text));
  } catch (e) {
    return couldNotApply(`${ADAPTER_REFUSED} DEF's form: its rewrite sides could not be written \\and{S}(\\top{S}(), _): ${message(e)}`, []);
  }
  const prelude = addPrelude(binding, wrapped.text);
  if ("end" in prelude) return prelude;
  const marked = markSkips(binding, prelude.text, prelude.applied);
  return { text: marked.text, identities: identities.applied, domainValues: added.applied, sides: wrapped.applied, prelude: prelude.applied, aligned: prelude.aligned, skipped: marked.skipped, unmarked: marked.unmarked };
}

// Step 0b's K sequence (header, 0b): the attribute keys a declaration of kseq or dotk may carry
// beyond the prelude's, or lack of them, with no change to what LLVM compiles. On a symbol
// declaration marked neither function{}() nor hook{}(..) (a constructor to the backend) the backend
// reads none of them: injective names no key of its attribute table (llvm-backend
// include/kllvm/ast/attribute_set.h, key), constructor and functional it reads on an axiom only
// (lib/ast/AST.cpp, kore_axiom_declaration::is_required), and functional, with total, on a symbol
// only where that symbol is also a function (matching Generator.scala:260, the exhaustiveness check;
// lib/codegen/Decision.cpp and CreateTerm.cpp, the purity of a function's code). So a case's kseq
// or dotk whose attributes are some of these keys, each with no argument, compiles to the same
// constructor whatever its list; the adapter writes the prelude's list there, and the binding's
// equality check then reuses the case's declaration, signature compared by the binding.
export const K_SEQUENCE_NAMES = ["kseq", "dotk"] as const;
export const K_SEQUENCE_UNREAD_KEYS = ["constructor", "functional", "injective"] as const;
// The prelude's attribute list of kseq and dotk (k-rust's emitted prelude), as KORE JSON.
const K_SEQUENCE_ATTRIBUTES = K_SEQUENCE_UNREAD_KEYS.map((name) => ({ tag: "App", name, sorts: [], args: [] }));

// A case's declaration of kseq or dotk whose attribute list step 0b rewrote; `attributes`: the
// keys it had as written, in order.
export type Aligned = { module: string; sentence: number; name: string; attributes: string[] };

// The sort declarations of SortK and SortKItem, and the attribute keys the backend reads on one to
// fix its category: hook{}(..) (lib/ast/AST.cpp, kore_composite_sort::get_category and get_hook),
// and, with no hook, hasDomainValues{}() or token{}() (matching pattern/SortCategory.scala:30-37,
// a token sort). The backend's own sentences take both sorts as plain sorts of terms: it declares
// rawTerm{}(SortKItem{}) : SortKItem{} and rawKTerm{}(SortK{}) : SortKItem{} itself (lib/ast/
// definition.cpp, insert_reserved_symbols), and its runtime builds inj{S, SortKItem{}} terms of
// every sort (runtime/util/util.cpp). A case's declaration of either sort that carries one of these
// keys is another sort to the backend than the prelude's (which carries none), so compiling the
// text with it would run another definition than the text with the prelude: the refusal stands.
export const K_SORT_READ_KEYS = ["hook", "hasDomainValues", "token"] as const;

function addPrelude(binding: Binding & ShapeQueries, text: string): { text: string; applied: SentenceAdded[]; aligned: Aligned[] } | Answer {
  const json = JSON.parse(binding.parseKoreDefinitionNative(text).toJson()) as {
    definition: { modules: { name: string; sentences: { tag: string; name?: string; attributes: { tag: string; name?: string; sorts?: unknown[]; args?: unknown[] }[] }[] }[] };
  };
  const aligned: Aligned[] = [];
  const edits: { module: string; index: number; attributes: string }[] = [];
  const read: string[] = [];
  for (const module of json.definition.modules) {
    module.sentences.forEach((s, index) => {
      const keys = s.attributes.map((a) => (a.tag === "App" ? a.name ?? "" : ""));
      if (s.tag === "Symbol" && (K_SEQUENCE_NAMES as readonly string[]).includes(s.name ?? "")) {
        const unread = s.attributes.every((a) => a.tag === "App" && (K_SEQUENCE_UNREAD_KEYS as readonly string[]).includes(a.name ?? "") && (a.sorts ?? []).length === 0 && (a.args ?? []).length === 0);
        if (unread) {
          aligned.push({ module: module.name, sentence: index, name: s.name!, attributes: keys });
          edits.push({ module: module.name, index, attributes: JSON.stringify(K_SEQUENCE_ATTRIBUTES) });
        }
      }
      if (s.tag === "Sort" && (s.name === "SortK" || s.name === "SortKItem")) {
        // With a hook the category is the hook's alone; hasDomainValues or token counts without one.
        const held = keys.includes("hook") ? ["hook"] : keys.filter((k) => (K_SORT_READ_KEYS as readonly string[]).includes(k));
        if (held.length > 0) {
          const hook = held.includes("hook") ? ` ${JSON.stringify(binding.koreSentenceAttributeStringNative(JSON.stringify(s), "hook"))}` : "";
          read.push(`${s.name} (sentence ${index} of module ${module.name}) carries ${held.join(", ")}${hook}`);
        }
      }
    });
  }
  const modules = json.definition.modules.length;
  const several = modules === 1 ? "" : `; DEF has ${modules} modules: the binding writes the prelude into a text of one module only, and the backend reads every module's sentences into one definition (llvm-backend lib/ast/definition.cpp, kore_definition::add_module), which is MODULE's theory only where MODULE imports every other module, so no text this adapter can write gives the backend MODULE's meaning`;
  const refused = (e: unknown) => {
    const why = several + (read.length === 0 ? "" : `; DEF declares ${read.join("; ")}, which LLVM reads as that sort's category, while the prelude's SortK and SortKItem carry none and the backend's own sentences take them as plain sorts of terms (step 0b), so the text cannot be compiled with its own declaration in the prelude's place`);
    return couldNotApply(`${ADAPTER_REFUSED} DEF's form: the prelude's SortK, SortKItem and inj could not be added: ${message(e)}${why}`, []);
  };
  let result: { text: string; applied: SentenceAdded[] };
  try {
    result = JSON.parse(binding.addKPreludeNative(edits.length === 0 ? text : binding.replaceKoreAttributesNative(text, edits)));
  } catch (e) {
    // The refusal of the text as written, so that its reason names DEF's own sentences.
    if (edits.length === 0) return refused(e);
    try {
      binding.addKPreludeNative(text);
    } catch (e2) {
      return refused(e2);
    }
    return refused(e);
  }
  // Each aligned declaration must be one the binding reused: its signature is the prelude's.
  for (const a of aligned) {
    if (!result.applied.some((s) => s.kind === "reused" && s.name === a.name)) fail(1, `step 0b: ${a.name}, aligned, was not reused by the binding`);
  }
  return { ...result, aligned };
}

// Step 0c: the skip attribute on each stated fact of the case (positions read from `text`, the
// text after 0b), never on a sentence the prelude wrote or reused (a case's declaration or inj
// axiom identical to the prelude's, `kind: "reused"`: the prelude's own sentence, kept where the
// case wrote it; of those only a reused inj axiom is an axiom, a claim and no stated fact).
export function markSkips(binding: Binding, text: string, prelude: SentenceAdded[]): { text: string; skipped: Skipped[]; unmarked: FactAxiom[] } {
  const place = (module: string, sentence: number) => JSON.stringify([module, sentence]);
  const written = new Set(prelude.map((s) => place(s.module, s.sentence)));
  const axioms = (JSON.parse(binding.statedFactAxiomsNative(text)) as FactAxiom[]).filter((a) => !written.has(place(a.module, a.sentence)));
  const json = JSON.parse(binding.parseKoreDefinitionNative(text).toJson()) as {
    definition: { modules: { name: string; sentences: { attributes: { tag: string; name?: string }[] }[] }[] };
  };
  const skip = { tag: "App", name: SKIP_ATTRIBUTE, sorts: [], args: [] };
  const skipped: Skipped[] = [];
  const unmarked: FactAxiom[] = [];
  const edits: { module: string; index: number; attributes: string }[] = [];
  for (const a of axioms) {
    if (a.fact === null) {
      unmarked.push(a);
      continue;
    }
    const module = json.definition.modules.find((m) => m.name === a.module);
    const attributes = module?.sentences[a.sentence]?.attributes;
    if (!attributes) throw new Error(`the stated-fact reader names sentence ${a.sentence} of module ${a.module}, which the definition's JSON lacks`);
    const already = attributes.some((x) => x.tag === "App" && x.name === SKIP_ATTRIBUTE);
    skipped.push({ module: a.module, sentence: a.sentence, fact: a.fact, already });
    if (!already) edits.push({ module: a.module, index: a.sentence, attributes: JSON.stringify([...attributes, skip]) });
  }
  return { text: edits.length === 0 ? text : binding.replaceKoreAttributesNative(text, edits), skipped, unmarked };
}

// The interpreter's printer (IO.traceTerm's hook prints its term to stderr with it: logTerm.cpp:33) reads
// <kompiled dir>/syntaxDefinition.kore (printer.cpp:215) for the declaration of every symbol of the
// term it prints, and prints a symbol by its declaration's `format` attribute, with `terminals`
// marking which items of that format are terminals (printer.cpp:260-265, addBrackets.cpp:31-56):
// a symbol whose declaration has no format, outside the few names the printer formats by itself
// (kseq, dotk, inj and the matching logic's connectives, printer.cpp:39-67), is printed by no
// rule, and the printer calls abort() (AST.cpp:815-816, kore_composite_pattern::pretty_print), so
// the interpreter dies by SIGABRT on the run of a text whose rewrite reaches IO.traceTerm (c1302).
// A format is a presentation (K's concrete syntax) that a KORE text need not state, and the
// interpreter's value does not depend on it: what it prints is an effect beside the value (t740
// (2)). The printer's syntax for a text is the text built, each symbol declaration that lacks a
// format or terminals given its KORE application notation, `name{}(%1, ..., %n)` with terminals
// "1" followed by "01" n times (the head and open parenthesis, then each argument followed by a
// comma or the closing parenthesis): a term prints as the run made it, in KORE, as macros.kore's
// emptiness keeps it (llvm-direct-run.mts). A declaration that states format and terminals keeps
// them. A symbol with sort parameters gets its application notation without the sort list,
// `name(%1, ..., %n)`, terminals as above (a8's ruling (b), 2026-12-05): its application names the
// instance's sorts, which a format cannot write (a format is given the arguments only, AST.cpp
// kore_composite_pattern::pretty_print), and without a format a traced term holding it reaches the
// abort. The missing brace says the sorts are left out: `name{}(..)` would be the application at
// no sorts, which the symbol does not have. The prelude's inj gets `inj(%1)` too, in place of the
// printer's own rule (`%1`, printer.cpp:47; a declared format replaces it, printer.cpp:260), as
// kseq and dotk already print as `kseq{}(..)` and `dotk{}()`: a traced term prints whole, every
// symbol named. Only the printer reads this syntax; the text compiled is unchanged.
export function printerSyntax(binding: Binding, text: string): string {
  const json = JSON.parse(binding.parseKoreDefinitionNative(text).toJson()) as {
    definition: { modules: { name: string; sentences: { tag: string; name?: string; sortParameters?: unknown[]; argumentSorts?: unknown[]; attributes: { tag: string; name?: string }[] }[] }[] };
  };
  const str = (value: string) => ({ tag: "String", value });
  const edits: { module: string; index: number; attributes: string }[] = [];
  for (const module of json.definition.modules) {
    module.sentences.forEach((s, index) => {
      if (s.tag !== "Symbol") return;
      const stated = (key: string) => s.attributes.some((a) => a.tag === "App" && a.name === key);
      if (stated("format") && stated("terminals")) return;
      const n = (s.argumentSorts ?? []).length;
      const sorts = (s.sortParameters ?? []).length > 0 ? "" : "{}";
      const format = `${s.name}${sorts}(${Array.from({ length: n }, (_, i) => `%${i + 1}`).join(", ")})`;
      const kept = s.attributes.filter((a) => !(a.tag === "App" && (a.name === "format" || a.name === "terminals")));
      const given = [
        { tag: "App", name: "format", sorts: [], args: [str(format)] },
        { tag: "App", name: "terminals", sorts: [], args: [str("1" + "01".repeat(n))] },
      ];
      edits.push({ module: module.name, index, attributes: JSON.stringify([...kept, ...given]) });
    });
  }
  return edits.length === 0 ? text : binding.replaceKoreAttributesNative(text, edits);
}

function recordForm(a: Answer, form: Form | undefined): Answer {
  if (!form || a.end === "unavailable") return a;
  const counts = formMetrics(form);
  if (a.end === "final") return { ...a, metrics: { ...counts, ...a.metrics } };
  const said = Object.entries(counts).map(([k, v]) => `${k} ${v}`).join(", ");
  return { ...a, reason: `${a.reason} (on DEF after its form rewrites: ${said})` };
}

// ---------------------------------------------------------------------------------------------
// The backend's replies (llvm-direct-run.mts) as the leg reads them.

export type Answer =
  | { end: "final"; cells: { answer: string }; readings: string[]; metrics?: Record<string, number>; assumes?: string[] }
  | { end: "could-not-apply" | "exhausted" | "unavailable"; reason: string; readings: string[]; assumes?: string[]; class?: string };

// The request (header, "The request"): could-not-apply, adapter-refused, where the adapter cannot
// form a request of the backend: MODULE names no module of DEF or more than one (a text that
// declares that name twice), or PGM is no KORE pattern or does not read against MODULE; null where
// it can. DEF's validity is not asked here: that is the backend's to show.
export function requestRefusal(binding: Binding, object: ObjectDefinition, module: string, pgm: string): Answer | null {
  const declared = object.moduleNames().filter((m) => m === module).length;
  if (declared !== 1) {
    return couldNotApply(`${ADAPTER_REFUSED} no request can be formed: MODULE ${JSON.stringify(module)} names ${declared === 0 ? "none" : `${declared}`} of DEF's modules (${object.moduleNames().map((m) => JSON.stringify(m)).join(", ")}), not exactly one`, []);
  }
  let start: { json: string };
  try {
    start = binding.parseKoreNative(pgm);
  } catch (e) {
    return couldNotApply(`${ADAPTER_REFUSED} no request can be formed: PGM is no KORE pattern: ${message(e)}`, []);
  }
  let reading: { violation: unknown };
  try {
    reading = JSON.parse(object.patternViolation(module, start.json));
  } catch (e) {
    return couldNotApply(`${ADAPTER_REFUSED} no request can be formed: PGM cannot be read against module ${module} of DEF: ${message(e)}`, []);
  }
  if (reading.violation !== null) return couldNotApply(`${ADAPTER_REFUSED} no request can be formed: PGM does not read against module ${module} of DEF: ${JSON.stringify(reading.violation)}`, []);
  return null;
}

// Every answer of this leg but `unavailable` lists the hypothesis its free-constructor reading
// takes (header, "The hypothesis"), as `assumes`, by the name agreed with kink.
export const FREE_CONSTRUCTORS = "free-constructors";
export const ASSUMES: readonly string[] = [FREE_CONSTRUCTORS];

// The prefix of every could-not-apply reason, exactly one, chosen by the phase that stopped the
// run and what its reply shows, as the named predicates below read it (as
// reference-k-direct.mts's REASON_PREFIXES); runStuckFunctionCall's STUCK_FUNCTION_CALL is the one
// throw site ruled the backend's own:
//   backend-refused:        codegen refuses the text (step 2, codegenRefused), or the matching
//                           step aborts with a signature of MATCHING_REFUSALS (step 2,
//                           matchingRefused);
//   aborted:                codegen dies by SIGABRT or SIGSEGV on the text (step 2,
//                           codegenSignalled), or the built interpreter dies on the start with the C++ runtime's report
//                           of an uncaught exception other than an allocation failure and other
//                           than STUCK_FUNCTION_CALL's (step 3, runCrashed), or by SIGABRT, SIGSEGV or SIGFPE under the adapter's
//                           fixed limits: the guard scope and the 1 GiB stack (step 3,
//                           runSignalled).
//                           The reason names the signal and exit, and keeps the runtime's report
//                           where the log holds one (the exception's class and its what(), which
//                           may name the function that threw). The label claims only that the
//                           process ended by an abort or a fault on this input: a death leaves
//                           no site the adapter can read (no core is kept), and an uncaught
//                           exception's report names the exception, not that the fault lies in
//                           the backend's own logic rather than in what it was given (c1302's
//                           abort was the printer's, reached because the kompiled directory the
//                           adapter assembled gave its symbols no format);
//   backend-internal-error: an abort at a site known to lie in the backend's own logic, added
//                           only with its source-read justification, as MATCHING_REFUSALS names
//                           its arms. One site is known (a8 2026-12-04): the built interpreter's
//                           abort on the start with the runtime's report of STUCK_FUNCTION_CALL,
//                           `Called finish_rewriting with no output file specified` (step 3,
//                           runStuckFunctionCall; 27 runs at base6, c13 among them, pinned by
//                           llvm-direct.fixtures/c13). It is thrown at
//                           runtime/util/finish_rewriting.cpp:52-54, reached from a function call
//                           where none of the function's equations applies (codegen's
//                           abort_when_stuck, lib/codegen/Decision.cpp:853-902, the one call with
//                           error true), because the search main (runtime/main/search.cpp) never
//                           calls init_outputs (only the main interpreter does, main.ll:113), so
//                           output_file is null; no argument of the search interpreter sets it.
//                           The reason says so first: a stuck function call in search mode cannot
//                           be reported, a limit of the backend, not a verdict on the program;
//   adapter-refused:        DEF that does not read, a request the adapter cannot form
//                           (requestRefusal), a form step the binding refuses (0i, 0a, 0b), an end
//                           the binding cannot write, or an unread final of an invalid DEF (step 4).
export const BACKEND_REFUSED = "backend-refused:";
export const BACKEND_INTERNAL_ERROR = "backend-internal-error:";
export const ABORTED = "aborted:";
export const ADAPTER_REFUSED = "adapter-refused:";
export const REASON_PREFIXES = [BACKEND_REFUSED, BACKEND_INTERNAL_ERROR, ABORTED, ADAPTER_REFUSED] as const;
// The prefix's word, without its colon, is also the answer's `class` member (kink's could-not-apply
// class); the prefix stays in the reason for people reading it. A reason with none is a defect of
// this adapter (exit 1).
export function reasonClass(reason: string): string {
  const prefix = REASON_PREFIXES.find((p) => reason.startsWith(p));
  if (prefix === undefined) fail(1, `a could-not-apply reason without one of ${REASON_PREFIXES.join(" ")}: ${reason.slice(0, 80)}`);
  return prefix.slice(0, -1);
}

const couldNotApply = (reason: string, readings: readonly string[]): Answer => ({ end: "could-not-apply", reason, readings: [...readings], assumes: [...ASSUMES], class: reasonClass(reason) });
const sha256 = (bytes: string | Buffer) => createHash("sha256").update(bytes).digest("hex");

// Codegen's refusal of the text: it exited with an ordinary failure status (never a signal's) and a
// CODEGEN_REFUSALS signature after the matching step ran to its end (exit 0; this reads no
// acceptance from it, only that codegen had its trees), and the log names no allocation failure
// (std::bad_alloc is a fact of the host's memory under the RLIMIT_AS fallback, never of the text:
// that run gives no answer).
export function codegenRefused(b: BuildReply): boolean {
  return !b.built && b.matching.exit === 0 && ordinaryFailure(b.codegen.exit) && !b.codegen.log.includes("bad_alloc")
    && CODEGEN_REFUSALS.some((signature) => signature.every((s) => b.codegen.log.includes(s)));
}

// Codegen's death by a signal on the text (step 2), read as its abort (`aborted`): after the
// matching step exited 0, llvm-kompile's status is a CODEGEN_DEATHS signal's and its log holds a
// report of that death, and the log names no allocation failure (as codegenRefused). A status alone,
// with no report of the death, gives no answer.
export function codegenSignalled(b: BuildReply): boolean {
  const death = CODEGEN_DEATHS[b.codegen.exit];
  return !b.built && b.matching.exit === 0 && death !== undefined && !b.codegen.log.includes("bad_alloc")
    && death.reports.some((s) => b.codegen.log.includes(s));
}

// The interpreter's death on the start (step 3), read as its abort on the text (`aborted`):
// it exited nonzero with the C++ runtime's report of an uncaught exception (RUNTIME_CRASHES), and
// the log names no allocation failure (std::bad_alloc is a fact of the host's memory under the
// RLIMIT_AS fallback, never of the text: that run gives no answer). It reads no exit status alone;
// a death that leaves only a status is runSignalled's. A kill at the scope's MemoryMax and a stop at
// LIFETIME_S have already failed the run (guarded). This keeps codegenSignalled's logic for the run.
export const RUNTIME_CRASHES = ["terminate called after throwing an instance of"];
export function runCrashed(r: RunReply): boolean {
  return r.exit !== 0 && !r.log.includes("bad_alloc") && RUNTIME_CRASHES.some((s) => r.log.includes(s));
}

// The one crash of the run whose site is known to lie in the backend's own logic (a8 2026-12-04):
// a stuck function call, which the search interpreter cannot report (`backend-internal-error`,
// step 3). Codegen routes a call of a function none of whose equations applies to abort_when_stuck
// (llvm-backend lib/codegen/Decision.cpp:853-902), which calls finish_rewriting with error true;
// finish_rewriting throws std::runtime_error with STUCK_FUNCTION_CALL as its what() where no output
// file is set (runtime/util/finish_rewriting.cpp:52-54), and the search main
// (runtime/main/search.cpp) never calls init_outputs (only the main interpreter does, main.ll:113),
// nor does any argument of the search interpreter set the file. So the search interpreter cannot
// report a stuck function call at all: the abort is a limit of the backend, not a verdict on the
// program. The line is that throw's own message, so the run's log names the site; it is read only
// inside runCrashed's report, so an allocation failure or a bare status is never this.
export const STUCK_FUNCTION_CALL = "Called finish_rewriting with no output file specified";
export function runStuckFunctionCall(r: RunReply): boolean {
  return runCrashed(r) && r.log.includes(STUCK_FUNCTION_CALL);
}

// The built interpreter's death on the start by a signal, read as its abort on the text
// (`aborted`, step 3): SIGABRT, SIGSEGV or SIGFPE (`timeout` exits 128 + the signal), under the
// adapter's fixed limits: the systemd scope's guard (no RLIMIT_AS; a kill at MemoryMax is SIGKILL,
// and memory.events has already failed the run) and the stack limit RUN_STACK_KIB (`stack`,
// recorded inside the guard just before the interpreter starts), and the log names no allocation
// failure. SIGFPE is the processor's arithmetic trap (an integer division by zero, or one whose
// quotient does not fit) raised in the interpreter's own code on this input; no resource limit
// raises it, so under the fixed limits it is the interpreter's on its input as an abort is (c4215:
// exit 136, recorded under the scope with the 1 GiB stack, its log only `timeout`'s line). A status
// alone under any other limits (the host's) is no fact of the text: that run gives no answer
// (exit 1).
export const RUN_SIGNALS: Record<number, string> = { 134: "SIGABRT", 136: "SIGFPE", 139: "SIGSEGV" };
export function runSignalled(r: RunReply): boolean {
  return r.exit in RUN_SIGNALS && r.guard === "systemd-scope" && r.stack === RUN_STACK_KIB && !r.log.includes("bad_alloc");
}

// ---------------------------------------------------------------------------------------------
// The matching step's refusals, by signature (step 2; a8's ruling, 2026-11-29, DECISIONS "LLVM
// wrap: named identities only; outside-fragment aborts are refusals by signature").
//
// llvm-kompile-matching, the backend's Scala step, reads a text only in the shapes its readers
// enumerate (Parser.scala's splitTop, splitFunction and getPatterns, Generator.scala's genPattern),
// and outside them it dies with an uncaught JVM exception, exit 1. Such a death is the backend's
// refusal of the text only where the text itself holds a construct outside those shapes. A site
// alone does not show that: Generator.scala:142 and Matrix.scala:754 also stop texts that a local
// matching-logic identity brings inside the shapes (c707-c712: a left side that step 0a's wrap put
// one \and too deep; c705, c706: \top in a left side; c24, c840: an \in-bound variable on the
// right), and a TextToKore ParseError also stops c95, whose \mu sits in an alias nothing applies.
// So a refusal needs both halves of a signature (MATCHING_REFUSALS):
//   - the site: the JVM's report in the matching step's log (process output): the exception's
//     class and the first stack frame in the backend's own code, each compared whole. The
//     exception's message is never read: it renders part of the text;
//   - the shape: a structural query over DEF as written (r.object: the binding's KORE JSON of it,
//     and the binding's attribute reader), never over the log. DEF as written, not the text run:
//     the construct must be the case's own, and no form step writes any of these shapes.
// A text that holds an arm's shape is outside the backend's fragment, so the refusal is faithful
// whichever of its sentences the abort stopped at. An abort that matches no arm stays no answer
// (exit 1), whatever its site; so does a matching step that exits other than 1.
// Each arm names its shape and the cases it was measured on (llvm-backend 0.1.140, kink's LLVM
// evidence run of 2026-11-29, triaged by lane e1 against the backend's source; the logs are
// llvm-direct.fixtures/matching-aborts.json).

// The binding's reader of one sentence's string attribute, beside Binding's functions.
export interface ShapeQueries {
  koreSentenceAttributeStringNative(sentence: string, key: string): string | null;
}
const SHAPE_REQUIRED = ["koreSentenceAttributeStringNative"] as const;

type Pattern = { tag: string; [k: string]: unknown };
type Sentence = { tag: string; pattern?: Pattern; attributes: Pattern[]; [k: string]: unknown };
type DefinitionJson = { definition: { modules: { name: string; sentences: Sentence[] }[] } };

// The direct subpatterns of a KORE JSON v1 pattern (as native/tools/where.ts reads them); a tag
// this does not know gives no answer rather than a shape read past it.
const ATOMS = new Set(["Top", "Bottom", "DV", "String", "EVar", "SVar"]);
function children(p: Pattern): Pattern[] {
  switch (p.tag) {
    case "App": return p.args as Pattern[];
    case "And": case "Or": return p.patterns as Pattern[];
    case "Not": case "Exists": case "Forall": case "Mu": case "Nu": case "Ceil": case "Floor": return [p.arg as Pattern];
    case "Next": return [p.dest as Pattern];
    case "Implies": case "Iff": case "Equals": case "In": return [p.first as Pattern, p.second as Pattern];
    case "Rewrites": return [p.source as Pattern, p.dest as Pattern];
    case "LeftAssoc": case "RightAssoc": return p.argss as Pattern[];
    default:
      if (ATOMS.has(p.tag)) return [];
      fail(1, `the matching step's refusal: DEF's JSON holds a pattern tag ${JSON.stringify(p.tag)} the shape reader does not know`);
  }
}
const holds = (p: Pattern, test: (q: Pattern) => boolean): boolean => test(p) || children(p).some((c) => holds(c, test));
const BINDERS = new Set(["Exists", "Forall", "Mu", "Nu"]);
// The variables a binder-free pattern names, each by its tag, name and sort.
function variables(p: Pattern, into = new Set<string>()): Set<string> {
  if (p.tag === "EVar" || p.tag === "SVar") into.add(JSON.stringify([p.tag, p.name, p.sort]));
  for (const c of children(p)) variables(c, into);
  return into;
}
// The conjuncts of a premise: its \and operands, nested \and flattened.
const conjuncts = (p: Pattern): Pattern[] => (p.tag === "And" ? (p.patterns as Pattern[]).flatMap(conjuncts) : [p]);

export type Shape = { sentences: Sentence[]; boolSorts: Set<string>; queries: ShapeQueries };
export function shapeOf(queries: ShapeQueries, object: ObjectDefinition): Shape {
  const json = JSON.parse(object.toJson()) as DefinitionJson;
  const sentences = json.definition.modules.flatMap((m) => m.sentences);
  const boolSorts = new Set(sentences.filter((s) => s.tag === "Sort" && queries.koreSentenceAttributeStringNative(JSON.stringify(s), "hook") === "BOOL.Bool").map((s) => s.name as string));
  return { sentences, boolSorts, queries };
}
const axiomPatterns = (d: Shape) => d.sentences.filter((s) => s.tag === "Axiom").map((s) => s.pattern as Pattern);
const rewrites = (d: Shape) => axiomPatterns(d).filter((p) => p.tag === "Rewrites");
// A function equation as kompile writes it: \implies(premise, \equals(f(..), result)); its premise.
const premises = (d: Shape) => axiomPatterns(d).filter((p) => p.tag === "Implies" && (p.second as Pattern).tag === "Equals").map((p) => p.first as Pattern);
// An \equals conjunct whose operands are of no sort hooked BOOL.Bool: no requires the backend reads
// (it reads a premise only as \equals(b, true) of a Bool term b).
const nonBoolEquals = (d: Shape, c: Pattern) => {
  const s = c.argSort as Pattern | undefined;
  return c.tag === "Equals" && !(s?.tag === "SortApp" && (s.args as unknown[]).length === 0 && d.boolSorts.has(s.name as string));
};

export type MatchingRefusal = { name: string; exception: string; frame: string; cases: readonly string[]; shape: (d: Shape) => boolean };
const MATCHING = "org.kframework.backend.llvm.matching.";
export const MATCHING_REFUSALS: readonly MatchingRefusal[] = [
  {
    // A left side holds, inside an argument, \and of two terms, each an application:
    // `e(d(X, _) #And d(_, b))`. genPattern reads \and only as an as-pattern \and(P, V) of a
    // variable V; making one term of the two needs their unification under the text's axioms.
    // Not c706's `c(\and(\top, a))`: \top is no application.
    name: "lhs-and-of-applications", exception: "scala.MatchError", frame: `${MATCHING}Generator$.genPattern$1(Generator.scala:142)`,
    cases: ["c450", "c451", "c452"],
    shape: (d) => rewrites(d).some((r) => {
      const inArgument = (p: Pattern, under: boolean): boolean =>
        (under && p.tag === "And" && (p.patterns as Pattern[]).every((q) => q.tag === "App"))
        || children(p).some((c) => inArgument(c, under || p.tag === "App"));
      return inArgument(r.source as Pattern, false);
    }),
  },
  {
    // A left side is \and of a term and \not of a set variable: `a /\ \not @X`. The only
    // re-encoding is @X := \bottom, a reading of the set variable, not a change of form. Not
    // c707-c712's \and(L, \equals(..)): no operand there is a \not.
    name: "lhs-and-negated-set-variable", exception: "scala.MatchError", frame: `${MATCHING}Generator$.genPattern$1(Generator.scala:142)`,
    cases: ["c652"],
    shape: (d) => rewrites(d).some((r) => {
      const s = r.source as Pattern;
      return s.tag === "And" && (s.patterns as Pattern[]).some((q) => q.tag === "Not" && (q.arg as Pattern).tag === "SVar");
    }),
  },
  {
    // An axiom holds \next or \nu, which the backend's KORE parser does not implement: it stops
    // before any attribute is read, so no skip mark helps. Not c95's \mu, which sits only in an
    // alias that no pattern applies (an alias body is not looked at here).
    name: "next-or-nu", exception: "com.runtimeverification.k.kore.parser.ParseError", frame: "com.runtimeverification.k.kore.parser.TextToKore.error(TextToKore.scala:852)",
    cases: ["t421", "c651"],
    shape: (d) => axiomPatterns(d).some((p) => holds(p, (q) => q.tag === "Next" || q.tag === "Nu")),
  },
  {
    // A function equation's premise has an \equals conjunct of non-Bool operands: `f(c) = b`
    // beside the \in conjuncts. There is no Bool term to stand for it in the requires slot. Not
    // c10's bare \in conjunct, which has no \equals.
    name: "equation-non-bool-premise", exception: "scala.MatchError", frame: `${MATCHING}Parser$.getPatterns(Parser.scala:264)`,
    cases: ["c27", "c28"],
    shape: (d) => premises(d).some((p) => conjuncts(p).some((c) => nonBoolEquals(d, c))),
  },
  {
    // A function equation's premise has an \equals conjunct of non-Bool operands, as above, that
    // names the variable an \in conjunct binds: `f(X0) = b where g(X0) = a`, X0 bound by \in(X0, Y).
    // The \in-bound variable alone is not this arm (c24 and c840 name it in the result, which an
    // as-pattern fixes): the non-Bool premise is.
    name: "equation-non-bool-premise-on-bound-variable", exception: "java.util.NoSuchElementException", frame: `${MATCHING}Matrix.$anonfun$getLeaf$17(Matrix.scala:773)`,
    cases: ["c18"],
    shape: (d) => premises(d).some((p) => {
      const cs = conjuncts(p);
      const bound = new Set(cs.filter((c) => c.tag === "In" && (c.first as Pattern).tag === "EVar").flatMap((c) => [...variables(c.first as Pattern)]));
      return cs.some((c) => nonBoolEquals(d, c) && !holds(c, (q) => BINDERS.has(q.tag)) && [...variables(c)].some((v) => bound.has(v)));
    }),
  },
  {
    // A rewrite, with no binder in it, whose right side names a variable its left side does not
    // (compared by name and sort): `a => b /\ @X`, `c => cap(Y)`. The backend binds a right side's
    // variables only from the left side's match, and a variable free on the right alone gets no
    // value from it: the rule steps to every element of the variable's sort. Not c24's or c840's
    // \in-bound variable in a function equation: those are no rewrites.
    name: "rewrite-right-only-variable", exception: "org.kframework.backend.llvm.matching.MatchingException", frame: `${MATCHING}Matrix.liftedTree1$1(Matrix.scala:754)`,
    cases: ["c403", "c93", "c94"],
    shape: (d) => rewrites(d).some((r) => {
      if (holds(r, (q) => BINDERS.has(q.tag))) return false;
      const left = variables(r.source as Pattern);
      return [...variables(r.dest as Pattern)].some((v) => !left.has(v));
    }),
  },
  {
    // An axiom whose priority attribute is the empty string: `priority{}("")`. The backend takes
    // only a numeral, and kk:t409 leaves the number of "" open, so no reading-free text exists.
    name: "priority-empty", exception: "java.lang.NumberFormatException", frame: `${MATCHING}Parser$.rulePriority(Parser.scala:161)`,
    cases: ["c36"],
    shape: (d) => d.sentences.some((s) => s.tag === "Axiom" && d.queries.koreSentenceAttributeStringNative(JSON.stringify(s), "priority") === ""),
  },
  {
    // A rewrite at a sort variable: `axiom{X} \rewrites{X}(V:X, V:X)`. The backend reads a rule's
    // sort as a sort application; the only re-encoding is an instance at every sort of the
    // signature, a semantic expansion, not a change of form.
    name: "rewrite-at-sort-variable", exception: "java.lang.ClassCastException", frame: `${MATCHING}Parser$SymLib.sortAtt(Parser.scala:136)`,
    cases: ["c680"],
    shape: (d) => rewrites(d).some((r) => (r.sort as Pattern).tag === "SortVar"),
  },
];

// The matching step's abort site in its log: the class of the exception the JVM reports uncaught
// in thread main, and the first `at` frame in the backend's own code (its matching package, or the
// KORE parser it calls). Null where the log holds no such report.
export type AbortSite = { exception: string; frame: string };
const BACKEND_CODE = [MATCHING, "com.runtimeverification.k.kore."];
const UNCAUGHT = 'Exception in thread "main" ';
export function matchingAbortSite(log: string): AbortSite | null {
  const lines = log.split("\n");
  const head = lines.find((l) => l.startsWith(UNCAUGHT));
  if (head === undefined) return null;
  const exception = /^[\w.$]+/.exec(head.slice(UNCAUGHT.length))?.[0];
  const frame = lines.map((l) => /^\tat (\S+)$/.exec(l)?.[1]).find((f) => f !== undefined && BACKEND_CODE.some((p) => f.startsWith(p)));
  return exception && frame ? { exception, frame } : null;
}

// The arm whose signature a failed build has, or null: llvm-kompile-matching exited 1, its log's
// abort site is the arm's, and DEF as written holds the arm's shape.
export function matchingRefused(queries: ShapeQueries, object: ObjectDefinition, b: BuildReply): MatchingRefusal | null {
  if (b.built || b.matching.exit !== 1) return null;
  const site = matchingAbortSite(b.matching.log);
  if (site === null) return null;
  const at = MATCHING_REFUSALS.filter((a) => a.exception === site.exception && a.frame === site.frame);
  if (at.length === 0) return null;
  const shape = shapeOf(queries, object);
  return at.find((a) => a.shape(shape)) ?? null;
}

export interface Run {
  binding: Binding & ShapeQueries;
  object: ObjectDefinition; // DEF read by the binding
  module: string;
  pgm: string;
  koreK: () => KoreKDefinition;
  backend: Backend;
  form: Form;
  // The end's Floats as respelled, the binding's refusal to respell (null where none), the raw end.
  floats?: (f: FloatSpelled[], refused: string | null, rawEnd: string) => void;
}

// PGM's sort in MODULE; requestRefusal has found that it reads there.
function sortAgainst(r: Run, json: string): unknown {
  const reading = JSON.parse(r.object.patternViolation(r.module, json)) as { sort: unknown; violation: unknown };
  if (reading.violation !== null) fail(1, `PGM does not read against module ${r.module} after requestRefusal found it did`);
  return reading.sort;
}

export async function runLeg(r: Run): Promise<Answer> {
  return recordForm(await runOnForm(r), r.form);
}

async function runOnForm(r: Run): Promise<Answer> {
  // The request (respond has already asked it; runLeg may be given any request).
  const refused = requestRefusal(r.binding, r.object, r.module, r.pgm);
  if (refused) return refused;
  // Step 1: PGM.
  let init: { text: string; json: string };
  try {
    init = r.binding.parseKoreNative(r.pgm);
  } catch (e) {
    fail(2, `the request's PGM is no KORE pattern: ${message(e)}`);
  }
  const pgmSort = sortAgainst(r, init.json);
  if (pgmSort === null || pgmSort === undefined) fail(1, "PGM has no sort the binding can know");
  const sort = JSON.stringify(pgmSort);

  // Step 2: codegen; acceptance is codegen's, never the matching step's exit status.
  const built = await r.backend.build();
  if (!built.built) {
    const logs = `llvm-kompile-matching exited ${built.matching.exit}${built.matching.log ? `: ${built.matching.log}` : ""}; llvm-kompile exited ${built.codegen.exit}: ${built.codegen.log}`;
    if (codegenRefused(built)) return couldNotApply(`${BACKEND_REFUSED} llvm-kompile: ${logs}`, HYPOTHESIS);
    if (codegenSignalled(built)) {
      // The C++ runtime's report of an uncaught exception names the failure and no host fact, so
      // it is kept (as runCrashed's reason keeps it); a bare signal's log holds only the wrapper's
      // line, which depends on the host's core settings, so it is left out.
      const report = RUNTIME_CRASHES.some((s) => built.codegen.log.includes(s)) ? `: ${built.codegen.log.slice(-4000)}` : "";
      return couldNotApply(`${ABORTED} llvm-kompile died on the text by ${CODEGEN_DEATHS[built.codegen.exit].signal} (exit ${built.codegen.exit}) after the matching step exited 0${report}`, HYPOTHESIS);
    }
    const arm = matchingRefused(r.binding, r.object, built);
    if (arm !== null) return couldNotApply(`${BACKEND_REFUSED} llvm-kompile-matching, signature ${arm.name} (${arm.exception} at ${arm.frame}): ${logs}`, HYPOTHESIS);
    fail(1, `codegen failed with no known refusal: ${logs}`);
  }

  // Step 3: the search from the start, no bound.
  const ran = await r.backend.run(r.binding.printKoreNative(init.json));
  if (runStuckFunctionCall(ran)) {
    return couldNotApply(
      `${BACKEND_INTERNAL_ERROR} stuck function call in search mode cannot be reported: a limit of the LLVM backend, not a verdict on the program. ` +
        `A function call with no applicable equation goes to abort_when_stuck (lib/codegen/Decision.cpp:853-902), whose finish_rewriting ` +
        `(runtime/util/finish_rewriting.cpp:52-54) throws where no output file is set, and the search interpreter never calls init_outputs. ` +
        `The search interpreter exited ${ran.exit}: ${ran.log.slice(-4000)}`,
      [...HYPOTHESIS, START_READING],
    );
  }
  if (runCrashed(ran)) return couldNotApply(`${ABORTED} the search interpreter exited ${ran.exit} on an uncaught exception: ${ran.log.slice(-4000)}`, [...HYPOTHESIS, START_READING]);
  if (runSignalled(ran)) {
    return couldNotApply(
      `${ABORTED} the search interpreter, built by codegen, died on the start by ${RUN_SIGNALS[ran.exit]} (exit ${ran.exit}), with a stack limit of 1 GiB and no memory bound reached`,
      [...HYPOTHESIS, START_READING],
    );
  }
  if (ran.exit !== 0 || ran.output === null) fail(1, `the search interpreter exited ${ran.exit}: ${ran.log.slice(-4000)}`);

  // Step 4: the end, through the binding, each Float in kore.k's spelling, then done(..). Where the
  // binding refuses to respell a Float (above range or unreadable), the end is read by the plain
  // reader, that Float kept as the backend wrote it, and the refusal goes to the evidence line.
  // Where the plain reader refuses too, an end that is a KORE pattern is one the binding cannot
  // write as kore.k's answer (adapter-refused, its reason); an end that is none gives no answer.
  let end: { finals: string[]; floats: FloatSpelled[] };
  let spellingRefused: string | null = null;
  try {
    end = JSON.parse(r.binding.normalizeLlvmEndKoreSpellingNative(r.form.text, ran.output, sort));
  } catch (e) {
    spellingRefused = message(e);
    try {
      end = JSON.parse(r.binding.normalizeLlvmEndNative(r.form.text, ran.output, sort));
    } catch (e2) {
      try {
        r.binding.parseKoreNative(ran.output);
      } catch (e3) {
        fail(1, `the interpreter's end does not read: ${message(e2)}`);
      }
      return couldNotApply(`${ADAPTER_REFUSED} the interpreter's end cannot be written as kore.k's answer: ${message(e2)}`, [...HYPOTHESIS, START_READING]);
    }
  }
  r.floats?.(end.floats, spellingRefused, ran.output);
  if (end.finals.length === 0) fail(1, "the search with no bound ended with no final");
  try {
    const done = doneAnswer(r.binding, r.koreK(), r.object, { module: r.module, sort, start: init.json }, end.finals.map((json) => ({ json })));
    return {
      end: "final", cells: { answer: done.text }, readings: [...HYPOTHESIS, START_READING],
      metrics: { "llvm-floats-canonicalised": end.floats.length }, assumes: [...ASSUMES],
    };
  } catch (e) {
    if (!(e instanceof FinalUnread)) throw e;
    // A final of a text the binding finds invalid: the backend ran a text the binding refuses.
    const violation = r.object.validity();
    if (violation !== null) return couldNotApply(`${ADAPTER_REFUSED} DEF is no valid KORE text (${violation}), and ${e.message}`, [...HYPOTHESIS, START_READING]);
    fail(1, e.message);
  }
}

// ---------------------------------------------------------------------------------------------
// The backend: the live one (llvm-direct-run.mts) builds and runs; a recorded one replays a
// transcript; a memoized one states each call to kink, which answers it from its record or has it
// made live.

// Under kink's memoized calls (calls.mts): `build` and `run` are one session, started from DEF as
// built (the sha256 of the text written for llvm-kompile, which stands for those bytes) under this
// host's limits (llvm-direct-run.mts limits(): `guard`, the memory guard, and `stack`, the stack
// limit the interpreter will have; runSignalled reads both from the run's reply, and both vary with
// the host, so a record made under one guard or stack is never served under another; the build,
// in the same session, is keyed by them too): the run uses what the build left in the scratch directory, so a run made live after a recorded build
// first builds again (the session's replay), and kink checks the rebuilt reply against the
// record. Its requests are `build` (the matching step and codegen, at the run side's heuristic and
// threshold) and then `run`, with the start. The live backend is made at the first call kink has
// made (`start`, which finds the tools then): a host with every call recorded needs no LLVM tool.
export class MemoBackend implements Backend {
  private live?: LiveBackend;
  constructor(private calls: Calls, private start: () => LiveBackend, private definitionSha256: string, private syntaxSha256: string, private limits: Limits) {}
  private backend(): LiveBackend {
    return (this.live ??= this.start());
  }
  private session(): string {
    return JSON.stringify({ backend: "llvm", definition_sha256: this.definitionSha256, syntax_sha256: this.syntaxSha256, guard: this.limits.guard, stack: this.limits.stack });
  }
  build() {
    return this.calls.call(this.session(), JSON.stringify({ call: "build" }), () => this.backend().build());
  }
  run(startKore: string) {
    return this.calls.call(this.session(), JSON.stringify({ call: "run", start: startKore }), () => this.backend().run(startKore));
  }
}

// Records every reply of a backend, in order, for the fixtures.
export type Transcript = { call: "build" | "run"; reply: BuildReply | RunReply }[];
export class RecordingBackend implements Backend {
  readonly transcript: Transcript = [];
  constructor(private inner: Backend) {}
  async build() {
    const reply = await this.inner.build();
    this.transcript.push({ call: "build", reply });
    return reply;
  }
  async run(startKore: string) {
    const reply = await this.inner.run(startKore);
    this.transcript.push({ call: "run", reply });
    return reply;
  }
}

// Replays a transcript: each call takes the next reply of its kind.
export class ReplayBackend implements Backend {
  private at = 0;
  constructor(private transcript: Transcript) {}
  private next(call: "build" | "run") {
    const entry = this.transcript[this.at++];
    if (!entry || entry.call !== call) throw new Error(`the transcript has no ${call} at ${this.at - 1}`);
    return entry.reply;
  }
  async build() {
    return this.next("build") as BuildReply;
  }
  async run(_startKore: string) {
    return this.next("run") as RunReply;
  }
}

// ---------------------------------------------------------------------------------------------
// The request.

// The request's inputs, and its `calls` where the leg's are memoized (calls.mts).
function readRequest(stdin: string): { inputs: Map<string, string>; calls: { misses: string } | null } {
  let request: { protocol?: unknown; inputs?: Record<string, { $text?: unknown }>; calls?: { protocol?: unknown; misses?: unknown } };
  try {
    request = JSON.parse(stdin);
  } catch (e) {
    fail(2, `the request is no JSON: ${e}`);
  }
  let calls: { misses: string } | null;
  try {
    calls = callsOf(request);
  } catch (e) {
    fail(2, e instanceof Error ? e.message : String(e));
  }
  if (request.protocol !== PROTOCOL) fail(2, `the request's protocol is ${JSON.stringify(request.protocol)}`);
  const inputs = new Map<string, string>();
  for (const name of VARIABLES) {
    const text = request.inputs?.[name]?.$text;
    if (typeof text !== "string") fail(2, `the request has no text input ${name}`);
    inputs.set(name, text);
  }
  return { inputs, calls };
}

// krust's kcompile of kore.k opened by the binding: the one thing a process shares between the rows
// it answers (serve.mts). The opened definition is a function of its directory (its parser and
// its other parts are built on first use and never change), and every row asks it only to read a
// final at KorePattern (finals-answer.mts, parseProgram); an open that throws is not kept, so the
// next row opens again, as a one-shot run does.
let opened: { binding: object; krust: string; koreK: KoreKDefinition } | undefined;
function openKoreK(binding: { openRunnableDefinitionNative(directory: string): KoreKDefinition }, krust: string): KoreKDefinition {
  if (opened?.binding !== binding || opened.krust !== krust) opened = { binding, krust, koreK: binding.openRunnableDefinitionNative(krust) };
  return opened.koreK;
}

async function respond(stdin: string, lines: Lines): Promise<Answer> {
  const { inputs, calls } = readRequest(stdin);
  const defText = inputs.get("DEF")!;
  let object: ObjectDefinition;
  let binding: Binding & ShapeQueries;
  let found: Tools | undefined;
  let form: Form;
  try {
    const bindingPath = process.env.LLVM_DIRECT_BINDING;
    const krust = process.env.KORE_K_KRUST_DEFINITION;
    if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("LLVM_DIRECT_BINDING does not name the binding's .node file");
    if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
    binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding & ShapeQueries;
    for (const f of [...REQUIRED, ...SHAPE_REQUIRED]) {
      if (typeof (binding as unknown as Record<string, unknown>)[f] !== "function") throw new Unavailable(`the binding ${bindingPath} has no ${f}`);
    }
    try {
      object = binding.parseKoreDefinitionNative(defText);
    } catch (e) {
      return couldNotApply(`${ADAPTER_REFUSED} DEF does not read as a KORE definition: ${message(e)}`, []);
    }
    const pgm = inputs.get("PGM")!;
    const refused = requestRefusal(binding, object, inputs.get("MODULE")!, pgm);
    if (refused) return refused;
    // PGM, which reads (requestRefusal), is given to the alias step.
    const rewritten = formRewrites(binding, defText, [pgm]);
    if ("end" in rewritten) return rewritten;
    form = rewritten;
    // Under memoized calls the tools are found at the first call made live (MemoBackend).
    if (!calls) found = tools();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  let syntax: string;
  try {
    syntax = printerSyntax(binding, form.text);
  } catch (e) {
    return couldNotApply(`${ADAPTER_REFUSED} the printer's syntaxDefinition.kore could not be written from the text built: ${message(e)}`, HYPOTHESIS);
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "llvm-direct-"));
  fs.writeFileSync(path.join(dir, "definition.kore"), form.text);
  fs.writeFileSync(path.join(dir, "syntaxDefinition.kore"), syntax);
  const start = () => new LiveBackend(found ?? tools(), dir);
  const used = calls ? new MemoBackend(new Calls(lines), start, sha256(Buffer.from(form.text, "utf8")), sha256(Buffer.from(syntax, "utf8")), limits()) : start();
  const backend = process.env.LLVM_DIRECT_RECORD ? new RecordingBackend(used) : used;
  let stopped = false;
  let answer: Answer | undefined;
  let floats: unknown = null;
  let spellingRefused: string | null = null;
  let rawEnd: string | null = null;
  try {
    answer = await runLeg({
      binding, object, module: inputs.get("MODULE")!, pgm: inputs.get("PGM")!, backend, form,
      koreK: () => openKoreK(binding, process.env.KORE_K_KRUST_DEFINITION!),
      floats: (f, refused, raw) => ((floats = f), (spellingRefused = refused), (rawEnd = raw)),
    });
    return answer;
  } catch (e) {
    stopped = e instanceof Stopped;
    throw e;
  } finally {
    if (backend instanceof RecordingBackend) fs.writeFileSync(process.env.LLVM_DIRECT_RECORD!, JSON.stringify(backend.transcript, null, 1) + "\n");
    const evidence = process.env.LLVM_DIRECT_EVIDENCE;
    // A run kink stopped (calls.mts) has no end to give evidence of.
    if (evidence && !stopped) {
      const line = {
        definition_sha256: sha256(Buffer.from(defText, "utf8")), module: inputs.get("MODULE"),
        run_definition_sha256: sha256(Buffer.from(form.text, "utf8")),
        form: { identities: form.identities, domain_values: form.domainValues, sides: form.sides, prelude: form.prelude, aligned: form.aligned, skipped: form.skipped, unmarked: form.unmarked },
        floats, float_spelling_refused: spellingRefused, raw_end: rawEnd, guard: guardUsed(), end: answer?.end ?? "failed",
      };
      fs.appendFileSync(evidence, JSON.stringify(line) + "\n");
    }
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

// One row: the request line kink writes, then, under memoized calls, the conversation on `lines`;
// what the run prints after its call lines and exits with. A throw that is neither a Failure nor a
// stop of kink's is a defect, and is not caught. Where kink stops the run (Stopped), the backends
// are closed and the run gives no answer, which kink does not read.
export async function answerRow(request: string, lines: Lines): Promise<Row> {
  try {
    return { status: 0, stdout: JSON.stringify(await respond(request, lines)) + "\n", stderr: "" };
  } catch (e) {
    if (e instanceof Stopped) return { status: 0, stdout: "", stderr: `llvm-direct: stopped: ${e.message}\n` };
    if (!(e instanceof Failure)) throw e;
    return { status: e.code, stdout: "", stderr: `llvm-direct: ${e.message}\n` };
  }
}

// The request is read from stdin by one line reader for the whole run: under memoized calls kink
// answers each call on the same stdin (calls.mts). `--serve` (serve.mts): many rows, each one stdin
// line and its conversation, answered as a one-shot run answers it.
if (import.meta.main) {
  if (process.argv[2] === SERVE_FLAG) {
    const warm = () => {
      const binding = createRequire(import.meta.url)(path.resolve(process.env.LLVM_DIRECT_BINDING!)) as Binding & ShapeQueries;
      openKoreK(binding, process.env.KORE_K_KRUST_DEFINITION!);
    };
    await serve("llvm-direct", warm, answerRow);
  } else {
    const lines = new Lines();
    try {
      const row = await answerRow(await requestText(lines), lines);
      process.stdout.write(row.stdout);
      process.stderr.write(row.stderr);
      if (row.status !== 0) process.exitCode = row.status;
    } finally {
      lines.close();
    }
  }
}
