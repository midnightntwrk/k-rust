// krust-direct: the leg "krust, run directly" of the native flow (GOAL-DAG L3): a native case's
// KORE text read by krust's own KORE parser and backend, with no kore.k in between, and its answer
// written in kore.k's vocabulary so that kink compares it with every other leg.
//
//   bun adapters/krust-direct.mts MODE [DEPTH]   (kink runs it in native/, one request on stdin)
//
// MODE is krust's reading mode, `default` or `strict`, the first argument, which the FLOW.toml row
// states in its `command` (kink's manifest has no key for it; where an answer is cached, kink keys
// it by the command too, so the two modes' answers are never confused). DEPTH, the optional
// second argument, is the search's step bound (below), a positive integer of at most 2^32 - 1
// (the binding's u32), 100000 when absent; it is an argument rather than an environment variable
// for the same reason: the command keys a cached answer, so answers under two bounds are never
// confused. In `default` mode a
// step at a decided open point (a registry parameter with a default or a policy) takes the
// decided reading and records it; at an undecided one it stops as strict mode stops everywhere.
// No argument, another word, a DEPTH that is no such integer, or a third argument is a malformed
// command: exit 2, with no answer.
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF (the KORE text), PGM
// (the start pattern), MODULE (the name of the module whose theory is read) and READINGS (the
// hypotheses the end is asked under, kore.k section 14), each `{"$text": ..}`. The adapter hands
// the first three texts to the binding's krustDirectAnswerNative
// (crates/k-rust-napi/src/direct_answer.rs, over k_rust::direct_answer): krust parses the text,
// checks its validity, loads the module, and runs a `final` search in MODE from the start, bounded
// at DEPTH steps of a path and BREADTH states of its frontier, with the backend's default solver
// budget (Z3 resource units, never the clock): every budget is counted in steps or states, so a
// run that spends one answers `exhausted` the same way on every host.
// Every refusal of krust's is answered by k-rust's refusal-reason table (k_rust::direct_answer,
// `Reason`), never here:
//   finals F1..Fn        {"end": "final", "cells": {"answer": done(SetItem(F1) .. SetItem(Fn))}},
//                        the finals read into kore.k's grammar by finals-answer.mts;
//   refused(Id)          {"end": "rejected", "refused": {"end": "answerRefused", "reason": Id}},
//                        Id the catalogue entry that rules the text invalid;
//   unsupported(T)       {"end": "rejected", "refused": {"end": "answerUnsupported", "reason": T}},
//                        T a ticket: a refusal of krust's that no entry rules, a stop at an
//                        open point MODE takes no reading of (krust answers no open(S) yet), or
//                        a mark the run carries;
//   exhausted            {"end": "exhausted", "reason": ..}, krust's depth or breadth budget spent;
//   nomodel(Id)          {"end": "final", "cells": {"answer": nomodel(Id)}}, the theory has no
//                        model (decided before any search), Id the entry that rules it; the cell
//                        built by the binding (kastApplyNative over the reason's KAST, printKastNative).
// A request krust cannot be given (below, "Hypotheses") is answered by the adapter, not by krust:
//   could-not-apply      {"end": "could-not-apply", "reason": "adapter-refused: ..",
//                        "class": "adapter-refused", "readings": []}.
// A refused or unsupported answer carries krust's diagnostic as `message`, which kink never
// compares. Each reason is the K String token the binding builds, as K text.
//
// Readings (kink-implementation/6; k-rust-a8's ruling: every answer carries `readings`, beside
// `end`, `cells` and `refused`, never inside the answer cell): the full ids
// (`kk:t<n>-<name>#<reading>`) of the readings of open parameters the run used, sorted, each once,
// as krust's record gives them (k_rust::direct_answer::reading_ids). A strict run uses none (the
// binding refuses a strict record that lists one), so its list is empty; a default run lists the
// decided readings it took. `unavailable`, where nothing ran, states `[]`. A record from the
// binding without the list is refused (exit 1).
//
// Hypotheses (READINGS): the request's READINGS, read by the binding (parseKoreNative) as
// `readings{}(S1, .., Sn)`, each Si a KORE string literal whose value is one reading id; any other
// form, or an id named twice, is a malformed request (exit 2), read before any run. `readings{}()`
// asks the end under no hypothesis, which the run above answers. A request naming hypotheses asks
// the end under exactly those readings, and krust has no input that takes a named reading: its
// reading modes, `default` and `strict` (the binding's readingMode, k_rust::backend::ReadingModeArg),
// read every open point by the registry or by none, never by a reading the request names. An end
// krust gives in either mode is an end under the readings it took, which the request did not
// choose, so it is no answer to the request. Nor can the record show that a run happened to take
// the request's readings: on c75-dd-t03-applied-blocks the default run lists no reading although
// its step is at kk:t03-applied-rule-blocks's point (2026-11-29, binding 0f1e262260), so the record
// does not attest which reading a run took there. Such a request is answered could-not-apply,
// `class` adapter-refused, before krust runs, listing `readings: []` (none was taken); its reason
// names the hypotheses and is a function of the request alone.
//
// Picks (kink-flow README, "The protocol": an answer's optional `picks`): at a registry row whose
// choice gives `rest` the definition names no value, so a default run that steps there takes a
// value of krust's own; krust's record lists each such pick as `{row, pick}` (the registry row and
// the name of the reading taken; k_rust::direct_answer::picks), distinct, beside `readings`. The
// answer states them as `picks`, each entry `{row, pick}` and nothing else, in the record's order,
// and leaves the member out where the record lists none, which the protocol reads as `[]`: an
// answer whose run picked nothing keeps the form it had before the member existed. A record
// without `picks`, or with an entry that is not such a pair of nonblank strings or repeats one, is
// refused (exit 1): a binding that does not report picks would make an answer that hides them.
//
// A request of another protocol, /5 among them, is refused as reference-k-kore-k.mts refuses one:
// exit 2, naming the protocol, with no answer. A /5 answer has no `readings`, so none is given.
//
// A run that gives no answer (a stop of the host, a defect of krust, a final kore.k's grammar does
// not read) exits 1 with its reason on stderr, which kink reports as a failed run; a malformed
// request exits 2. A final of krust's that does not read against MODULE (the binding's
// patternViolation) is such a defect: exit 1, naming the final's index and its violation.
//
// Not set up on this host, answered {"end": "unavailable"}: KRUST_DIRECT_BINDING (the binding's
// k-rust.linux-x64-gnu.node) or KORE_K_KRUST_DEFINITION (`krust kcompile kore.k --main-module
// KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`) unset or unreadable, or a binding without
// krustDirectAnswerNative. The binding's build is not checked here: the FLOW.toml row's identity
// names KRUST_DIRECT_BINDING in `env`, so kink digests the file it names before the leg runs and
// keys the leg's answers by those bytes (krust-direct.pin only describes the build). The variable
// is this leg's own, not the KORE_K_BINDING the other legs read (reference-k-direct among them):
// each leg's identity digests the file its variable names, so a binding rebuilt for one leg asks
// that leg's answers again and leaves the other legs' answers as they are.
//
// No KORE or K is read, composed or compared here as text: the binding reads, builds and prints
// every term, and the adapter routes its answers.

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { doneAnswer, type FinalsBinding, type KoreKDefinition, type ObjectDefinition } from "./finals-answer.mts";

// krust's own budget: the default step bound (the command's DEPTH overrides it), the same number
// as FLOW.toml's [budget] max_depth for kore.k's run, and the states of the search's frontier.
const DEFAULT_DEPTH = 100000;
const MAX_DEPTH = 0xffffffff;
const BREADTH = 1000;
const PROTOCOL = "kink-implementation/6";
const VARIABLES = ["DEF", "PGM", "MODULE", "READINGS"] as const;
const READINGS_SYMBOL = "readings"; // the head of READINGS's pattern (kore.k section 14)
// The prefix of a could-not-apply reason this adapter writes, and its word, the answer's `class`
// (kink's could-not-apply class): the adapter's own refusal of the request, before krust runs.
const ADAPTER_REFUSED = "adapter-refused:";
const ADAPTER_REFUSED_CLASS = "adapter-refused";
// The label of kore.k's answer of a theory with no model (kore.k, `syntax Answer ::= nomodel(String)`).
const NOMODEL = "nomodel";
const MODES = ["default", "strict"] as const;
type Mode = (typeof MODES)[number];

interface Binding extends FinalsBinding {
  krustDirectAnswerNative?(
    definitionKore: string,
    moduleName: string,
    startKore: string,
    maxDepth: number,
    maxBreadth: number,
    readingMode?: string,
  ): string;
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  parseKoreDefinitionNative(source: string): ObjectDefinition & {
    patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  };
}

// k_rust::direct_answer::RecordDocument.
type Reason = { value: string; kast: string; text: string };
type Pick = { row: string; pick: string };
type Answer = { readings: string[]; picks?: Pick[] } & (
  | { answer: "finals"; finals: string[] }
  | { answer: "refused" | "unsupported" | "nomodel"; reason: Reason; cause: string }
  | { answer: "exhausted"; cause: string }
);

class Unavailable extends Error {}
class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}

function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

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

// The ids of READINGS (header, "Hypotheses"): its pattern read by the binding, each argument a
// KORE string literal, sorted; any other form, or an id named twice, is a malformed request.
function hypotheses(binding: Binding, text: string): string[] {
  let term: { tag?: unknown; name?: unknown; sorts?: unknown; args?: unknown };
  try {
    term = JSON.parse(binding.parseKoreNative(text).json).term;
  } catch (e) {
    fail(2, `the request's READINGS is no KORE pattern: ${e}`);
  }
  const args = term.args;
  if (term.tag !== "App" || term.name !== READINGS_SYMBOL || !Array.isArray(term.sorts) || term.sorts.length !== 0 || !Array.isArray(args)) {
    fail(2, `the request's READINGS is not ${READINGS_SYMBOL}{}(..)`);
  }
  const ids = args.map((arg: { tag?: unknown; value?: unknown }, i: number) => {
    if (arg?.tag !== "String" || typeof arg.value !== "string") fail(2, `the request's READINGS argument ${i} is no string literal`);
    return arg.value;
  });
  if (new Set(ids).size !== ids.length) fail(2, "the request's READINGS names a hypothesis twice");
  return ids.sort();
}

function setup(): { binding: Binding; krust: string } {
  const bindingPath = process.env.KRUST_DIRECT_BINDING;
  const krust = process.env.KORE_K_KRUST_DEFINITION;
  if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("KRUST_DIRECT_BINDING does not name the binding's .node file");
  if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) {
    throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
  }
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  if (typeof binding.krustDirectAnswerNative !== "function") {
    throw new Unavailable(`the binding ${bindingPath} has no krustDirectAnswerNative`);
  }
  return { binding, krust };
}

function readArguments(args: string[]): { mode: Mode; depth: number } {
  if (args.length < 1 || args.length > 2 || !(MODES as readonly string[]).includes(args[0])) {
    fail(2, `the command names no reading mode: give ${MODES.join(" or ")}, then optionally DEPTH, not ${JSON.stringify(args)}`);
  }
  let depth = DEFAULT_DEPTH;
  if (args.length === 2) {
    depth = /^[1-9][0-9]*$/.test(args[1]) ? Number(args[1]) : NaN;
    if (!(depth <= MAX_DEPTH)) fail(2, `the command's DEPTH ${JSON.stringify(args[1])} is no positive integer of at most ${MAX_DEPTH}`);
  }
  return { mode: args[0] as Mode, depth };
}

function respond(mode: Mode, depth: number, stdin: string): unknown {
  const inputs = readRequest(stdin);
  let s: { binding: Binding; krust: string };
  try {
    s = setup();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  const requested = hypotheses(s.binding, inputs.get("READINGS")!);
  if (requested.length > 0) {
    return {
      end: "could-not-apply",
      reason: `${ADAPTER_REFUSED} the request asks the end under the hypotheses ${requested.join(", ")}, and krust takes no named reading (its reading modes are default and strict)`,
      class: ADAPTER_REFUSED_CLASS,
      readings: [],
    };
  }
  let answer: Answer;
  try {
    const json = s.binding.krustDirectAnswerNative!(inputs.get("DEF")!, inputs.get("MODULE")!, inputs.get("PGM")!, depth, BREADTH, mode);
    answer = JSON.parse(json) as Answer;
  } catch (e) {
    fail(1, `krust gives no answer: ${e instanceof Error ? e.message : e}`);
  }
  if (!Array.isArray(answer.readings) || !answer.readings.every((id) => typeof id === "string")) {
    fail(1, "krust's record states no readings list");
  }
  const readings = answer.readings;
  if (!Array.isArray(answer.picks)) fail(1, "krust's record states no picks list");
  const seen = new Set<string>();
  const picks = answer.picks.map((entry, index) => {
    const { row, pick } = (entry ?? {}) as Partial<Pick>;
    if (typeof row !== "string" || row.trim() === "" || typeof pick !== "string" || pick.trim() === "") {
      fail(1, `krust's record's picks[${index}] is no {row, pick} of nonblank strings`);
    }
    const key = JSON.stringify([row, pick]);
    if (seen.has(key)) fail(1, `krust's record lists the pick ${pick} at ${row} twice`);
    seen.add(key);
    return { row, pick };
  });
  // The members every answer ends with: `readings`, and `picks` where the run picked any.
  const rests = picks.length > 0 ? { readings, picks } : { readings };
  if ((answer.answer === "refused" || answer.answer === "unsupported" || answer.answer === "nomodel") && typeof answer.reason?.text !== "string") {
    fail(1, `krust's ${answer.answer} record names no reason`);
  }
  if (answer.answer === "nomodel" && typeof answer.reason.kast !== "string") {
    fail(1, `krust's ${answer.answer} record names no reason`);
  }
  switch (answer.answer) {
    case "finals": {
      const koreK = s.binding.openRunnableDefinitionNative(s.krust);
      let done;
      try {
        const object = s.binding.parseKoreDefinitionNative(inputs.get("DEF")!);
        // Each final krust gives must read against MODULE (kore-syntax.md's pattern conditions):
        // one that does not is a defect of krust's, no final of the text.
        answer.finals.forEach((json, index) => {
          const reading = JSON.parse(object.patternViolation(inputs.get("MODULE")!, json)) as { violation: unknown };
          if (reading.violation !== null) {
            throw new Error(`krust's final ${index} does not read against module ${inputs.get("MODULE")} of DEF: ${JSON.stringify(reading.violation)}`);
          }
        });
        // The end's sort is the start's (finals-answer.mts, `end`), which also reads each final
        // at that sort before the end's normal form.
        const start = JSON.parse(object.patternViolation(inputs.get("MODULE")!, s.binding.parseKoreNative(inputs.get("PGM")!).json)) as { sort: unknown; violation: unknown };
        if (start.violation !== null || start.sort === null) {
          throw new Error(`the start does not read against module ${inputs.get("MODULE")} of DEF: ${JSON.stringify(start.violation)}`);
        }
        const end = { module: inputs.get("MODULE")!, sort: JSON.stringify(start.sort) };
        done = doneAnswer(s.binding, koreK, object, end, answer.finals.map((json) => ({ json })));
      } catch (e) {
        fail(1, e instanceof Error ? e.message : String(e));
      }
      return { end: "final", cells: { answer: done.text }, ...rests };
    }
    case "refused":
      return { end: "rejected", message: answer.cause, refused: { end: "answerRefused", reason: answer.reason.text }, ...rests };
    case "unsupported":
      return { end: "rejected", message: answer.cause, refused: { end: "answerUnsupported", reason: answer.reason.text }, ...rests };
    case "exhausted":
      return { end: "exhausted", reason: answer.cause, ...rests };
    case "nomodel": {
      // kore.k's answer nomodel(Id), built and printed by the binding from the reason's K String.
      const kast = s.binding.kastApplyNative(NOMODEL, [answer.reason.kast]);
      return { end: "final", cells: { answer: s.binding.printKastNative(kast) }, ...rests };
    }
    default:
      fail(1, `krust's record has an answer of no known kind: ${JSON.stringify((answer as { answer?: unknown }).answer)}`);
  }
}

try {
  const { mode, depth } = readArguments(process.argv.slice(2));
  process.stdout.write(JSON.stringify(respond(mode, depth, fs.readFileSync(0, "utf8"))) + "\n");
} catch (e) {
  if (!(e instanceof Failure)) throw e;
  process.stderr.write(`krust-direct: ${e.message}\n`);
  process.exitCode = e.code;
}
