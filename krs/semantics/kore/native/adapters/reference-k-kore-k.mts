// reference-k-kore-k: the reference leg of the native kore.k (FLOW.toml, `[[implementation]]`
// `reference-k-kore-k`): kore.k kompiled by reference K, the Java frontend on the Haskell backend
// (reference-k.pin), run on a program's four inputs, and its answer cell read back through the
// k-rust napi binding.
//
//   bun adapters/reference-k-kore-k.mts      (kink runs it in native/, one request on stdin)
//
// kink-implementation/6, `given = "inputs"`: the request's `inputs` are DEF (a KoreDefinition),
// PGM (a KorePattern), MODULE (a KoreId) and READINGS (a KorePattern, the hypotheses, kore.k
// section 14), each `{"$text": ..}`. The adapter writes them to files of a temporary directory and
// runs reference
//   krun -d <kompiled> --output kore --depth 100000 -cNAME=<text> -pNAME=<GLR parser of its sort>
// for each of the four; PGM and READINGS share the KorePattern parser, linked once. A value whose
// `-cNAME=` argument would pass Linux's single-argument bound
// (MAX_ARG_STRLEN, 128 KiB) goes by path instead: `-cNAME=<file>` with `-pNAME=` a wrapper that
// runs the same GLR parser on the file the value names, written here into the temporary directory
// so that its text is part of this file.
//
// The kompiled kore.k and the parsers are read from the cache /artifacts/kk-kompiled/<pin>/<key>/
// (KK_KOMPILED_ROOT moves its root), where key is ../kompiled.toml's: sha256 of the command line,
// then of kore.k, then of kore-syntax.k, one per line. Their commands are KOMPILE and PARSER below;
// native/README.md ("The reference leg") gives how the cache was built. krun is the pin's store
// path's.
//
// Reading the result (rule 5: krust's parse or KORE never enters the leg; krust's kcompile of kore.k
// is read only for its signature, after the reference run has ended):
//   parseKoreNative(krun's stdout), then, over krust's kcompile of kore.k, koreToKast, then
//   cells(.., "answer"), then printKastNative.
// The answer cell's content is answered by kore.k's declared ends (kore.k, answerFinished,
// answerRefused, answerUnsupported, answerReason), one end per answer kind: an answer refused(R) is
//   {"end": "rejected", "refused": {"end": "answerRefused", "reason": <R as K text>}},
// an answer unsupported(T) is
//   {"end": "rejected", "refused": {"end": "answerUnsupported", "reason": <T as K text>}};
// any other content (done(..), open(..), nomodel(..), or a cell holding no answer) is
//   {"end": "final", "cells": {"answer": <the content as K text>}},
// so that a run that ends with no answer is compared as it is, never read as a refusal.
//
// Readings (kink-implementation/6, kink-flow README "The protocol": every answer, whatever its
// end, lists `readings`, the ids `kk:<entry>#<reading>` of the readings its run took, each once, `[]`
// for none; an input-level hypothesis the request's document rests on is listed alike). The
// reference run takes exactly the hypotheses of READINGS: kore.k holds them in <readings>, which no
// rule rewrites, reads every one of them into the readings its step begins with (section 14,
// readingsMap), and refuses any it does not read rather than ignoring it (KK-READINGS-UNREAD); the
// backend is given no reading of its own. So `readings` is READINGS's ids: the input read by the
// binding (parseKoreNative) as `readings{}(S1, .., Sn)`, each Si a KORE string literal whose value
// is one id, sorted in code-unit order. `readings{}()`, the strict run, gives `[]`. A READINGS of
// another form, or one naming an id twice, is a malformed request (exit 2, no answer), read before
// any run. The list says which hypotheses the end was taken under; whether the run met their open
// point is not observable from the answer cell (README "The interface" (d)), so a hypothesis at a
// point the run never met is listed all the same. `unavailable`, where kore.k gave no answer,
// states `[]`. A request of another protocol, /5 among them, is refused (exit 2, naming the
// protocol, no answer): a /5 answer has no `readings`.
//
// Symbol identity, a hard failure (exit 3, no answer): kore.k's two compilations must name each
// symbol alike, or the binding's reading of the reference output through krust's signature is not
// the reference's term. Checked on every run, from the two definition.kore files read by the
// binding: (1) a symbol both declare has the same sort parameters, argument sorts, result sort and
// hookedness in both; (2) every symbol the reference output applies is declared by both, alike;
// (3) the output has exactly one answer cell; (4) a name only one of them declares is one of
// ONE_SIDED below, on the side it names, and every name of ONE_SIDED is declared by that side
// only: an unlisted one-sided name fails until someone names it with its reason, and a listed
// name that is no longer one-sided fails as a stale entry, so the list describes what is there.
//
// Budget, answered {"end": "exhausted"}: the run took all of its --depth steps (kore-exec's
// WarnDepthLimitExceeded, which it also prints for a run that ends on its own at exactly that
// step: such a run is answered exhausted, an undecided answer, never a wrong one), or a memory
// bound was exceeded: the scope's MemoryMax, judged by the scope's own memory.events (an oom_kill
// count above 0, read inside the scope before it ends; the scope keeps running after a kill,
// OOMPolicy=continue, so that the count is read), or kore-exec's 8 GiB (GHCRTS=-M8G; kore-exec
// reports GHC's HeapOverflow as `Error (ErrorException): heap overflow`, and the RTS's own message
// is `Heap exhausted`). An exit status alone is never read as a bound. The pinned krun is a shell
// script that starts no JVM when every variable has its -p parser, as here (it calls kparse, the
// Java frontend, only for a variable without one): K_OPTS, the memory guard's 8 GiB heap, is set
// for a krun that would start one, and its java.lang.OutOfMemoryError branch is reached by no run
// of this adapter (KK-POSTL6's progress log). The adapter has no clock of its own; kink's time_ms
// is the host's.
//
// The run is bounded as scripts/reference-memory-guard.sh bounds a reference job: its own
// `systemd-run --user --scope` with MemoryMax 16G and no swap, or, with no user manager, an
// RLIMIT_AS of 24 GiB (no scope, so no memory.events: there a memory bound shows as the JVM's or
// kore-exec's own report); under nice 19.
//
// Not set up on this host, answered {"end": "unavailable"}: KORE_K_BINDING (the binding's
// k-rust.linux-x64-gnu.node) or KORE_K_KRUST_DEFINITION (`krust kcompile kore.k --main-module
// KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`) unset or unreadable, the pin's store path
// absent, or a cache entry missing. Any other failure (a krun error, a malformed request) exits 1
// or 2 with its reason on stderr, which kink reports as a failed run.
//
// Evidence: with REFERENCE_K_KORE_K_EVIDENCE=FILE, one JSON line per run is appended to FILE (the
// stdin's sha256, the routes, krun's exit, wall time, the scope's memory.peak and its oom_kill
// count); it is never part of the answer. REFERENCE_K_KORE_K_BY_PATH=1 sends every value by path, to test that route.
//
// No KORE or K is read, composed or compared here as text: the binding reads and prints every term,
// and the adapter routes its answers.

import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const DEPTH = 100000; // FLOW.toml's [budget] max_depth: the definition's own step bound
const PROTOCOL = "kink-implementation/6";
const READINGS_SYMBOL = "readings"; // the head of READINGS's pattern (kore.k section 14)
const K_OPTS =
  "-Xmx8192m -Xss1m -XX:+UseSerialGC -XX:CompressedClassSpaceSize=128m -XX:MaxMetaspaceSize=256m " +
  "-XX:ReservedCodeCacheSize=128m -Dscala.concurrent.context.numThreads=2 -Dscala.concurrent.context.maxThreads=2";
const GHCRTS = "-M8G";
const SCOPE_MEMORY_MAX = "16G";
const FALLBACK_VIRTUAL_KIB = 25165824;
const MAX_ARG_STRLEN = 131072; // bytes of one argument, its terminating NUL included
const KOMPILE = "kompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX --backend haskell -w all -o kompiled";
const PARSER = (sort: string) => `kast -d kompiled --gen-glr-parser -m KORE-NATIVE-SYNTAX -s ${sort} parser`;
const VARIABLES: [string, string][] = [["DEF", "KoreDefinition"], ["PGM", "KorePattern"], ["MODULE", "KoreId"], ["READINGS", "KorePattern"]];
// The sorts of the variables, each once: one parser row (kompiled.toml) and one link per sort.
const SORTS: string[] = [...new Set(VARIABLES.map(([, sort]) => sort))];

// The symbol names one compilation of kore.k declares and the other does not, each with the side
// that declares it and why (README, "Symbol identity"). None may be applied by an output: an
// applied name must be declared by both (check (2)).
const ONE_SIDED: { name: string; side: "reference" | "krust"; reason: string }[] = [
  {
    name: "Lbl'Unds'KORE-NATIVE-SYNTAX'UndsHash'Layout",
    side: "reference",
    reason:
      "the #Layout production of kore-syntax.k:30, which the reference compiles to a symbol; krust gives a " +
      "layout production no symbol (k-rust 49b42e2ee)",
  },
  {
    name: "Lblis'Hash'Layout",
    side: "reference",
    reason:
      "the reference's sort predicate of #Layout; both declare the sort, and krust declares the predicate isS only for " +
      "a sort whose role has one (crates/k-rust/src/kast/sort_role.rs:243-267, used at " +
      "crates/k-rust/src/kompile/passes/generate_sort_helpers.rs:106-120), which a #-prefixed sort, parser scaffolding, " +
      "has not (sort_role.rs:117-118, 162-172); generate_sort_helpers.rs's test pins is#Layout absent (:747)",
  },
  {
    name: "Lbl'Hash'KConfigValue",
    side: "krust",
    reason:
      "the box of krust's private module K-RUST-CONFIGURATION-VALUES (crates/k-rust/src/definition/configuration_value.rs:15-17, " +
      "module() :20-52), which krust adds to a definition whose configuration reads a $VAR " +
      "(crates/k-rust/src/definition/configuration.rs:286-316); kore.k's reads $DEF, $PGM, $MODULE and $READINGS",
  },
  {
    name: "Lbl'Hash'unboxKConfigValue",
    side: "krust",
    reason:
      "the unbox of the same module, through which krust's initial configuration reads each $VAR's value " +
      "(crates/k-rust/src/definition/configuration.rs:1648-1677)",
  },
];

const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

interface Binding {
  parseKoreNative(source: string): { text: string; json: string };
  parseKoreDefinitionNative(source: string): { sentences(filter?: string): string };
  openRunnableDefinitionNative(directory: string): {
    mainModule: string;
    syntaxModule: string;
    koreToKast(kore: string): { text?: string; json: string };
    cells(kast: string, name?: string): string;
  };
  kastSequenceItemsNative(kast: string): string;
  printKastNative(json: string): string;
}

class Unavailable extends Error {}
class IdentityFailure extends Error {}
// A failure of the run: no answer, an exit status and a reason on stderr.
class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}

function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

const sha256 = (bytes: string | Buffer) => createHash("sha256").update(bytes).digest("hex");

// The cache directory of a command over kore.k and kore-syntax.k (../kompiled.toml's key).
function cacheEntry(root: string, command: string): string {
  const files = ["kore.k", "kore-syntax.k"].map((f) => sha256(fs.readFileSync(path.join(native, f))));
  const key = sha256([command, ...files].map((line) => line + "\n").join(""));
  const dir = path.join(root, key);
  const exit = path.join(dir, "exit");
  if (!fs.existsSync(exit) || fs.readFileSync(exit, "utf8").trim() !== "0") {
    throw new Unavailable(`no successful cache entry ${dir} for \`${command}\``);
  }
  return dir;
}

interface Setup {
  binding: Binding;
  krust: string;
  krun: string;
  storeBin: string;
  kompiled: string;
  parsers: Map<string, string>;
}

function setup(): Setup {
  const bindingPath = process.env.KORE_K_BINDING;
  const krust = process.env.KORE_K_KRUST_DEFINITION;
  if (!bindingPath || !fs.existsSync(bindingPath)) throw new Unavailable("KORE_K_BINDING does not name the binding's .node file");
  if (!krust || !fs.existsSync(path.join(krust, "definition.kore"))) {
    throw new Unavailable("KORE_K_KRUST_DEFINITION does not name a krust kcompile directory of kore.k");
  }
  const pin = Bun.TOML.parse(fs.readFileSync(path.join(native, "reference-k.pin"), "utf8")) as Record<string, string>;
  const versionFile = path.join(pin.store, "lib", "kframework", "version");
  if (!fs.existsSync(versionFile)) throw new Unavailable(`the pinned K ${pin.store} is not on this host`);
  if (fs.readFileSync(versionFile, "utf8").trim() !== pin.version) fail(2, `${versionFile} is not version ${pin.version}`);
  const root = path.join(process.env.KK_KOMPILED_ROOT ?? "/artifacts/kk-kompiled", pin.pin);
  const kompiled = path.join(cacheEntry(root, KOMPILE), "kompiled");
  const parsers = new Map(SORTS.map((sort) => [sort, path.join(cacheEntry(root, PARSER(sort)), "parser")]));
  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  const storeBin = path.join(pin.store, "bin");
  return { binding, krust, krun: path.join(storeBin, "krun"), storeBin, kompiled, parsers };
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
  for (const [name] of VARIABLES) {
    const text = request.inputs?.[name]?.$text;
    if (typeof text !== "string") fail(2, `the request has no text input ${name}`);
    inputs.set(name, text);
  }
  return inputs;
}

interface Run {
  exit: number;
  stdout: string;
  stderr: string;
  wallMs: number | null;
  peakBytes: number | null;
  oomKills: number | null; // the scope's memory.events oom_kill; null under the rlimit fallback
  guard: string;
}

// Runs krun in `dir` inside its own scope, or under the RLIMIT_AS fallback.
function runKrun(s: Setup, dir: string, args: string[]): Run {
  const env = { ...process.env, K_OPTS, GHCRTS, PATH: `${s.storeBin}:${process.env.PATH ?? ""}` };
  const body =
    'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); start=$(date +%s%N); ' +
    'nice -n 19 "$@" > krun.stdout 2> krun.stderr; echo $? > krun.exit; ' +
    'echo $(( ($(date +%s%N) - start) / 1000000 )) > krun.wall; ' +
    'if [ -r "/sys/fs/cgroup$cg/memory.peak" ]; then cat "/sys/fs/cgroup$cg/memory.peak" > krun.peak; fi; ' +
    'if [ -r "/sys/fs/cgroup$cg/memory.events" ]; then cat "/sys/fs/cgroup$cg/memory.events" > krun.events; fi';
  // OOMPolicy=continue: a kill at MemoryMax ends the process the kernel picks, not the scope, so
  // that the shell above records the exit and the scope's memory.events before the scope ends.
  const scope = [
    "--user", "--scope", "--quiet", "--collect",
    "-p", `MemoryMax=${SCOPE_MEMORY_MAX}`, "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue",
  ];
  const probe = spawnSync("systemd-run", [...scope, "--", "true"], { stdio: "ignore" });
  let guard: string;
  if (probe.status === 0) {
    guard = "systemd-scope";
    const unit = `reference-k-kore-k-${process.pid}-${Date.now()}`;
    spawnSync("systemd-run", [...scope, `--unit=${unit}`, "--", "bash", "-c", body, "_", s.krun, ...args], { cwd: dir, env, stdio: "ignore" });
  } else {
    guard = "rlimit-as";
    spawnSync("bash", ["-c", `ulimit -v ${FALLBACK_VIRTUAL_KIB} || exit 2; ${body}`, "_", s.krun, ...args], { cwd: dir, env, stdio: "ignore" });
  }
  const read = (f: string) => (fs.existsSync(path.join(dir, f)) ? fs.readFileSync(path.join(dir, f), "utf8") : null);
  const exit = read("krun.exit");
  if (exit === null) fail(1, `krun's scope ended before its exit was recorded (${guard})`);
  const wall = read("krun.wall");
  const peak = read("krun.peak");
  const events = read("krun.events");
  if (guard === "systemd-scope" && events === null) fail(1, "the scope's memory.events was not recorded");
  return {
    exit: Number(exit.trim()),
    stdout: read("krun.stdout") ?? "",
    stderr: read("krun.stderr") ?? "",
    wallMs: wall === null ? null : Number(wall.trim()),
    peakBytes: peak === null ? null : Number(peak.trim()),
    oomKills: events === null ? null : oomKills(events),
    guard,
  };
}

// The oom_kill count of a cgroup's memory.events, `key value` lines (the kernel's cgroup v2 file).
function oomKills(events: string): number {
  for (const line of events.split("\n")) {
    const [key, value] = line.trim().split(/\s+/);
    if (key === "oom_kill") {
      const n = Number(value);
      if (!Number.isInteger(n) || n < 0) fail(1, `memory.events has oom_kill ${value}`);
      return n;
    }
  }
  return fail(1, "memory.events has no oom_kill line");
}

type Signature = string;

// Each symbol a definition declares, by name, with its signature.
function declarations(binding: Binding, file: string): Map<string, Signature> {
  const out = new Map<string, Signature>();
  const located = JSON.parse(binding.parseKoreDefinitionNative(fs.readFileSync(file, "utf8")).sentences(JSON.stringify({ kind: "Symbol" })));
  for (const { sentence } of located as { sentence: Record<string, unknown> }[]) {
    out.set(sentence.name as string, JSON.stringify([sentence.sortParameters, sentence.argumentSorts, sentence.resultSort, sentence.hooked]));
  }
  return out;
}

// The names of the symbols a KORE JSON pattern applies.
function applied(term: unknown): Set<string> {
  const names = new Set<string>();
  const stack: unknown[] = [term];
  while (stack.length > 0) {
    const node = stack.pop();
    if (Array.isArray(node)) {
      for (const item of node) stack.push(item);
      continue;
    }
    if (node === null || typeof node !== "object") continue;
    const record = node as Record<string, unknown>;
    if (record.tag === "App" && typeof record.name === "string") names.add(record.name);
    for (const value of Object.values(record)) if (typeof value === "object") stack.push(value);
  }
  return names;
}

function checkIdentity(s: Setup, outputJson: string): void {
  const reference = declarations(s.binding, path.join(s.kompiled, "definition.kore"));
  const krust = declarations(s.binding, path.join(s.krust, "definition.kore"));
  const faults: string[] = [];
  for (const [name, signature] of reference) {
    if (krust.has(name) && krust.get(name) !== signature) faults.push(`${name}: declared with another signature by each compiler`);
  }
  for (const name of applied(JSON.parse(outputJson).term)) {
    if (!reference.has(name)) faults.push(`${name}: applied by the reference output, declared by no reference symbol sentence`);
    else if (!krust.has(name)) faults.push(`${name}: applied by the reference output, not declared by krust's kcompile of kore.k`);
  }
  const listed = new Map(ONE_SIDED.map((entry) => [entry.name, entry.side]));
  const sides: ["reference" | "krust", Map<string, Signature>, Map<string, Signature>][] = [
    ["reference", reference, krust],
    ["krust", krust, reference],
  ];
  for (const [side, own, other] of sides) {
    for (const name of own.keys()) {
      if (!other.has(name) && listed.get(name) !== side) faults.push(`${name}: declared by ${side} only, and not pinned as ${side}'s in ONE_SIDED`);
    }
  }
  for (const { name, side } of ONE_SIDED) {
    const [, own, other] = side === "reference" ? sides[0] : sides[1];
    if (!own.has(name) || other.has(name)) faults.push(`${name}: a stale ONE_SIDED entry, no longer declared by ${side} only`);
  }
  if (faults.length > 0) throw new IdentityFailure(faults.join("; "));
}

const kastDocument = (term: unknown) => JSON.stringify({ format: "KAST", version: 4, term });

// The ids of READINGS (header, "Readings"): its pattern read by the binding, each argument a KORE
// string literal, sorted; any other form, or an id named twice, is a malformed request.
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

// The answer to one request: a value of the protocol, or a thrown Failure (no answer).
function respond(stdin: string): unknown {
  const inputs = readRequest(stdin);
  let s: Setup;
  try {
    s = setup();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message, readings: [] };
    throw e;
  }
  const readings = hypotheses(s.binding, inputs.get("READINGS") as string);
  const answer = referenceRun(s, stdin, inputs) as { end: string };
  return { ...answer, readings: answer.end === "unavailable" ? [] : readings };
}

// The reference run of one request, answered without `readings` (respond adds them).
function referenceRun(s: Setup, stdin: string, inputs: Map<string, string>): unknown {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-kore-k-"));
  try {
    fs.mkdirSync(path.join(dir, "parsers"));
    for (const sort of SORTS) fs.symlinkSync(s.parsers.get(sort) as string, path.join(dir, `parsers/${sort}`));
    const args = ["-d", s.kompiled, "--output", "kore", "--depth", String(DEPTH)];
    const routes: Record<string, string> = {};
    for (const [name, sort] of VARIABLES) {
      const text = inputs.get(name) as string;
      const parser = `parsers/${sort}`;
      const inline = `-c${name}=${text}`;
      if (process.env.REFERENCE_K_KORE_K_BY_PATH !== "1" && Buffer.byteLength(inline) + 1 <= MAX_ARG_STRLEN) {
        args.push(inline, `-p${name}=${parser}`);
        routes[name] = "inline";
      } else {
        // krun writes -cNAME's value, here the input's file name, to a file it hands the parser;
        // the wrapper runs the GLR parser on the file that value names.
        const file = `${name}.input`;
        fs.writeFileSync(path.join(dir, file), text);
        const wrapper = `parsers/${name}-by-path`;
        fs.writeFileSync(path.join(dir, wrapper), `#!/bin/sh\nexec ${parser} "$(cat "$1")"\n`, { mode: 0o755 });
        args.push(`-c${name}=${file}`, `-p${name}=${wrapper}`);
        routes[name] = "path";
      }
    }
    const run = runKrun(s, dir, args);
    const evidence = process.env.REFERENCE_K_KORE_K_EVIDENCE;
    if (evidence) {
      const line = {
        stdin_sha256: sha256(stdin), routes, guard: run.guard, exit: run.exit, wall_ms: run.wallMs,
        scope_memory_peak_bytes: run.peakBytes, scope_oom_kill: run.oomKills,
      };
      fs.appendFileSync(evidence, JSON.stringify(line) + "\n");
    }
    if (run.oomKills !== null && run.oomKills > 0) {
      return { end: "exhausted", reason: `the scope's MemoryMax ${SCOPE_MEMORY_MAX} was reached (memory.events oom_kill ${run.oomKills})` };
    }
    if (run.stderr.includes("java.lang.OutOfMemoryError")) return { end: "exhausted", reason: "the reference JVM exceeded its 8 GiB heap (K_OPTS -Xmx8192m)" };
    if (run.stderr.includes("heap overflow") || run.stderr.includes("Heap exhausted")) return { end: "exhausted", reason: "kore-exec exceeded its 8 GiB heap (GHCRTS=-M8G)" };
    if (run.exit !== 0) fail(1, `krun exited ${run.exit}:\n${run.stderr.slice(-4000)}`);
    if (run.stderr.includes("(WarnDepthLimitExceeded)")) return { end: "exhausted", reason: `krun --depth ${DEPTH}: the run took all ${DEPTH} steps` };
    const kore = s.binding.parseKoreNative(run.stdout);
    checkIdentity(s, kore.json);
    const definition = s.binding.openRunnableDefinitionNative(s.krust);
    if (definition.mainModule !== "KORE-NATIVE" || definition.syntaxModule !== "KORE-NATIVE-SYNTAX") {
      return { end: "unavailable", reason: `KORE_K_KRUST_DEFINITION is ${definition.mainModule} over ${definition.syntaxModule}, not kore.k` };
    }
    const kast = definition.koreToKast(kore.json);
    const cells = JSON.parse(definition.cells(kast.json, "answer")) as { term: { term: { args?: unknown[] } } }[];
    if (cells.length !== 1) throw new IdentityFailure(`the reference output read through krust's signature has ${cells.length} answer cells, not one`);
    const cellArgs = cells[0].term.term.args ?? [];
    if (cellArgs.length !== 1) throw new IdentityFailure(`the answer cell has ${cellArgs.length} arguments, not one`);
    const content = cellArgs[0];
    // Each item is a KAST JSON v4 document, `{format, version, term}`.
    type Item = { term: { term: { node?: string; label?: { name?: string }; args?: unknown[] } } };
    const items = JSON.parse(s.binding.kastSequenceItemsNative(kastDocument(content))) as Item[];
    const only = items.length === 1 ? items[0].term.term : undefined;
    const label = only?.node === "KApply" ? only.label?.name : undefined;
    // The declared refused end of each refusing answer kind (FLOW.toml [[end]]).
    const refusedEnd = label === "refused" ? "answerRefused" : label === "unsupported" ? "answerUnsupported" : undefined;
    if (refusedEnd !== undefined && only?.args?.length === 1) {
      return { end: "rejected", refused: { end: refusedEnd, reason: s.binding.printKastNative(kastDocument(only.args[0])) } };
    }
    return { end: "final", cells: { answer: s.binding.printKastNative(kastDocument(content)) } };
  } catch (e) {
    if (e instanceof IdentityFailure) fail(3, `symbol identity between reference kompile and krust kcompile of kore.k fails: ${e.message}`);
    throw e;
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

try {
  process.stdout.write(JSON.stringify(respond(fs.readFileSync(0, "utf8"))) + "\n");
} catch (e) {
  if (!(e instanceof Failure)) throw e;
  process.stderr.write(`reference-k-kore-k: ${e.message}\n`);
  process.exitCode = e.code;
}
