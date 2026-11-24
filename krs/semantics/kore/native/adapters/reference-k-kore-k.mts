// reference-k-kore-k: the reference leg of the native kore.k (FLOW.toml, `[[implementation]]`
// `reference-k-kore-k`): kore.k kompiled by reference K, the Java frontend on the Haskell backend
// (reference-k.pin), run on a program's three inputs, and its answer cell read back through the
// k-rust napi binding.
//
//   bun adapters/reference-k-kore-k.mts      (kink runs it in native/, one request on stdin)
//
// kink-implementation/5, `given = "inputs"`: the request's `inputs` are DEF (a KoreDefinition),
// PGM (a KorePattern) and MODULE (a KoreId), each `{"$text": ..}`. The adapter writes them to
// files of a temporary directory and runs reference
//   krun -d <kompiled> --output kore --depth 100000 -cNAME=<text> -pNAME=<GLR parser of its sort>
// for each of the three. A value whose `-cNAME=` argument would pass Linux's single-argument bound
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
// answerRefused, answerReason): an answer refused(R) or unsupported(R) is
//   {"end": "rejected", "refused": {"end": "answerRefused", "reason": <R as K text>}};
// any other content (done(..), open(..), or a cell holding no answer) is
//   {"end": "final", "cells": {"answer": <the content as K text>}},
// so that a run that ends with no answer is compared as it is, never read as a refusal.
//
// Symbol identity, a hard failure (exit 3, no answer): kore.k's two compilations must name each
// symbol alike, or the binding's reading of the reference output through krust's signature is not
// the reference's term. Checked on every run, from the two definition.kore files read by the
// binding: (1) a symbol both declare has the same sort parameters, argument sorts, result sort and
// hookedness in both; (2) every symbol the reference output applies is declared by both, alike;
// (3) the output has exactly one answer cell. A name only one of them declares is no failure here
// (README, "Symbol identity").
//
// Budget, answered {"end": "exhausted"}: the run took all of its --depth steps (kore-exec's
// WarnDepthLimitExceeded, which it also prints for a run that ends on its own at exactly that
// step: such a run is answered exhausted, an undecided answer, never a wrong one), or a heap bound
// was exceeded: the JVM's 8 GiB (K_OPTS; java.lang.OutOfMemoryError) or kore-exec's 8 GiB
// (GHCRTS=-M8G; kore-exec reports GHC's HeapOverflow as `Error (ErrorException): heap overflow`,
// and the RTS's own message is `Heap exhausted`). A run the scope's MemoryMax kills is no answer:
// a failed run. The adapter has no clock of its own; kink's time_ms is the host's.
//
// The run is bounded as scripts/reference-memory-guard.sh bounds a reference job: its own
// `systemd-run --user --scope` with MemoryMax 16G and no swap, or, with no user manager, an
// RLIMIT_AS of 24 GiB; under nice 19.
//
// Not set up on this host, answered {"end": "unavailable"}: KORE_K_BINDING (the binding's
// k-rust.linux-x64-gnu.node) or KORE_K_KRUST_DEFINITION (`krust kcompile kore.k --main-module
// KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`) unset or unreadable, the pin's store path
// absent, or a cache entry missing. Any other failure (a krun error, a malformed request) exits 1
// or 2 with its reason on stderr, which kink reports as a failed run.
//
// Evidence: with REFERENCE_K_KORE_K_EVIDENCE=FILE, one JSON line per run is appended to FILE (the
// stdin's sha256, the routes, krun's exit, wall time and the scope's memory.peak); it is never part
// of the answer. REFERENCE_K_KORE_K_BY_PATH=1 sends every value by path, to test that route.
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
const K_OPTS =
  "-Xmx8192m -Xss1m -XX:+UseSerialGC -XX:CompressedClassSpaceSize=128m -XX:MaxMetaspaceSize=256m " +
  "-XX:ReservedCodeCacheSize=128m -Dscala.concurrent.context.numThreads=2 -Dscala.concurrent.context.maxThreads=2";
const GHCRTS = "-M8G";
const SCOPE_MEMORY_MAX = "16G";
const FALLBACK_VIRTUAL_KIB = 25165824;
const MAX_ARG_STRLEN = 131072; // bytes of one argument, its terminating NUL included
const KOMPILE = "kompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX --backend haskell -w all -o kompiled";
const PARSER = (sort: string) => `kast -d kompiled --gen-glr-parser -m KORE-NATIVE-SYNTAX -s ${sort} parser`;
const VARIABLES: [string, string][] = [["DEF", "KoreDefinition"], ["PGM", "KorePattern"], ["MODULE", "KoreId"]];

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
  const parsers = new Map(VARIABLES.map(([, sort]) => [sort, path.join(cacheEntry(root, PARSER(sort)), "parser")]));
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
  if (request.protocol !== "kink-implementation/5") fail(2, `the request's protocol is ${JSON.stringify(request.protocol)}`);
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
  guard: string;
}

// Runs krun in `dir` inside its own scope, or under the RLIMIT_AS fallback.
function runKrun(s: Setup, dir: string, args: string[]): Run {
  const env = { ...process.env, K_OPTS, GHCRTS, PATH: `${s.storeBin}:${process.env.PATH ?? ""}` };
  const body =
    'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); start=$(date +%s%N); ' +
    'nice -n 19 "$@" > krun.stdout 2> krun.stderr; echo $? > krun.exit; ' +
    'echo $(( ($(date +%s%N) - start) / 1000000 )) > krun.wall; ' +
    'if [ -r "/sys/fs/cgroup$cg/memory.peak" ]; then cat "/sys/fs/cgroup$cg/memory.peak" > krun.peak; fi';
  const scope = ["--user", "--scope", "--quiet", "--collect", "-p", `MemoryMax=${SCOPE_MEMORY_MAX}`, "-p", "MemorySwapMax=0"];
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
  return {
    exit: Number(exit.trim()),
    stdout: read("krun.stdout") ?? "",
    stderr: read("krun.stderr") ?? "",
    wallMs: wall === null ? null : Number(wall.trim()),
    peakBytes: peak === null ? null : Number(peak.trim()),
    guard,
  };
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
  if (faults.length > 0) throw new IdentityFailure(faults.join("; "));
}

const kastDocument = (term: unknown) => JSON.stringify({ format: "KAST", version: 4, term });

// The answer to one request: a value of the protocol, or a thrown Failure (no answer).
function respond(stdin: string): unknown {
  const inputs = readRequest(stdin);
  let s: Setup;
  try {
    s = setup();
  } catch (e) {
    if (e instanceof Unavailable) return { end: "unavailable", reason: e.message };
    throw e;
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "reference-k-kore-k-"));
  try {
    fs.mkdirSync(path.join(dir, "parsers"));
    const args = ["-d", s.kompiled, "--output", "kore", "--depth", String(DEPTH)];
    const routes: Record<string, string> = {};
    for (const [name, sort] of VARIABLES) {
      const text = inputs.get(name) as string;
      const parser = `parsers/${sort}`;
      fs.symlinkSync(s.parsers.get(sort) as string, path.join(dir, parser));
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
      const line = { stdin_sha256: sha256(stdin), routes, guard: run.guard, exit: run.exit, wall_ms: run.wallMs, scope_memory_peak_bytes: run.peakBytes };
      fs.appendFileSync(evidence, JSON.stringify(line) + "\n");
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
    if ((label === "refused" || label === "unsupported") && only?.args?.length === 1) {
      return { end: "rejected", refused: { end: "answerRefused", reason: s.binding.printKastNative(kastDocument(only.args[0])) } };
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
