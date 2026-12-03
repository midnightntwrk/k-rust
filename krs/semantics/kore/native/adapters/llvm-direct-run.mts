// llvm-direct's run side: the pinned LLVM tools (tools(): llvm-kompile-matching, llvm-kompile) and
// the live backend that builds and runs them under the memory guard's limits, with the shape of
// each reply. It is what shapes each backend call's reply on this host, so it and llvm-direct.pin
// are the leg's `calls.identity` (FLOW.toml): a change here re-keys every call record. What shapes a
// reply and varies with the host, the memory guard and the run's stack limit (limits()), is in each
// session's bytes instead. The leg's
// logic (llvm-direct.mts) builds each call and reads each reply, and is run live on every compare.

import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { Unavailable } from "./calls.mts";

export { Unavailable };

export const LIFETIME_S = 540; // each LLVM process's lifetime, under the row's time_ms; never an answer
// The most bytes of one file a process wrote that the adapter reads into memory (readIn): the run's
// end.kore, a process's stdout and stderr. A reply is interpreted whole (the binding reads end.kore
// as one pattern, the leg's logic reads a log whole), so a part of a file is no reply, and the file
// is read whole or not at all. A file above the bound fails the call, as a stop at LIFETIME_S does:
// it is the adapter's limit, never the backend's answer about its input, so no reply is recorded.
// Unbounded, c2100's end.kore exhausted the adapter's memory (bun's ENOMEM) and the call died with
// no reason given. 64 MiB is about a thousand times the largest reply recorded by 2026-12-03 (66 KB).
export const READ_BOUND_BYTES = 64 * 1024 * 1024;
export const SCOPE_MEMORY_MAX = "16G";
export const FALLBACK_VIRTUAL_KIB = 25165824;
export const HEURISTIC = "qbaL";
export const THRESHOLD = "0";
export const SEARCH_DEPTH = "-1"; // no bound (step 3)

export const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

// One process's outcome: its exit status and its log (stdout then stderr), scrubbed.
export type Step = { exit: number; log: string };
export type BuildReply = { matching: Step; codegen: Step; built: boolean };
// `guard` and `stack`: the run's memory guard and the stack limit the interpreter had (step 3,
// runSignalled); absent from transcripts recorded before they were kept.
export type RunReply = { exit: number; output: string | null; log: string; guard?: "systemd-scope" | "rlimit-as"; stack?: string };

export interface Backend {
  build(): Promise<BuildReply>;
  run(startKore: string): Promise<RunReply>;
}

export class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}
export function fail(code: number, msg: string): never {
  throw new Failure(code, msg);
}

// The interpreter's stack limit (step 3): 1 GiB, as `ulimit -s` sets and prints it, in KiB.
export const RUN_STACK_KIB = "1048576";

// ---------------------------------------------------------------------------------------------
// The live backend: the pinned LLVM tools under the memory guard's limits.

export interface Tools {
  kompile: string;
  matching: string;
}


export function tools(): Tools {
  const pin = Bun.TOML.parse(fs.readFileSync(path.join(native, "llvm-direct.pin"), "utf8")) as Record<string, string>;
  const kompile = process.env.K_KOMPILE || Bun.which("kompile");
  if (!kompile || !fs.existsSync(kompile)) throw new Unavailable("no reference kompile: K_KOMPILE is unset and kompile is not on PATH");
  const bin = path.dirname(kompile);
  const pinned = path.join(pin.store, "bin");
  if (!fs.existsSync(pinned)) throw new Unavailable(`the pinned K ${pin.store} is not on this host`);
  const versionFile = path.join(pin.store, "lib", "kframework", "version");
  if (fs.readFileSync(versionFile, "utf8").trim() !== pin.version) fail(2, `${versionFile} is not version ${pin.version}`);
  const found = {
    kompile: process.env.K_LLVM_KOMPILE || path.join(bin, "llvm-kompile"),
    matching: process.env.K_LLVM_KOMPILE_MATCHING || path.join(bin, "llvm-kompile-matching"),
  };
  for (const [tool, name, variable] of [[found.kompile, "llvm-kompile", "K_LLVM_KOMPILE"], [found.matching, "llvm-kompile-matching", "K_LLVM_KOMPILE_MATCHING"]] as const) {
    if (!fs.existsSync(tool)) throw new Unavailable(`missing LLVM backend executable ${tool}`);
    const own = path.join(pinned, name);
    if (!fs.existsSync(own)) throw new Unavailable(`the pinned K ${pin.store} has no ${name}`);
    if (fs.realpathSync(tool) !== fs.realpathSync(own)) fail(2, `${variable} ${tool} is not the pinned K's ${name} (${own})`);
  }
  const version = spawnSync(path.join(pinned, "llvm-backend-version"), [], { encoding: "utf8" });
  if (version.status !== 0 || version.stdout.trim() !== pin.llvm_backend) fail(2, `the pinned K's llvm-backend-version is not ${pin.llvm_backend}`);
  return found;
}

// A process's log made the same at every run and free of a host path: this run's scratch directory,
// the pid llvm-kompile's wrapper prints beside a signal, and the name of the object file it makes
// with mktemp (`tmp.XXXXXXXXXX.o`, which the linker names in its report) are replaced; the rest is kept.
export function scrubLog(log: string, dir: string): string {
  return log.split(dir).join("<workdir>").replace(/(utils\.sh: line \d+: )\d+ /g, "$1<pid> ").replace(/\btmp\.[A-Za-z0-9]{10}\.o\b/g, "tmp.<random>.o");
}

const body = (name: string) =>
  'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); ' +
  `nice -n 19 "$@" > ${name}.stdout 2> ${name}.stderr & child=$!; wait $child; echo $? > ${name}.exit; ` +
  `if [ -r "/sys/fs/cgroup$cg/memory.events" ]; then cat "/sys/fs/cgroup$cg/memory.events" > ${name}.events; fi`;

const SCOPE = ["--user", "--scope", "--quiet", "--collect", "-p", `MemoryMax=${SCOPE_MEMORY_MAX}`, "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue"];

let guardKind: "systemd-scope" | "rlimit-as" | undefined;
function guard(): "systemd-scope" | "rlimit-as" {
  guardKind ??= spawnSync("systemd-run", [...SCOPE, "--", "true"], { stdio: "ignore" }).status === 0 ? "systemd-scope" : "rlimit-as";
  return guardKind;
}

// A file a process wrote in dir, read whole, or null where it is absent. Its size is read first, and
// a file above `bound` bytes is not read: the call fails (READ_BOUND_BYTES). Only the size is read
// for that, never the text.
export function readIn(dir: string, f: string, bound = READ_BOUND_BYTES): string | null {
  const file = path.join(dir, f);
  if (!fs.existsSync(file)) return null;
  const size = fs.statSync(file).size;
  if (size > bound) fail(1, `${f} ${size} bytes exceeds the adapter's read bound ${bound}: an adapter failure, not the backend's answer, so no reply is recorded`);
  return fs.readFileSync(file, "utf8");
}

// The signals by which the host, never the backend, ends a process, by the status the guard's shell
// records for such a death (`wait`'s 128 plus the signal's number; `timeout` passes its child's death
// on by dying of the same signal, and llvm-kompile's wrapper passes on its child's). SIGTERM and then
// SIGKILL are what stop a process here from outside: `timeout` at LIFETIME_S and 5 s later (-k 5),
// systemd stopping the scope, the kernel's OOM killer (SIGKILL), an operator's kill; SIGHUP and
// SIGINT are a session's or an operator's stop. None is raised by a process on itself through a
// fault, so none is a fact of the text. SIGABRT and SIGSEGV (134, 139) are not here: they are the
// backend's own deaths on its input, recorded and read by the leg's logic (codegenSignalled,
// runSignalled).
export const HOST_STOPS: Readonly<Record<number, string>> = { 129: "SIGHUP", 130: "SIGINT", 137: "SIGKILL", 143: "SIGTERM" };

// A process the host stopped fails the call, which then gives no reply, so kink records none
// (calls.mts): a death by a HOST_STOPS signal, or a stop at LIFETIME_S (`timeout`'s 124). Neither is
// the backend's answer about its input, and a write-once record of one would be served on every
// later compare. The failure names the signal and keeps the end of the process's log.
export function byTheHost(name: string, status: number, log: string) {
  const tail = log ? `:\n${log.slice(-4000)}` : "";
  const signal = HOST_STOPS[status];
  if (signal !== undefined) fail(1, `${name} died by ${signal} (status ${status}): a host failure, not the backend's answer, so no reply is recorded${tail}`);
  if (status === 124) fail(1, `${name} outlived its lifetime of ${LIFETIME_S} s: no reply is recorded${tail}`);
}

// Runs argv in dir under the guard and `timeout`, and returns its exit and scrubbed log; a process
// the host stopped fails instead (byTheHost), as does a kill at the scope's MemoryMax and a log above
// `bound` (READ_BOUND_BYTES).
async function guarded(dir: string, name: string, argv: string[], bound: number): Promise<Step> {
  const full = ["timeout", "-k", "5", `${LIFETIME_S}s`, ...argv];
  const p = guard() === "systemd-scope"
    ? spawn("systemd-run", [...SCOPE, `--unit=llvm-direct-${name}-${process.pid}-${Date.now()}`, "--", "bash", "-c", body(name), "_", ...full], { cwd: dir, stdio: "ignore" })
    : spawn("bash", ["-c", `ulimit -v ${FALLBACK_VIRTUAL_KIB} || exit 2; ${body(name)}`, "_", ...full], { cwd: dir, stdio: "ignore" });
  await new Promise<void>((resolve) => (p.exitCode !== null || p.signalCode !== null ? resolve() : p.once("exit", () => resolve())));
  const exit = readIn(dir, `${name}.exit`);
  if (exit === null) fail(1, `${name}: the guard ended before its exit was recorded (${guard()})`);
  for (const line of (readIn(dir, `${name}.events`) ?? "").split("\n")) {
    const [key, value] = line.trim().split(/\s+/);
    if (key === "oom_kill" && Number(value) > 0) fail(1, `${name}: the scope's MemoryMax ${SCOPE_MEMORY_MAX} was reached (memory.events oom_kill ${value})`);
  }
  const status = Number(exit.trim());
  const log = scrubLog(`${readIn(dir, `${name}.stdout`, bound) ?? ""}${readIn(dir, `${name}.stderr`, bound) ?? ""}`, dir);
  byTheHost(name, status, log);
  return { exit: status, log };
}

export class LiveBackend implements Backend {
  constructor(
    private tools: Tools, private dir: string,
    private readBound = READ_BOUND_BYTES, // another only to test the bound with small files
  ) {}

  // The build directory is the interpreter's kompiled directory: llvm-kompile-codegen records the
  // directory of the definition it is given as `kompiled_directory` (Metadata.cpp:40,
  // llvm-kompile-codegen main.cpp:142), and the runtime's printer, which prints a term the run logs
  // (the log and trace hooks, runtime/io/logTerm.cpp:33), reads two files there (printer.cpp:211-231,
  // :332-333). syntaxDefinition.kore is the definition whose symbol declarations the printer looks
  // up for every symbol of the printed term, each with the format it prints the symbol by: the
  // leg's logic writes it beside definition.kore before the build (llvm-direct.mts printerSyntax,
  // made through the binding), and the session's key names its bytes. macros.kore is the list of
  // axioms the printer folds back into the term before printing (expand_macros, reversed), a
  // presentation the frontend adds and a KORE text has none of: it is empty, and a term prints as
  // the run made it.
  async build(): Promise<BuildReply> {
    fs.writeFileSync(path.join(this.dir, "macros.kore"), "");
    fs.mkdirSync(path.join(this.dir, "dt"), { recursive: true });
    const matching = await guarded(this.dir, "matching", [this.tools.matching, "definition.kore", HEURISTIC, "dt", THRESHOLD], this.readBound);
    const codegen = await guarded(this.dir, "codegen", [this.tools.kompile, "definition.kore", "dt", "search", "-o", "search", "--"], this.readBound);
    return { matching, codegen, built: codegen.exit === 0 && fs.existsSync(path.join(this.dir, "search")) };
  }

  async run(startKore: string): Promise<RunReply> {
    fs.writeFileSync(path.join(this.dir, "start.kore"), startKore);
    // The stack limit set to RUN_STACK_KIB (where the hard limit allows) and the limit then in force
    // recorded, inside the guard, just before the interpreter replaces the shell (runSignalled).
    const step = await guarded(this.dir, "run", [
      "bash", "-c", `ulimit -s ${RUN_STACK_KIB} 2>/dev/null; ulimit -c 0; ulimit -s > run.stack; exec "$@"`, "_",
      path.join(this.dir, "search"), "start.kore", SEARCH_DEPTH, "end.kore",
    ], this.readBound);
    return { exit: step.exit, output: readIn(this.dir, "end.kore", this.readBound), log: step.log, guard: guard(), stack: readIn(this.dir, "run.stack")?.trim() };
  }
}

// The memory guard the runs of this process were under, once one ran.
export const guardUsed = () => guardKind;

// The limits this host gives every process of the adapter, before any runs: the memory guard
// (guard(): the systemd scope where a user manager starts one, else the RLIMIT_AS fallback) and the
// stack limit the run's interpreter will have (RUN_STACK_KIB where the hard limit allows it, the
// host's limit otherwise, as `ulimit -s` prints it; the processes inherit this process's limits
// under either guard). Both are read where the reply is read (runSignalled), so they are part of
// what a reply means, and they vary with the host: they are in the session's bytes
// (llvm-direct.mts MemoBackend), and a record made under one is never served under another.
export type Limits = { guard: "systemd-scope" | "rlimit-as"; stack: string };
let stackInForce: string | undefined;
export function limits(): Limits {
  if (stackInForce === undefined) {
    const probe = spawnSync("bash", ["-c", `ulimit -s ${RUN_STACK_KIB} 2>/dev/null; ulimit -s`], { encoding: "utf8" });
    const stack = probe.status === 0 ? probe.stdout.trim() : "";
    if (stack === "") fail(1, `the stack limit could not be read (bash exited ${probe.status}): ${probe.stderr}`);
    stackInForce = stack;
  }
  return { guard: guard(), stack: stackInForce };
}
