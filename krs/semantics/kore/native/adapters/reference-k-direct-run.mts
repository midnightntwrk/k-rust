// reference-k-direct's run side: the reference tools (tools(), the pin's kore-rpc and kore-exec)
// and the live backend that runs them under the memory guard's limits, with the shape of each
// reply. It is what shapes each backend call's reply on this host, so it and reference-k.pin are
// the leg's `calls.identity` (FLOW.toml): a change here re-keys every call record. What shapes a
// reply and varies with the host, the memory guard and the stack limit (limits()), is in each
// session's bytes instead. The leg's logic
// (reference-k-direct.mts) builds each call and reads each reply, and is run live on every compare.

import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as net from "node:net";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { Unavailable } from "./calls.mts";

export { Unavailable };

export const DEPTH = 100000; // FLOW.toml's [budget] max_depth: the search's step bound
export const LIFETIME_S = 300; // each reference process's lifetime, the proposed row's time_ms; never an answer
// The most bytes of one file a process wrote that the adapter reads into memory whole (readIn):
// kore-exec's final.kore, its stderr, the server's log of a refusal. A reply is interpreted whole
// (the binding reads final.kore as one pattern, the leg's logic reads a log whole), so a part of a
// file is no reply, and the file is read whole or not at all. A file above the bound fails the call,
// as a stop at LIFETIME_S does: it is the adapter's limit, never the backend's answer about its
// input, so no reply is recorded. 64 MiB is about a thousand times the largest reply recorded by
// 2026-12-03 (50 KB). A log read only for its end (memoryHalt, byTheHost) is read by its last bytes
// instead (tailOf, HALT_WINDOW_BYTES), and never read whole.
export const READ_BOUND_BYTES = 64 * 1024 * 1024;
// The end of a process's stdout and of its stderr in which memoryHalt looks for the GHC heap
// bound's report (`Heap exhausted`, `heap overflow`), whatever the size of the log before it. A
// report followed by more than the window in its stream is not found: the process is then read by
// its exit as any other, a server's exit before it listens as its refusal (open), kore-exec's exit
// as its reply (search).
export const HALT_WINDOW_BYTES = 1024 * 1024;
export const GHCRTS = "-N1 -M8G";
export const SCOPE_MEMORY_MAX = "16G";
export const FALLBACK_VIRTUAL_KIB = 25165824;
export const PORT_WAIT_MS = 120000;
export const native = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
export const repository = path.resolve(native, "../../../..");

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

export class Failure extends Error {
  constructor(readonly code: number, message: string) {
    super(message);
  }
}
export function fail(code: number, message: string): never {
  throw new Failure(code, message);
}

// ---------------------------------------------------------------------------------------------
// The live backend: kore-rpc and kore-exec under the memory guard's limits.

export interface Tools {
  rpc: string;
  exec: string;
}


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

// The last `bytes` bytes of a file a process wrote in dir, decoded, or "" where it is absent. They
// are read by their position, so a log of any size costs the adapter only them; a character cut at
// the window's start decodes as U+FFFD.
export function tailOf(dir: string, f: string, bytes: number): string {
  const file = path.join(dir, f);
  if (!fs.existsSync(file)) return "";
  const fd = fs.openSync(file, "r");
  try {
    const size = fs.fstatSync(fd).size;
    const length = Math.min(size, bytes);
    const buffer = Buffer.alloc(length);
    let read = 0;
    while (read < length) {
      const n = fs.readSync(fd, buffer, read, length - read, size - length + read);
      if (n === 0) break;
      read += n;
    }
    return buffer.subarray(0, read).toString("utf8");
  } finally {
    fs.closeSync(fd);
  }
}

// The end of a process's log, at most `chars` long: stderr's end, after stdout's where stderr is
// shorter, as the end of stdout then stderr; for a failure's message, never a reply.
function logTail(dir: string, name: string, chars: number): string {
  const err = tailOf(dir, `${name}.stderr`, chars);
  const out = err.length < chars ? tailOf(dir, `${name}.stdout`, chars) : "";
  return `${out}${err}`.slice(-chars);
}

// The heap bound a recorded process reached, if any; a kill at the scope's MemoryMax fails the run.
// Only the end of each log is read for the heap bound's report (HALT_WINDOW_BYTES).
export function memoryHalt(dir: string, name: string, window = HALT_WINDOW_BYTES): Halt | null {
  const events = readIn(dir, `${name}.events`);
  if (events !== null) {
    for (const line of events.split("\n")) {
      const [key, value] = line.trim().split(/\s+/);
      if (key === "oom_kill" && Number(value) > 0) fail(1, `${name}: the scope's MemoryMax ${SCOPE_MEMORY_MAX} was reached (memory.events oom_kill ${value})`);
    }
  }
  const log = `${tailOf(dir, `${name}.stdout`, window)}${tailOf(dir, `${name}.stderr`, window)}`;
  if (log.includes("heap overflow") || log.includes("Heap exhausted")) return { halt: "heap", detail: `the GHC heap bound was reached (GHCRTS=${GHCRTS})` };
  return null;
}

// The signal a recorded status reports, if any. The guard's shell records `wait`'s status, which for
// a child ended by a signal is 128 plus the signal's number; `timeout` passes its child's death on
// by dying of the same signal. kore-rpc's and kore-exec's own failure statuses are below 128, or
// GHC's 251 at the heap bound (memoryHalt), which is no signal's (128 + 123), so a status that is
// 128 plus a signal's number is read as that signal's, named by its first name (SIGABRT, not its
// alias SIGIOT).
const SIGNAL_NAMES = new Map<number, string>();
for (const [name, n] of Object.entries(os.constants.signals)) if (!SIGNAL_NAMES.has(n)) SIGNAL_NAMES.set(n, name);
export function signalOf(status: number): string | null {
  return status > 128 ? SIGNAL_NAMES.get(status - 128) ?? null : null;
}

// A recorded process that ended by the host rather than by its own exit fails the call, which then
// gives no reply, so kink records none (calls.mts): a death by a signal (the kernel's OOM killer's
// SIGKILL, a guard's or an operator's kill, a fault under this host's limits) or a stop at
// LIFETIME_S (`timeout`'s 124). Neither is the backend's answer about its input, and a write-once
// record of one would be served on every later compare. The failure names the signal and keeps the
// end of the process's log (logTail; the rest of the log is not read).
// Every signal is the host's here, SIGABRT and SIGSEGV (134, 139) included, and a death by one that
// recurs at every run of the same call fails it in the same way: no reply is recorded, so each fill
// makes the call again. llvm-direct-run.mts differs: its HOST_STOPS leaves 134 and 139 out, so such
// a death is recorded as the reply, and its leg reads it (codegenSignalled, runSignalled), while
// reference-k-direct.mts has no reading of a reference process's SIGABRT or SIGSEGV.
export function byTheHost(dir: string, name: string, what: string, status: number) {
  const tail = () => {
    const log = logTail(dir, name, 4000);
    return log ? `:\n${log}` : "";
  };
  const signal = signalOf(status);
  if (signal !== null) fail(1, `${what} died by ${signal} (status ${status}): a host failure, not the backend's answer, so no reply is recorded${tail()}`);
  if (status === 124) fail(1, `${what} outlived its lifetime of ${LIFETIME_S} s${tail()}`);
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
    private readBound = READ_BOUND_BYTES, // another only to test the bound with small files
  ) {}


  async open(): Promise<Opened> {
    // Under `timeout` at LIFETIME_S, as kore-exec is: the server's scope is not the adapter's, so a
    // stop of the adapter by kink's time_ms would otherwise leave it running.
    this.server = startGuarded(this.dir, "server", [
      "timeout", "-k", "5", `${LIFETIME_S}s`, this.tools.rpc, this.definition, "--module", this.module, "--server-port", "0",
    ]);
    const started = Date.now();
    for (;;) {
      if (readIn(this.dir, "server.exit") !== null || this.server.exitCode !== null || this.server.signalCode !== null) {
        await exited(this.server);
        const halt = memoryHalt(this.dir, "server");
        if (halt) return halt;
        const status = readIn(this.dir, "server.exit")?.trim();
        if (!status) {
          const how = this.server.signalCode !== null ? `by ${this.server.signalCode}` : `with status ${this.server.exitCode}`;
          fail(1, `the reference server's guard ended ${how} before the server's exit was recorded (${guard()}): no reply`);
        }
        // Only an exit with a status of the server's own is its refusal; a death by a signal or a
        // stop at LIFETIME_S is the host's, and gives no reply (byTheHost).
        byTheHost(this.dir, "server", "the reference server, loading DEF,", Number(status));
        // Scrubbed (scrubLog), so the recorded reason is the same at every run.
        const log = scrubLog(`${readIn(this.dir, "server.stdout", this.readBound) ?? ""}${readIn(this.dir, "server.stderr", this.readBound) ?? ""}`, this.dir, "kore-rpc");
        return { refused: log || `the server exited ${status} before it listened` };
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
      fail(1, `the reference server ended during ${method}:\n${tailOf(this.dir, "server.stderr", 4000)}`);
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
    byTheHost(this.dir, "exec", "kore-exec's search", Number(exit.trim()));
    return {
      exit: Number(exit.trim()), output: readIn(this.dir, "final.kore", this.readBound),
      stderr: scrubLog(readIn(this.dir, "exec.stderr", this.readBound) ?? "", this.dir, "kore-exec"),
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


// The memory guard the runs of this process were under, once one ran.
export const guardUsed = () => guardKind;

// The limits this host gives every reference process, before any runs: the memory guard (guard():
// the systemd scope where a user manager starts one, else the RLIMIT_AS fallback) and the stack
// limit, the host's own as `ulimit -s` prints it (no process here sets one; they inherit this
// process's limits under either guard). A server that exits with a status of its own before it
// listens is read as the backend's refusal (`refused`), a search's exit and log are read, and an
// allocation the address-space limit refuses or a stack the limit cuts can end either with such a
// status; a kill at the scope's MemoryMax, any other death by a signal and a stop at LIFETIME_S fail
// the call instead (memoryHalt, byTheHost). So both are part of what a reply means, and they vary
// with the host: they are in every session's bytes (reference-k-direct.mts MemoBackend), and a
// record made under one is never served under another.
// GHC's own bound on a Haskell thread's stack, the RTS's -K, is not keyed, and needs no key: GHCRTS
// does not set it, so it is the RTS default, 80% of the host's physical memory, which varies with
// the host. A Haskell thread's stack is chunks of the GHC heap, so a stack that grows reaches the
// heap bound -M8G (GHCRTS, a constant of this file and so of calls.identity) before -K wherever the
// host has more than 10 GiB of physical memory, and the keyed guard (RLIMIT_AS at 24 GiB, or the
// scope's MemoryMax of 16 GiB) is below -K wherever it has more than 30 GiB (20 GiB under the
// scope). On such a host -K never ends a process first, so no reply depends on it; `stack` here
// is the C stack limit (`ulimit -s`), a different bound.
export type Limits = { guard: "systemd-scope" | "rlimit-as"; stack: string };
let stackInForce: string | undefined;
export function limits(): Limits {
  if (stackInForce === undefined) {
    const probe = spawnSync("bash", ["-c", "ulimit -s"], { encoding: "utf8" });
    const stack = probe.status === 0 ? probe.stdout.trim() : "";
    if (stack === "") fail(1, `the stack limit could not be read (bash exited ${probe.status}): ${probe.stderr}`);
    stackInForce = stack;
  }
  return { guard: guard(), stack: stackInForce };
}
