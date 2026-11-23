// Page-side controller: owns the worker, generations, queueing, and
// cancellation. docs-site imports this module and protocol.ts only.
//
// - A job is a build (compile()) or a run (run(), on the krs bundle named by
//   KrsCompilerOptions.run; KrsCompiler.createRunner makes a controller that
//   only runs, with no pack).
// - One job runs per worker. A job submitted while one runs is queued; a newer
//   job supersedes the queued one, which ends with `cancelled`
//   (reason "superseded").
// - cancel() terminates the worker, ends the running and queued generations
//   with `cancelled` (reason "cancel"), and starts a fresh worker from the same
//   verified assets. Nothing is transferred from the terminated worker, and no
//   event of a cancelled generation is delivered after `cancelled`.
// - A build that ends with a genuine trap (compiler-trap, collector-trap,
//   out-of-memory) replaces the worker before the next build.
//
// Time limit (hook-timeout, HM-60c). A job runs synchronously in the worker:
// a rustc stage, or a k-rust-wasm run (run.ts), whose hook calls are
// synchronous calls into a module's instance (hooks.ts).
// Nothing inside the worker can end a synchronous call, so the limit is
// enforced here, on the page:
// - A job's clock starts when its `compile` message is posted to a worker that
//   reported `ready`. A worker's start-up, and a replacement worker's, is not
//   counted against the job.
// - If the job has not ended when its clock reaches the limit, the worker is
//   terminated and replaced, and the job ends with `stopped` (resource
//   "time"). That is a stop, not a failure and not a cancellation. A queued job
//   then runs in the replacement worker with a full limit of its own.
// - The page cannot see what the job was doing when the limit fell, so the
//   stop names no hook or module. Inside a hook call or not, it is the job's
//   time that ran out. The worker never replies "time" to a hook call itself
//   (hook-module reply 0x03 0x02): a call that does not end never replies.
// - The limit is KrsCompilerOptions.timeLimitMs, for every job; null means
//   none. When the option is absent, a compile has no limit: nothing recorded
//   bounds a cold in-browser rustc and collector compile (the docs-lesson
//   harness allows one 300 s), so a default would risk stopping an ordinary
//   compile. A run takes DEFAULT_RUN_TIME_LIMIT_MS when the option is absent.
// - Terminating a worker discards all of its state: its WebAssembly instances
//   and their memories (rustc's and the collector's; k-rust-wasm's with its
//   backend, and the hook modules it validated, instrumented, compiled and
//   registered), its VFS, and its Web Locks lease. The replacement is
//   initialized from the same `init` (the same assets and lease), so the next
//   job sees what the first job of a newly created KrsCompiler sees. Nothing of
//   the stopped job carries over. State that a later job depends on must
//   therefore be part of `init`, which spawn() replays, and never something a
//   worker holds because an earlier job left it.
// - Between the termination and the replacement taking the lease, the
//   namespace is unleased for a moment, the same window cancel() has.

import {
  type CompileEvent,
  type CompileRequest,
  type FromWorker,
  type PackManifest,
  type RunBundle,
  type RunEvent,
  type RunRequest,
  type Stage,
  type StoredAssets,
  type ToWorker,
  type VerifiedAssets,
  WORKER_PROTOCOL,
} from "./protocol.ts";

/** The asset loader (hash verification + one module compile per page), re-exported for docs-site. */
export { loadVerifiedAssets, PackIntegrityError } from "./pack.ts";
/** The release cache; PackCache.storedAssets lets workers read verified assets themselves. */
export {
  type CacheEvent,
  InstalledRelease,
  PackCache,
  PackCacheError,
  packFailureEvent,
  type ReleasePreview,
} from "./pack-cache.ts";

export interface KrsCompilerOptions {
  /** Creates the module worker (the bundle location differs between hosts). */
  createWorker: () => Worker;
  /**
   * Web Locks lease each worker holds (shared) for its lifetime, e.g.
   * InstalledRelease.lease: PackCache.cleanup() never deletes the namespace of
   * a pack while a worker built from it is alive.
   */
  lease?: string;
  /**
   * A job's wall-clock limit in milliseconds (see "Time limit" above), or
   * null for none. When it is absent, a compile has no limit, and a run has
   * DEFAULT_RUN_TIME_LIMIT_MS. A number must be an integer from 1 to
   * MAX_TIME_LIMIT_MS. setTimeout fires at once for a delay it cannot
   * represent, which would stop every job immediately.
   */
  timeLimitMs?: number | null;
  /**
   * The krs bundle runs use. Every worker loads it in its `init` (run.ts), so
   * a replacement worker has it again; run() needs it.
   */
  run?: RunBundle;
}

/**
 * The default wall-clock limit of a job that runs k-rust-wasm (run()): two
 * minutes, when KrsCompilerOptions.timeLimitMs is absent; a compile never
 * takes it.
 * It is a backstop for a run that does not end, such as a hook call that
 * loops, or a run of a definition that does not terminate and has no depth
 * bound. It is not a budget. A hook's stop should normally come from fuel
 * (HM-60b) or the memory cap, which the module's own execution determines;
 * how far a run gets in a given time depends on the machine. The value is a
 * judgement, not a measurement.
 */
export const DEFAULT_RUN_TIME_LIMIT_MS = 120_000;

/** The largest delay setTimeout represents (2^31 - 1 ms, about 24.8 days). */
export const MAX_TIME_LIMIT_MS = 2 ** 31 - 1;

/** The kinds of job, which differ in their default time limit. */
type JobKind = "compile" | "run";

// The option, checked: absent, null, or an integer the timer represents.
function checkedTimeLimit(option: number | null | undefined): number | null | undefined {
  if (option === undefined || option === null) return option;
  if (!Number.isInteger(option) || option < 1 || option > MAX_TIME_LIMIT_MS) {
    throw new RangeError(`timeLimitMs must be null or an integer from 1 to ${MAX_TIME_LIMIT_MS}, not ${option}`);
  }
  return option;
}

// The limit of a job of `kind` under the checked option: the option when it is
// given (null for none); when it is absent, none for a compile and
// DEFAULT_RUN_TIME_LIMIT_MS for a run.
function timeLimitOf(kind: JobKind, option: number | null | undefined): number | null {
  if (option !== undefined) return option;
  return kind === "run" ? DEFAULT_RUN_TIME_LIMIT_MS : null;
}

/** Push-based async iterable with an explicit end. */
class EventChannel implements AsyncIterable<CompileEvent> {
  private buffer: CompileEvent[] = [];
  private waiting: ((result: IteratorResult<CompileEvent>) => void) | null = null;
  closed = false;

  push(event: CompileEvent): void {
    if (this.closed) return;
    if (this.waiting) {
      const resolve = this.waiting;
      this.waiting = null;
      resolve({ value: event, done: false });
    } else {
      this.buffer.push(event);
    }
  }

  close(): void {
    if (this.closed) return;
    this.closed = true;
    if (this.waiting) {
      const resolve = this.waiting;
      this.waiting = null;
      resolve({ value: undefined, done: true });
    }
  }

  [Symbol.asyncIterator](): AsyncIterator<CompileEvent> {
    return {
      next: () => {
        const event = this.buffer.shift();
        if (event !== undefined) return Promise.resolve({ value: event, done: false });
        if (this.closed) return Promise.resolve({ value: undefined, done: true });
        return new Promise((resolve) => {
          this.waiting = resolve;
        });
      },
    };
  }
}

/** The events every kind of job can end with, which the controller itself emits. */
type ControllerEnd = Extract<CompileEvent, { type: "cancelled" | "stopped" }>;

interface Job {
  kind: JobKind;
  generation: number;
  /** The message that starts the job in a ready worker. */
  start: ToWorker;
  /** Delivers one of the job's events; nothing is delivered after `close`. */
  push(event: CompileEvent | RunEvent): void;
  /** Ends the job's delivery (a compile's channel closes; a run that got no event gets an error). */
  close(): void;
  /** Reports that the job could not run or its worker died (a compile's failure, a run's error). */
  fail(code: "compiler-trap" | "pack-integrity", message: string): void;
  /** The job's time limit, armed once it is posted to a ready worker. */
  timer: ReturnType<typeof setTimeout> | null;
  /** The stage of the last `progress` start received, for the stop's report. */
  stage: Stage | null;
}

function compileJob(request: CompileRequest, channel: EventChannel): Job {
  return {
    kind: "compile",
    generation: request.generation,
    start: { type: "compile", request },
    push: (event) => channel.push(event as CompileEvent),
    close: () => channel.close(),
    fail: (code, message) =>
      channel.push({ type: "failure", generation: request.generation, stage: "assets", code, message, diagnostics: [] }),
    timer: null,
    stage: null,
  };
}

function runJob(request: RunRequest, settle: (event: RunEvent) => void): Job {
  let settled = false;
  const deliver = (event: RunEvent) => {
    if (settled) return;
    settled = true;
    settle(event);
  };
  return {
    kind: "run",
    generation: request.generation,
    start: { type: "run", request },
    push: (event) => deliver(event as RunEvent),
    close: () => deliver({ type: "error", generation: request.generation, message: "the worker ended the run without an outcome" }),
    fail: (_code, message) => deliver({ type: "error", generation: request.generation, message }),
    timer: null,
    stage: null,
  };
}

interface WorkerSlot {
  worker: Worker;
  ready: Promise<void>;
}

export class KrsCompiler {
  /** The pack builds use; null for a controller that only runs (createRunner). */
  private readonly compileAssets: { pack: PackManifest; assets: VerifiedAssets | StoredAssets } | null;
  private readonly options: KrsCompilerOptions;
  /** KrsCompilerOptions.timeLimitMs, checked; timeLimitOf gives each job's limit. */
  private readonly timeLimitOption: number | null | undefined;
  private slot: WorkerSlot;
  private generation = 0;
  private running: Job | null = null;
  private queued: Job | null = null;
  private disposed = false;
  /** Number of workers started (1 + replacements); observable for tests. */
  workersStarted = 0;

  private constructor(
    compileAssets: { pack: PackManifest; assets: VerifiedAssets | StoredAssets } | null,
    options: KrsCompilerOptions,
  ) {
    this.compileAssets = compileAssets;
    this.options = options;
    this.timeLimitOption = checkedTimeLimit(options.timeLimitMs);
    this.slot = this.spawn();
  }

  /**
   * `assets` is either the verified bytes (cloned into every worker) or a
   * StoredAssets description (each worker reads and verifies the bytes from
   * the store; only the compiled modules are cloned).
   */
  static async create(pack: PackManifest, assets: VerifiedAssets | StoredAssets, options: KrsCompilerOptions): Promise<KrsCompiler> {
    const compiler = new KrsCompiler({ pack, assets }, options);
    await compiler.slot.ready;
    return compiler;
  }

  /**
   * A controller whose workers only run, on the bundle `options.run`: no pack
   * is loaded, so compile() ends with a failure. It resolves once the first
   * worker has loaded the bundle.
   */
  static async createRunner(options: KrsCompilerOptions & { run: RunBundle }): Promise<KrsCompiler> {
    const compiler = new KrsCompiler(null, options);
    await compiler.slot.ready;
    return compiler;
  }

  private spawn(): WorkerSlot {
    this.workersStarted += 1;
    const worker = this.options.createWorker();
    const ready = new Promise<void>((resolve, reject) => {
      worker.onmessage = (event: MessageEvent<FromWorker>) => {
        const message = event.data;
        if (message.type === "ready") resolve();
        else if (message.type === "init-error") reject(new Error(message.message));
        else if (this.slot?.worker === worker) this.onWorkerMessage(message);
      };
      worker.onerror = (event) => {
        const text = (event as ErrorEvent).message ?? "worker error";
        reject(new Error(text));
        if (this.slot?.worker === worker) this.onWorkerCrash(text);
      };
    });
    const lease = this.options.lease ? { lease: this.options.lease } : {};
    const run = this.options.run;
    const compile = this.compileAssets;
    let init: ToWorker;
    if (compile === null) {
      if (run === undefined) throw new Error("a controller without a pack needs KrsCompilerOptions.run");
      init = { type: "init-run", protocol: WORKER_PROTOCOL, run, ...lease };
    } else {
      const bundle = run === undefined ? {} : { run };
      init = "store" in compile.assets
        ? { type: "init-stored", protocol: WORKER_PROTOCOL, pack: compile.pack, stored: compile.assets, ...lease, ...bundle }
        : { type: "init", protocol: WORKER_PROTOCOL, pack: compile.pack, assets: compile.assets, ...lease, ...bundle };
    }
    worker.postMessage(init);
    return { worker, ready };
  }

  private replaceWorker(): void {
    this.slot.worker.terminate();
    this.slot = this.spawn();
  }

  private onWorkerMessage(message: FromWorker): void {
    const job = this.running;
    if (job === null) return;
    if (message.type === "event") {
      const event = message.event;
      if (event.generation !== job.generation || job.kind !== "compile") return;
      if (event.type === "progress" && event.state === "start") job.stage = event.stage;
      job.push(event);
      return;
    }
    if (message.type === "run-event") {
      const event = message.event;
      if (event.generation !== job.generation || job.kind !== "run") return;
      job.push(event);
      return;
    }
    if (message.type === "done" && message.generation === job.generation) {
      disarm(job);
      job.close();
      this.running = null;
      if (message.replaceWorker) this.replaceWorker();
      this.startNext();
    }
  }

  private onWorkerCrash(text: string): void {
    const job = this.running;
    if (job !== null) {
      disarm(job);
      job.fail("compiler-trap", `worker crashed: ${text}`);
      job.close();
      this.running = null;
    }
    this.replaceWorker();
    this.startNext();
  }

  private startNext(): void {
    if (this.running !== null || this.queued === null || this.disposed) return;
    const job = this.queued;
    this.queued = null;
    this.running = job;
    const slot = this.slot;
    slot.ready.then(
      () => {
        if (this.running === job && this.slot === slot) {
          slot.worker.postMessage(job.start);
          this.arm(job, slot);
        }
      },
      (error: unknown) => {
        if (this.running !== job) return;
        disarm(job);
        job.fail("pack-integrity", `worker did not initialize: ${String(error)}`);
        job.close();
        this.running = null;
      },
    );
  }

  // The job's clock, from the post of its `compile` to `slot`'s worker. When it
  // fires while the job still runs there, the worker is ended and replaced, and
  // the job ends with a time stop ("Time limit" above).
  private arm(job: Job, slot: WorkerSlot): void {
    const limitMs = timeLimitOf(job.kind, this.timeLimitOption);
    if (limitMs === null) return;
    const started = performance.now();
    job.timer = setTimeout(() => {
      job.timer = null;
      if (this.running !== job || this.slot !== slot) return;
      const elapsedMs = performance.now() - started;
      this.running = null;
      // Terminated first, so that the worker does nothing more for this job.
      // Whatever it posted earlier and the page has not handled yet is dropped,
      // because it comes from a worker that is no longer the slot's.
      this.replaceWorker();
      const stopped: ControllerEnd = {
        type: "stopped",
        generation: job.generation,
        resource: "time",
        limitMs,
        elapsedMs,
        ...(job.stage === null ? {} : { stage: job.stage }),
      };
      job.push(stopped);
      job.close();
      this.startNext();
    }, limitMs);
  }

  compile(request: Omit<CompileRequest, "generation">): AsyncIterable<CompileEvent> {
    const channel = new EventChannel();
    this.submit(compileJob({ ...request, generation: ++this.generation }, channel));
    return channel;
  }

  /**
   * Runs one backend operation on the bundle KrsCompilerOptions.run names,
   * under the run time limit ("Time limit" above). Resolves with how it ended:
   * a result, an error, a cancellation, or a time stop; never rejects.
   */
  run(request: Omit<RunRequest, "generation">): Promise<RunEvent> {
    return new Promise((resolve) => {
      const generation = ++this.generation;
      if (this.options.run === undefined && !this.disposed) {
        resolve({ type: "error", generation, message: "this controller has no bundle to run (KrsCompilerOptions.run)" });
        return;
      }
      this.submit(runJob({ ...request, generation }, resolve));
    });
  }

  // Queues `job`, superseding a queued one, or ends it at once when disposed.
  private submit(job: Job): void {
    if (this.disposed) {
      job.push({ type: "cancelled", generation: job.generation, reason: "disposed" });
      job.close();
      return;
    }
    if (this.queued !== null) {
      this.queued.push({ type: "cancelled", generation: this.queued.generation, reason: "superseded" });
      this.queued.close();
    }
    this.queued = job;
    this.startNext();
  }

  /** The generation most recently handed out. */
  get currentGeneration(): number {
    return this.generation;
  }

  private cancelAll(reason: "cancel" | "disposed"): void {
    for (const job of [this.running, this.queued]) {
      if (job === null) continue;
      disarm(job);
      job.push({ type: "cancelled", generation: job.generation, reason });
      job.close();
    }
    this.running = null;
    this.queued = null;
  }

  cancel(): void {
    if (this.disposed) return;
    const hadWork = this.running !== null || this.queued !== null;
    this.cancelAll("cancel");
    if (hadWork) this.replaceWorker();
  }

  dispose(): void {
    if (this.disposed) return;
    this.cancelAll("disposed");
    this.disposed = true;
    this.slot.worker.terminate();
  }
}

function disarm(job: Job): void {
  if (job.timer === null) return;
  clearTimeout(job.timer);
  job.timer = null;
}
