// Page-side controller: owns the worker, generations, queueing, and
// cancellation. docs-site imports this module and protocol.ts only.
//
// - One build runs per worker. A compile() while one runs is queued; a newer
//   compile() supersedes the queued one, which ends with `cancelled`
//   (reason "superseded").
// - cancel() terminates the worker, ends the running and queued generations
//   with `cancelled` (reason "cancel"), and starts a fresh worker from the same
//   verified assets. Nothing is transferred from the terminated worker, and no
//   event of a cancelled generation is delivered after `cancelled`.
// - A build that ends with a genuine trap (compiler-trap, collector-trap,
//   out-of-memory) replaces the worker before the next build.
//
// Time limit (hook-timeout, HM-60c). A job runs synchronously in the worker:
// a rustc stage today, and a k-rust-wasm run once one is wired in here, whose
// hook calls are synchronous calls into a module's instance (hooks.ts).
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
//   compile. A job that runs k-rust-wasm, of which none is wired in yet, is to
//   take DEFAULT_RUN_TIME_LIMIT_MS when the option is absent.
// - Terminating a worker discards all of its state: its WebAssembly instances
//   and their memories (today rustc's and the collector's; once runs come here,
//   k-rust-wasm's with its backend, and the hook modules it compiled, validated
//   and registered), its VFS, and its Web Locks lease. The replacement is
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
   * null for none. When it is absent, a compile has no limit, and a job that
   * runs k-rust-wasm (none yet) has DEFAULT_RUN_TIME_LIMIT_MS. A number must
   * be an integer from 1 to MAX_TIME_LIMIT_MS. setTimeout fires at once for a
   * delay it cannot represent, which would stop every job immediately.
   */
  timeLimitMs?: number | null;
}

/**
 * The default wall-clock limit of a job that runs k-rust-wasm: two minutes.
 * No such job exists yet. When one is wired into the worker, it takes this
 * limit when KrsCompilerOptions.timeLimitMs is absent; a compile never does.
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

// The limit of a compile job: today's only kind of job, and unlimited unless the
// option sets a limit.
function timeLimitOf(option: number | null | undefined): number | null {
  if (option === undefined || option === null) return null;
  if (!Number.isInteger(option) || option < 1 || option > MAX_TIME_LIMIT_MS) {
    throw new RangeError(`timeLimitMs must be null or an integer from 1 to ${MAX_TIME_LIMIT_MS}, not ${option}`);
  }
  return option;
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

interface Job {
  request: CompileRequest;
  channel: EventChannel;
  /** The job's time limit, armed once it is posted to a ready worker. */
  timer: ReturnType<typeof setTimeout> | null;
  /** The stage of the last `progress` start received, for the stop's report. */
  stage: Stage | null;
}

interface WorkerSlot {
  worker: Worker;
  ready: Promise<void>;
}

export class KrsCompiler {
  private readonly pack: PackManifest;
  private readonly assets: VerifiedAssets | StoredAssets;
  private readonly options: KrsCompilerOptions;
  private readonly timeLimitMs: number | null;
  private slot: WorkerSlot;
  private generation = 0;
  private running: Job | null = null;
  private queued: Job | null = null;
  private disposed = false;
  /** Number of workers started (1 + replacements); observable for tests. */
  workersStarted = 0;

  private constructor(pack: PackManifest, assets: VerifiedAssets | StoredAssets, options: KrsCompilerOptions) {
    this.pack = pack;
    this.assets = assets;
    this.options = options;
    this.timeLimitMs = timeLimitOf(options.timeLimitMs);
    this.slot = this.spawn();
  }

  /**
   * `assets` is either the verified bytes (cloned into every worker) or a
   * StoredAssets description (each worker reads and verifies the bytes from
   * the store; only the compiled modules are cloned).
   */
  static async create(pack: PackManifest, assets: VerifiedAssets | StoredAssets, options: KrsCompilerOptions): Promise<KrsCompiler> {
    const compiler = new KrsCompiler(pack, assets, options);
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
    const init: ToWorker = "store" in this.assets
      ? { type: "init-stored", protocol: WORKER_PROTOCOL, pack: this.pack, stored: this.assets, ...lease }
      : { type: "init", protocol: WORKER_PROTOCOL, pack: this.pack, assets: this.assets, ...lease };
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
      if (event.generation !== job.request.generation) return;
      if (event.type === "progress" && event.state === "start") job.stage = event.stage;
      job.channel.push(event);
      return;
    }
    if (message.type === "done" && message.generation === job.request.generation) {
      disarm(job);
      job.channel.close();
      this.running = null;
      if (message.replaceWorker) this.replaceWorker();
      this.startNext();
    }
  }

  private onWorkerCrash(text: string): void {
    const job = this.running;
    if (job !== null) {
      disarm(job);
      job.channel.push({
        type: "failure",
        generation: job.request.generation,
        stage: "assets",
        code: "compiler-trap",
        message: `worker crashed: ${text}`,
        diagnostics: [],
      });
      job.channel.close();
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
          const message: ToWorker = { type: "compile", request: job.request };
          slot.worker.postMessage(message);
          this.arm(job, slot);
        }
      },
      (error: unknown) => {
        if (this.running !== job) return;
        disarm(job);
        job.channel.push({
          type: "failure",
          generation: job.request.generation,
          stage: "assets",
          code: "pack-integrity",
          message: `worker did not initialize: ${String(error)}`,
          diagnostics: [],
        });
        job.channel.close();
        this.running = null;
      },
    );
  }

  // The job's clock, from the post of its `compile` to `slot`'s worker. When it
  // fires while the job still runs there, the worker is ended and replaced, and
  // the job ends with a time stop ("Time limit" above).
  private arm(job: Job, slot: WorkerSlot): void {
    const limitMs = this.timeLimitMs;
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
      job.channel.push({
        type: "stopped",
        generation: job.request.generation,
        resource: "time",
        limitMs,
        elapsedMs,
        ...(job.stage === null ? {} : { stage: job.stage }),
      });
      job.channel.close();
      this.startNext();
    }, limitMs);
  }

  compile(request: Omit<CompileRequest, "generation">): AsyncIterable<CompileEvent> {
    const channel = new EventChannel();
    const job: Job = { request: { ...request, generation: ++this.generation }, channel, timer: null, stage: null };
    if (this.disposed) {
      channel.push({ type: "cancelled", generation: job.request.generation, reason: "disposed" });
      channel.close();
      return channel;
    }
    if (this.queued !== null) {
      this.queued.channel.push({ type: "cancelled", generation: this.queued.request.generation, reason: "superseded" });
      this.queued.channel.close();
    }
    this.queued = job;
    this.startNext();
    return channel;
  }

  /** The generation most recently handed out. */
  get currentGeneration(): number {
    return this.generation;
  }

  private cancelAll(reason: "cancel" | "disposed"): void {
    for (const job of [this.running, this.queued]) {
      if (job === null) continue;
      disarm(job);
      job.channel.push({ type: "cancelled", generation: job.request.generation, reason });
      job.channel.close();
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
