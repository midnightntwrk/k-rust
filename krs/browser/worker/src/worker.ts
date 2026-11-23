// Dedicated module worker entry: receives the verified assets once (or reads
// them from the pack's Cache Storage namespace, pack-cache.ts), and loads the
// krs bundle runs use when `init` names one (run.ts), then runs one job at a
// time, a build or a run, and posts its events. The controller owns
// generations, queueing, and cancellation (Worker.terminate()).
//
// Time limit (hook-timeout, HM-60c): this worker takes no part in it. A job
// runs here synchronously, and so does every hook call (hooks.ts), so no timer
// or message of this worker could act while one runs. The controller ends a
// job that overruns its limit by terminating this worker (controller.ts,
// "Time limit"). Everything this worker holds goes with it, so a later job may
// rely only on what `init` recreates, never on what an earlier job left here.

import { readStoredAssets } from "./pack-cache.ts";
import { createPipelineContext, type PipelineContext, runBuild } from "./pipeline.ts";
import { type FromWorker, type RunRequest, type ToWorker, WORKER_PROTOCOL } from "./protocol.ts";
import { Runner } from "./run.ts";

interface WorkerScope {
  onmessage: ((event: MessageEvent<ToWorker>) => void) | null;
  postMessage(message: FromWorker): void;
}
const scope = globalThis as unknown as WorkerScope;

let context: PipelineContext | null = null;
/** The bundle's backend, when `init` names a bundle: loaded before `ready`, like the pack. */
let runner: Runner | null = null;
let initialized = false;
let busy = false;

/** Chromium exposes performance.memory in workers; other hosts return null. */
function memoryProbe(): Record<string, number> | null {
  const memory = (performance as unknown as { memory?: { usedJSHeapSize: number; totalJSHeapSize: number } }).memory;
  return memory ? { usedJSHeapSize: memory.usedJSHeapSize, totalJSHeapSize: memory.totalJSHeapSize } : null;
}

/**
 * Takes the pack lease (shared Web Lock, held until the worker is terminated)
 * when one is requested, then runs `start`. The lease is taken first so that
 * PackCache.cleanup() cannot delete a namespace the worker is about to read.
 */
function withLease(lease: string | undefined, start: () => Promise<void>): void {
  const fail = (error: unknown) =>
    scope.postMessage({ type: "init-error", message: String(error instanceof Error ? error.message : error) });
  const ready = () => scope.postMessage({ type: "ready", protocol: WORKER_PROTOCOL });
  if (lease === undefined) {
    start().then(ready, fail);
    return;
  }
  const locks = (globalThis.navigator as Navigator | undefined)?.locks;
  if (!locks) {
    fail(`lease ${lease} requested but Web Locks are unavailable`);
    return;
  }
  // Held until the worker is terminated; the browser releases a context's locks when it goes away.
  void locks.request(lease, { mode: "shared" }, () => {
    start().then(ready, fail);
    return new Promise<never>(() => {});
  });
}

scope.onmessage = (event) => {
  const message = event.data;
  if (message.type === "init" || message.type === "init-stored" || message.type === "init-run") {
    if (message.protocol !== WORKER_PROTOCOL) {
      scope.postMessage({ type: "init-error", message: `worker protocol ${WORKER_PROTOCOL}, controller ${message.protocol}` });
      return;
    }
    withLease(message.lease, async () => {
      if (message.type !== "init-run") {
        const assets = message.type === "init" ? message.assets : await readStoredAssets(message.pack, message.stored);
        context = createPipelineContext(message.pack, assets);
      }
      if (message.run !== undefined) runner = await Runner.open(message.run);
      initialized = true;
    });
    return;
  }
  if (message.type === "run") {
    run(message.request);
    return;
  }
  if (message.type === "compile") {
    const generation = message.request.generation;
    if (context === null || busy) {
      const message =
        busy ? "worker received a build while busy"
        : initialized ? "worker was initialized without a pack, so it runs but does not build"
        : "worker received a build before init";
      scope.postMessage({
        type: "event",
        event: {
          type: "failure",
          generation,
          stage: "assets",
          code: "protocol-mismatch",
          message,
          diagnostics: [],
        },
      });
      scope.postMessage({ type: "done", generation, replaceWorker: context === null && !initialized });
      return;
    }
    busy = true;
    void runBuild(context, message.request, {
      emit: (compileEvent) => scope.postMessage({ type: "event", event: compileEvent }),
      memory: memoryProbe,
    }).then(
      (result) => {
        busy = false;
        scope.postMessage({ type: "done", generation, replaceWorker: result.replaceWorker });
      },
      (error: unknown) => {
        busy = false;
        scope.postMessage({
          type: "event",
          event: { type: "failure", generation, stage: "assets", code: "compiler-trap", message: String(error), diagnostics: [] },
        });
        scope.postMessage({ type: "done", generation, replaceWorker: true });
      },
    );
  }
};

// One run: a synchronous backend call, its outcome, then `done`. A trap of k-rust-wasm replaces
// the worker, whose engine instance it may have left inconsistent.
function run(request: RunRequest): void {
  const generation = request.generation;
  if (runner === null || busy) {
    const message =
      busy ? "worker received a run while busy"
      : initialized ? "worker was initialized without a bundle, so it builds but does not run"
      : "worker received a run before init";
    scope.postMessage({ type: "run-event", event: { type: "error", generation, message } });
    scope.postMessage({ type: "done", generation, replaceWorker: runner === null && !initialized });
    return;
  }
  busy = true;
  const outcome = runner.run(request.operation, request.options);
  busy = false;
  if (outcome.ok) {
    scope.postMessage({ type: "run-event", event: { type: "result", generation, operation: request.operation, result: outcome.result } });
  } else {
    scope.postMessage({ type: "run-event", event: { type: "error", generation, message: outcome.message } });
  }
  scope.postMessage({ type: "done", generation, replaceWorker: !outcome.ok && outcome.trapped });
}
