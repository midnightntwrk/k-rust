// HM-60e's page: runs a krs bundle's backend through the worker controller (HM-60c/HM-60f), and
// keeps a heartbeat counter on the main thread so a driver can tell the page stayed responsive.
import { KrsCompiler } from "../../../browser/worker/src/controller.ts";

const page = globalThis as unknown as Record<string, unknown>;
let heartbeat = 0;
setInterval(() => {
  heartbeat += 1;
}, 50);
page.krsHeartbeat = () => heartbeat;

/** Creates a runner over the bundle at `bundle`/ and runs `operation` on `options`; never throws. */
page.krsRun = async (bundle: string, operation: string, options: string, timeLimitMs: number) => {
  const started = performance.now();
  let runner: KrsCompiler;
  try {
    runner = await KrsCompiler.createRunner({
      createWorker: () => new Worker(new URL("./worker.js", location.href), { type: "module" }),
      run: { url: new URL(`./${bundle}/`, location.href).href },
      timeLimitMs,
    });
  } catch (error) {
    return { stage: "init", error: String((error as Error)?.message ?? error), ms: performance.now() - started };
  }
  const event = await runner.run({ operation: operation as never, options });
  return { stage: "run", event, ms: performance.now() - started };
};

page.krsPageReady = true;
