// HM-60e browser acceptance, driven in headless Chromium:
// 1. the hook-fn package's bundle runs `inc 41` in the browser and ends where `krs run` ends;
// 2. a module the desktop validator refuses (an import) is refused in the browser with the same text;
// 3. a hook that never returns ends the run with a stop, and the page's main thread keeps running.
// Usage: bun driver.ts WORK_DIR (run.sh writes it: bundles/<name>/, inc-initial.kore, inc-final.kore,
// desktop-refusal.txt)
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { buildSite } from "../../../browser/worker/test/harness/site.ts";
import { openSite } from "../../../browser/worker/test/harness/browsers.ts";
import init, * as engine from "../../../../crates/k-rust-wasm/generated/bindings.js";

const work = process.argv[2];
const here = import.meta.dir;
await init({ module_or_path: readFileSync(join(import.meta.dir, "../../../../crates/k-rust-wasm/generated/bindings_bg.wasm")) });
const kore = (text: string) => JSON.parse((engine as any).parseKoreWasm(text.trim())).kore;
const canonical = (json: unknown) => (engine as any).printKoreWasm(JSON.stringify(json));

const initial = kore(readFileSync(join(work, "inc-initial.kore"), "utf8"));
const expectedFinal = canonical(kore(readFileSync(join(work, "inc-final.kore"), "utf8")));
const desktopRefusal = readFileSync(join(work, "desktop-refusal.txt"), "utf8").trim();
const request = JSON.stringify({ state: initial });

const site = join(work, "site");
await buildSite({
  out: site,
  entrypoints: [join(here, "page.ts"), join(here, "../../../browser/worker/src/worker.ts")],
  copies: {
    "index.html": join(here, "index.html"),
    accepted: join(work, "bundles/accepted"),
    importing: join(work, "bundles/importing"),
    looping: join(work, "bundles/looping"),
  },
});

const session = await openSite({ browser: "chromium", site, port: 18640 });
const report: Record<string, unknown> = { details: session.details };
const call = (bundle: string, timeLimitMs: number) =>
  session.evaluate(`return await window.krsRun(${JSON.stringify(bundle)}, "execute", ${JSON.stringify(request)}, ${timeLimitMs});`) as Promise<any>;
const verdicts: string[] = [];
try {
  // 1. The package runs, and ends where krs run ends.
  const accepted = await call("accepted", 60_000);
  report.accepted = accepted;
  if (accepted.stage === "run" && accepted.event.type === "result") {
    const result = JSON.parse(accepted.event.result);
    const leaves = (result.leaves ?? []).map((leaf: any) => canonical(leaf.state));
    report.acceptedLeaves = leaves;
    verdicts.push(leaves.length === 1 && leaves[0] === expectedFinal ? "PASS 1: browser final state = krs run's" : `FAIL 1: leaves ${JSON.stringify(leaves)} vs ${expectedFinal}`);
  } else verdicts.push(`FAIL 1: ${JSON.stringify(accepted)}`);

  // 2. The importing module is refused with the desktop's text.
  const importing = await call("importing", 60_000);
  report.importing = importing;
  const message = importing.stage === "init" ? importing.error : JSON.stringify(importing.event);
  verdicts.push(message.includes(desktopRefusal) ? "PASS 2: browser refusal contains the desktop validator's text" : `FAIL 2: ${message} lacks ${desktopRefusal}`);

  // 3. A hook that never returns: the run ends with a stop, and the page's heartbeat advances meanwhile.
  const before = (await session.evaluate("return window.krsHeartbeat();")) as number;
  const looping = call("looping", 15_000);
  await Bun.sleep(3_000);
  const during = (await session.evaluate("return window.krsHeartbeat();")) as number;
  const ended = await looping;
  const after = (await session.evaluate("return window.krsHeartbeat();")) as number;
  report.looping = { ended, heartbeat: { before, during, after } };
  const text = JSON.stringify(ended);
  const stopped = ended.stage === "run" && (ended.event.type === "stopped" || /fuel|exhaust|stop/i.test(text));
  verdicts.push(stopped && during > before ? `PASS 3: run ended with a stop (${ended.event?.type}, ${Math.round(ended.ms)} ms); heartbeat ${before} -> ${during} -> ${after}` : `FAIL 3: ${text}; heartbeat ${before} -> ${during}`);
} finally {
  await session.close();
}
report.verdicts = verdicts;
writeFileSync(join(work, "report.json"), JSON.stringify(report, null, 2));
for (const verdict of verdicts) console.log(verdict);
process.exit(verdicts.every((verdict) => verdict.startsWith("PASS")) ? 0 : 1);
