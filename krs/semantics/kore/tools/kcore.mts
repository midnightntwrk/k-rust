// Native kink-implementation/6 inputs are opaque text documents. KCore reads
// the definition, start, module and hypotheses, and supplies the run's reading IDs.
import { accessSync, constants, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const defaults = {
  kcore: resolve(process.env.KCORE || join(import.meta.dir, "../../../../kcore/kcore-spec/.lake/build/bin/kcore")),
  timeoutMs: 50_000,
};
const nativeInputs = ["DEF", "PGM", "MODULE", "READINGS"];

function isObject(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function readings(value: unknown): string[] {
  if (!Array.isArray(value) || value.length === 0 || new Set(value).size !== value.length ||
      !value.every(r => typeof r === "string" && /^kk:[ct][0-9]+-[a-z0-9]+(?:-[a-z0-9]+)*(?:\/[a-z0-9]+(?:-[a-z0-9]+)*)?#[^#\s]+$/.test(r))) {
    throw new Error("KCore must supply distinct, nonempty kk:<entry>[/<point>]#<reading> IDs");
  }
  return value;
}

class Unavailable extends Error {}

async function runOracle(kcore: string, args: string[], deadline: number) {
  const remaining = deadline - performance.now();
  if (remaining <= 0) throw new Unavailable("kcore oracle exceeded the host timeout");
  let child;
  try {
    child = Bun.spawn([kcore, "oracle", ...args], { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  } catch (e) {
    throw new Unavailable(`cannot start ${kcore}: ${e}`);
  }
  let expired = false;
  const timer = setTimeout(() => { expired = true; child.kill("SIGKILL"); }, remaining);
  try {
    const [status, stdout, stderr] = await Promise.all([
      child.exited, new Response(child.stdout).text(), new Response(child.stderr).text(),
    ]);
    if (expired) throw new Unavailable("kcore oracle exceeded the host timeout");
    try {
      return { status, record: JSON.parse(stdout) as unknown };
    } catch {
      throw new Error(`kcore oracle gave no JSON verdict (exit ${status}): ${stderr.slice(-300)}`);
    }
  } finally {
    clearTimeout(timer);
  }
}

function verdict(record: unknown, definition: string, status: number) {
  if (!isObject(record) || record.definition !== definition || typeof record.oracle !== "boolean") {
    throw new Error("kcore oracle gave no verdict for the requested definition");
  }
  const ids = readings(record.readings);
  if (status !== 0 && !(status === 4 && record.verdict === "unsupported" && !record.oracle)) {
    throw new Error(`kcore oracle exited ${status}`);
  }
  if (record.oracle) return { end: "final", readings: ids };
  if (typeof record.reason !== "string" || !record.reason) throw new Error("kcore oracle gave no reason");
  if (typeof record.refusal === "string" && record.refusal.trim()) {
    const message = "KCore: " + record.reason;
    if (record.refusal_kind === "invalid" || record.refusal_kind === "no-meaning") {
      return { end: "rejected", refused: { end: "answerRefused" }, message, readings: ids };
    }
    if (record.refusal_kind === "unsupported") {
      if (typeof record.ticket !== "string" || !record.ticket.trim()) {
        throw new Error("kcore oracle gave no ticket for an unsupported refusal");
      }
      return { end: "rejected", refused: { end: "answerUnsupported", reason: record.ticket }, message, readings: ids };
    }
  }
  return { end: "could-not-apply", reason: "KCore gave no answer: " + record.reason, readings: ids };
}

export async function respond(request: unknown, options = defaults) {
  if (!isObject(request) || request.protocol !== "kink-implementation/6") {
    throw new Error("expected kink-implementation/6");
  }
  // /6 requires readings even before mode discovery. This leg requests KCore's
  // reader, whose fixed interpretation of hookless token literals is distinct-elements
  // (KcoreGen.readOracleRegistry). Once available, the binary supplies its own mode.
  let mode = ["kk:t440-hookless-token-dv#distinct-elements"];
  let dir: string | undefined;
  try {
    const inputs = request.inputs;
    if (!isObject(inputs)) throw new Error("expected native inputs");
    const texts = nativeInputs.map(name => {
      const document = inputs[name];
      if (!isObject(document) || typeof document.$text !== "string") throw new Error(`missing native text input ${name}`);
      return { name, text: document.$text };
    });
    const unknown = Object.keys(inputs).find(name => !nativeInputs.includes(name));
    if (unknown) throw new Error(`unsupported native input ${unknown}`);
    try { accessSync(options.kcore, constants.X_OK); } catch {
      throw new Unavailable(`no kcore at ${options.kcore}: set KCORE or build kcore`);
    }
    // Learn this executable's assumptions before starting its search: a host timeout
    // can discard the verdict even when the run has already met an open point.
    const deadline = performance.now() + options.timeoutMs;
    try {
      const { status, record } = await runOracle(options.kcore, ["--readings"], deadline);
      if (status !== 0 || !isObject(record)) throw new Error("missing oracle mode");
      mode = readings(record.readings);
    } catch (e) {
      throw new Unavailable(`cannot read oracle mode at ${options.kcore}: ${e}`);
    }
    const files: string[] = [];
    try {
      dir = mkdtempSync(join(tmpdir(), "kcore-native-"));
      for (const { name, text } of texts) {
        const file = join(dir, name);
        writeFileSync(file, text);
        files.push(file);
      }
    } catch (e) {
      throw new Unavailable(`cannot stage the native input files: ${e}`);
    }
    const [definition] = files;
    const { status, record } = await runOracle(options.kcore, ["--native", ...files], deadline);
    return verdict(record, definition, status);
  } catch (e) {
    return { end: e instanceof Unavailable ? "unavailable" : "could-not-apply", reason: String(e), readings: mode };
  } finally {
    if (dir) rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  try {
    console.log(JSON.stringify(await respond(await Bun.stdin.json())));
  } catch (e) {
    console.error(String(e));
    process.exitCode = 2;
  }
}
