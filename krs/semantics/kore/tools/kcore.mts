// kink-implementation/6, given = "inputs". Only the encoded PGM's bytes identify a case.
// KCore reads the two KORE files, constructs the start and supplies the run's reading IDs.
import { createHash } from "node:crypto";
import { accessSync, constants, readFileSync, readdirSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { isDeepStrictEqual } from "node:util";

const root = resolve(import.meta.dir, "..");
const defaults = {
  cases: join(root, "cases"),
  build: resolve(process.env.KORE_IN_K_BUILD || join(tmpdir(), "kore-in-k")),
  kcore: resolve(process.env.KCORE || join(root, "../../../kcore/kcore-spec/.lake/build/bin/kcore")),
  timeoutMs: 50_000,
};

function sha(bytes: string | Buffer) {
  return createHash("sha256").update(bytes).digest("hex");
}

function fileDigest(path: string) {
  return sha(readFileSync(path));
}

function isFile(path: string) {
  return statSync(path, { throwIfNoEntry: false })?.isFile() === true;
}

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

function caseOf(cases: string, inputs: unknown): string {
  if (!isObject(inputs) || !isObject(inputs.PGM) || typeof inputs.PGM.$text !== "string") {
    throw new Error("the request's inputs hold no PGM text");
  }
  const digest = sha(inputs.PGM.$text);
  const ids = readdirSync(cases).filter(id => {
    const path = join(cases, id, "kore.pgm");
    return isFile(path) && fileDigest(path) === digest;
  });
  if (!ids.length) throw new Error("the request's PGM is no case's kore.pgm");
  if (ids.length > 1) throw new Error("the request's PGM matches multiple cases: " + ids.sort().join(", "));
  return ids[0];
}

// KCore's reader reason and (for ruleAttribute) its diagnostic detail determine the
// corresponding declared end. Other reader refusals still reject the program.
const REFUSED_END = new Map<string, (detail: string) => string | undefined>([
  ["owisePriority", () => "refusedOwisePriority"],
  ["ruleAttribute", detail => detail.startsWith("owise and priority") ? "refusedOwisePriority" : undefined],
]);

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
  if (typeof record.refusal === "string") {
    const end = REFUSED_END.get(record.refusal)?.(typeof record.detail === "string" ? record.detail : "");
    return { end: "rejected", message: "KCore: " + record.reason, ...(end && { refused: { end } }), readings: ids };
  }
  return { end: "could-not-apply", reason: "KCore gave no answer: " + record.reason, readings: ids };
}

export async function respond(request: unknown, options = defaults) {
  if (!isObject(request) || request.protocol !== "kink-implementation/6") {
    throw new Error("expected kink-implementation/6");
  }
  // /6 requires readings even for unavailable. Before KCore reports its mode, the
  // only hypothesis we can name is the input convention: --pgm requests the
  // value of the definition's top-cell initializer.
  let mode = ["kk:t439-kompiled-start#initializer-value"];
  try {
    const id = caseOf(options.cases, request.inputs);
    const dir = join(options.cases, id);
    try { accessSync(options.kcore, constants.X_OK); } catch {
      throw new Unavailable(`no kcore at ${options.kcore}: set KCORE or build kcore`);
    }
    if (!statSync(options.build, { throwIfNoEntry: false })?.isDirectory()) {
      throw new Unavailable(`no build directory at ${options.build}: set KORE_IN_K_BUILD`);
    }
    const definition = join(options.build, id, "hs", "definition.kore");
    const stamp = join(options.build, id, "inputs.json");
    const pgm = join(dir, "pgm.kore");
    let key: unknown;
    try { key = JSON.parse(readFileSync(stamp, "utf8")); } catch { /* absent or stale */ }
    if (!isFile(definition) || !isFile(pgm) ||
        !isDeepStrictEqual(key, { "def.k": fileDigest(join(dir, "def.k")), pgm: fileDigest(join(dir, "pgm")) })) {
      throw new Unavailable(`${id}: no kompiled text of the present def.k and pgm at ${options.build}`);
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
    const { status, record } = await runOracle(options.kcore, [definition, "--pgm", pgm], deadline);
    return verdict(record, definition, status);
  } catch (e) {
    return { end: e instanceof Unavailable ? "unavailable" : "could-not-apply", reason: String(e), readings: mode };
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
