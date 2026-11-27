import { afterEach, beforeEach, expect, spyOn, test } from "bun:test";
import { createHash } from "node:crypto";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { respond } from "./kcore.mts";

const protocol = "kink-implementation/6";
const request = { protocol, inputs: { PGM: { $text: "case input\n" } } };
const readings = [
  "kk:t440-hookless-token-dv#distinct-elements",
  "kk:t143-float-special-operands/abs-nan#rest",
  "kk:t143-float-special-operands/neg-nan#rest",
];
const inputReadings = ["kk:t439-kompiled-start#initializer-value"];
const mode = [...readings, ...inputReadings];
let dir: string, cases: string, build: string, kcore: string, definition: string, pgm: string;
let options: { cases: string; build: string; kcore: string; timeoutMs: number };

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "kcore-leg-"));
  cases = join(dir, "cases");
  build = join(dir, "build");
  kcore = join(dir, "kcore");
  const source = join(cases, "sample");
  mkdirSync(source, { recursive: true });
  mkdirSync(join(build, "sample/hs"), { recursive: true });
  pgm = join(source, "pgm.kore");
  definition = join(build, "sample/hs/definition.kore");
  for (const f of [pgm, definition]) writeFileSync(f, "");
  writeFileSync(join(source, "kore.pgm"), request.inputs.PGM.$text);
  const key = Object.fromEntries(["def.k", "pgm"].map(name => {
    writeFileSync(join(source, name), name);
    return [name, createHash("sha256").update(name).digest("hex")];
  }));
  writeFileSync(join(build, "sample/inputs.json"), JSON.stringify(key));
  options = { cases, build, kcore, timeoutMs: 50_000 };
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

function executable(body: string) {
  writeFileSync(kcore, body);
  chmodSync(kcore, 0o755);
}

function oracle(fields: Record<string, unknown>, status = 0) {
  const record = { definition, readings, oracle: false, reason: "reader diagnostic", ...fields };
  executable(`#!/usr/bin/env bun
const args = process.argv.slice(2);
if (JSON.stringify(args) === '["oracle","--readings"]') {
  console.log(JSON.stringify(${JSON.stringify({ readings: mode })}));
} else {
  if (JSON.stringify(args) !== JSON.stringify(${JSON.stringify(["oracle", definition, "--pgm", pgm])})) process.exit(1);
  console.log(JSON.stringify(${JSON.stringify(record)}));
  process.exit(${status});
}
`);
}

test("final forwards the oracle's readings and passes both files by path", async () => {
  oracle({ oracle: true });
  expect(await respond(request, options)).toEqual({ end: "final", readings });
});

for (const [refusal, detail, named] of [
  ["owisePriority", "", true],
  ["ruleAttribute", "owise and priority on a rule", true],
  ["ruleAttribute", "anywhere", false],
  ["registrySortName", "", false],
] as const) {
  test(`reader rejection ${refusal} / ${detail}`, async () => {
    oracle({ refusal, detail });
    expect(await respond(request, options)).toEqual({
      end: "rejected", message: "KCore: reader diagnostic", readings,
      ...(named ? { refused: { end: "refusedOwisePriority" } } : {}),
    });
  });
}

for (const [reason, status] of [["outOfFuel", 0], ["readiness", 4]] as const) {
  test(`oracle ${reason} retains its own readings`, async () => {
    oracle({ reason, verdict: "unsupported" }, status);
    expect(await respond(request, options)).toEqual({ end: "could-not-apply", reason: "KCore gave no answer: " + reason, readings });
  });
}

test("unidentified and ambiguous inputs give no oracle verdict", async () => {
  const unknown = { protocol, inputs: { PGM: { $text: request.inputs.PGM.$text.trim() } } };
  expect(await respond(unknown, options)).toMatchObject({ end: "could-not-apply", readings: inputReadings });
  mkdirSync(join(cases, "duplicate"));
  writeFileSync(join(cases, "duplicate/kore.pgm"), request.inputs.PGM.$text);
  expect(await respond(request, options)).toMatchObject({ end: "could-not-apply", reason: expect.stringContaining("multiple cases") });
});

test("missing executable, build directory and stale stamp are unavailable", async () => {
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no kcore"), readings: inputReadings });
  oracle({ oracle: true });
  expect(await respond(request, { ...options, build: join(dir, "absent") })).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no build directory") });
  writeFileSync(join(cases, "sample/pgm"), "changed");
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no kompiled text") });
});

test("an executable with a missing interpreter is unavailable", async () => {
  executable("#!/nonexistent/kcore-interpreter\n");
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", readings: inputReadings });
});

test("a shared deadline spent obtaining the mode leaves that mode on the timeout", async () => {
  executable(`#!/bin/sh
test "$2" = --readings || exit 1
: > "$0.read-mode"
echo '${JSON.stringify({ readings: mode })}'
`);
  const clock = spyOn(performance, "now").mockImplementation(() =>
    existsSync(kcore + ".read-mode") ? options.timeoutMs : 0);
  try {
    expect(await respond(request, options)).toMatchObject({
      end: "unavailable", readings: mode, reason: expect.stringContaining("timeout"),
    });
  } finally {
    clock.mockRestore();
  }
});

for (const [label, invalid] of Object.entries({
  empty: [], null: null, "invalid entry": ["kk:bogus#bogus"], "invalid ID": ["bad"],
  duplicate: [readings[0], readings[0]], missing: undefined,
})) {
  test(`oracle hypotheses cannot certify a final when ${label}`, async () => {
    oracle({ oracle: true, readings: invalid });
    expect(await respond(request, options)).toMatchObject({ end: "could-not-apply", readings: mode });
  });
}

test("refuses a /5 request before lookup", async () => {
  await expect(respond({ ...request, protocol: "kink-implementation/5" }, options)).rejects.toThrow(protocol);
});

const configuredOracle = process.env.KCORE && resolve(process.env.KCORE);
const hasOracle = Boolean(configuredOracle && existsSync(configuredOracle));
if (!hasOracle) {
  const reason = configuredOracle ? `no file at ${configuredOracle}` : "KCORE is unset";
  console.warn(`Skipping live oracle --readings coverage: ${reason}`);
}
test.skipIf(!hasOracle)("oracle --readings covers the registry and names catalogue readings", async () => {
  const proc = Bun.spawn([configuredOracle!, "oracle", "--readings"], { stdout: "pipe" });
  const [status, record] = await Promise.all([proc.exited, new Response(proc.stdout).json()]);
  expect(status).toBe(0);
  const reported = (record as { readings: string[] }).readings;
  expect(Array.isArray(reported)).toBe(true);
  const ids = new Set(reported);
  expect(ids.size).toBe(reported.length);
  expect(ids).toContain(readings[0]);
  const repo = resolve(import.meta.dir, "../../../..");
  const registry = Bun.TOML.parse(readFileSync(join(repo, "kcore/open-points.toml"), "utf8"));
  const rows = registry.parameter as { entry: string; point?: string; default?: string; picks?: string[] }[];
  for (const row of rows) {
    const prefix = row.point === undefined ? row.entry : row.entry + "/" + row.point;
    if (row.default !== undefined) expect(ids).toContain(prefix + "#" + row.default);
    for (const pick of row.picks ?? []) expect(ids).toContain(prefix + "#" + pick);
  }
  for (const id of ids) {
    const match = /^kk:([ct][0-9]+-[a-z0-9]+(?:-[a-z0-9]+)*)(?:\/([a-z0-9]+(?:-[a-z0-9]+)*))?#([^#\s]+)$/.exec(id);
    expect(match).not.toBeNull();
    const [, entry, point, reading] = match!;
    if (point !== undefined) expect(rows).toContainEqual(expect.objectContaining({ entry: "kk:" + entry, point }));
    const table = Bun.TOML.parse(readFileSync(join(import.meta.dir, "../texts", entry, "entry.toml"), "utf8"));
    expect((table.reading as { name: string }[]).map(r => r.name)).toContain(reading);
  }
}, 60_000); // This test runs the real Lean oracle.
