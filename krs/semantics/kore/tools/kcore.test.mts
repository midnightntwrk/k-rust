import { afterEach, beforeEach, expect, spyOn, test } from "bun:test";
import { chmodSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { respond } from "./kcore.mts";

const protocol = "kink-implementation/6";
const request = { protocol, inputs: {
  DEF: { $text: "object definition\n" }, PGM: { $text: "start\n" },
  MODULE: { $text: "M" }, READINGS: { $text: "hypotheses\n" },
} };
const readings = [
  "kk:t440-hookless-token-dv#distinct-elements",
  "kk:t143-float-special-operands/abs-nan#rest",
  "kk:t143-float-special-operands/neg-nan#rest",
];
const readerConvention = [readings[0]];
const mode = [...readings, "kk:t439-kompiled-start#initializer-value"];
let dir: string, kcore: string;
let options: { kcore: string; timeoutMs: number };

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "kcore-leg-"));
  kcore = join(dir, "kcore");
  options = { kcore, timeoutMs: 50_000 };
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

function executable(body: string) {
  writeFileSync(kcore, body);
  chmodSync(kcore, 0o755);
}

function oracle(fields: Record<string, unknown>, status = 0) {
  const record = { readings, oracle: false, reason: "reader diagnostic", ...fields };
  executable(`#!/usr/bin/env bun
const args = process.argv.slice(2);
if (JSON.stringify(args) === '["oracle","--readings"]') {
  console.log(JSON.stringify(${JSON.stringify({ readings: mode })}));
} else {
  if (args[0] !== "oracle" || args[1] !== "--native" || args.length !== 6) process.exit(1);
  const texts = await Promise.all(args.slice(2).map(path => Bun.file(path).text()));
  if (JSON.stringify(texts) !== JSON.stringify(${JSON.stringify(Object.values(request.inputs).map(v => v.$text))})) process.exit(1);
  console.log(JSON.stringify({ definition: args[2], ...${JSON.stringify(record)} }));
  process.exit(${status});
}
`);
}

test("final forwards the oracle's readings and passes all four native inputs verbatim by path", async () => {
  oracle({ oracle: true });
  expect(await respond(request, options)).toEqual({ end: "final", readings });
});

for (const [refusal, kind] of [
  ["illSortedApplication", "no-meaning"],
  ["duplicateDeclaration", "invalid"],
]) {
  test(`ruled refusal ${refusal} needs only the declared end`, async () => {
    oracle({ refusal, refusal_kind: kind });
    expect(await respond(request, options)).toEqual({
      end: "rejected", refused: { end: "answerRefused" }, message: "KCore: reader diagnostic", readings,
    });
  });
}

test("an incomplete reader forwards the oracle's ticket verbatim", async () => {
  const ticket = '  "ticket supplied by oracle"  ';
  oracle({ refusal: "preludeDiffers", refusal_kind: "unsupported", ticket });
  expect(await respond(request, options)).toEqual({
    end: "rejected", refused: { end: "answerUnsupported", reason: ticket },
    message: "KCore: reader diagnostic", readings,
  });
});

for (const [label, ticket] of Object.entries({ missing: undefined, blank: " \t ", nonString: 42 })) {
  test(`an incomplete reader with a ${label} ticket cannot reject`, async () => {
    oracle({ refusal: "preludeDiffers", refusal_kind: "unsupported", ticket });
    expect(await respond(request, options)).toMatchObject({
      end: "could-not-apply", reason: expect.stringContaining("no ticket for an unsupported refusal"),
    });
  });
}

test("an unnamed reader limit cannot supply a ticket", async () => {
  oracle({ refusal: " ", refusal_kind: "unsupported" });
  expect(await respond(request, options)).toMatchObject({ end: "could-not-apply", readings });
});

for (const [reason, status] of [["outOfFuel", 0], ["readiness", 4]] as const) {
  test(`oracle ${reason} retains its own readings`, async () => {
    oracle({ reason, verdict: "unsupported" }, status);
    expect(await respond(request, options)).toEqual({ end: "could-not-apply", reason: "KCore gave no answer: " + reason, readings });
  });
}

for (const name of Object.keys(request.inputs)) {
  test(`a native request needs the ${name} text`, async () => {
    const inputs = { ...request.inputs, [name]: undefined };
    expect(await respond({ protocol, inputs }, options)).toMatchObject({
      end: "could-not-apply", reason: expect.stringContaining(name), readings: readerConvention,
    });
  });
}

test("missing executable is unavailable", async () => {
  expect(await respond(request, options)).toMatchObject({
    end: "unavailable", reason: expect.stringContaining("no kcore"), readings: readerConvention,
  });
});

test("an executable with a missing interpreter is unavailable", async () => {
  executable("#!/nonexistent/kcore-interpreter\n");
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", readings: readerConvention });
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

test("refuses a /5 request before reading inputs", async () => {
  await expect(respond({ ...request, protocol: "kink-implementation/5" }, options)).rejects.toThrow(protocol);
});

const configuredOracle = process.env.KCORE && resolve(process.env.KCORE);
const hasOracle = Boolean(configuredOracle && existsSync(configuredOracle));
if (!hasOracle) {
  const reason = configuredOracle ? `no file at ${configuredOracle}` : "KCORE is unset";
  console.warn(`Skipping live oracle tests: ${reason}`);
}
for (const [document, expected] of [
  ["texts/t410-two-priority-attributes/kore-k.toml", { refusal: "preludeDiffers", refusal_kind: "unsupported", ticket: '"kcore:preludeDiffers"' }],
  ["texts/t412-ill-sorted-application/kore-k.toml", { refusal: "illSortedApplication", refusal_kind: "no-meaning" }],
  ["native/controls/c82-mainmod-t462-module-absent/kore-k.toml", { reason: expect.stringContaining("requested T462-NO-SUCH-MODULE") }],
  ["native/controls/c75-dd-t03-applied-blocks/kore-k.t03-applied-rule-blocks.applied-blocks.toml", { reason: expect.stringContaining("READINGS") }],
] as const) {
  test.skipIf(!hasOracle)(`native oracle reads ${document}`, async () => {
    const path = resolve(import.meta.dir, "..", document);
    const doc = Bun.TOML.parse(readFileSync(path, "utf8"));
    const inputs = doc.inputs as { DEF: { $file: string }; PGM: { $file: string }; MODULE: string; READINGS: string };
    const moduleFile = join(dir, "module");
    const hypotheses = join(dir, "readings.kore");
    writeFileSync(moduleFile, inputs.MODULE);
    writeFileSync(hypotheses, inputs.READINGS);
    const proc = Bun.spawn([configuredOracle!, "oracle", "--native", join(dirname(path), inputs.DEF.$file),
      join(dirname(path), inputs.PGM.$file), moduleFile, hypotheses], { stdout: "pipe" });
    const [status, record] = await Promise.all([proc.exited, new Response(proc.stdout).json()]);
    expect(status).toBe(0);
    expect(record).toMatchObject({ oracle: false, ...expected, readings: expect.arrayContaining(readerConvention) });
    if (!("ticket" in expected)) expect(record).not.toHaveProperty("ticket");
  }, 60_000); // These cases run the real Lean oracle.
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
