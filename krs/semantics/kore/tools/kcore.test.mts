import { afterEach, beforeEach, expect, test } from "bun:test";
import { createHash } from "node:crypto";
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { respond } from "./kcore.mts";
import profile from "./kcore-readings.json";

const protocol = "kink-implementation/6";
const request = { protocol, inputs: { PGM: { $text: "case input\n" } } };
const readings = ["kk:t440-hookless-token-dv#distinct-elements"];
const mode = [...readings, "kk:t439-kompiled-start#initializer-value"];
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
  options = { cases, build, kcore, timeoutMs: 5000 };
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

test.each([
  ["owisePriority", "", true],
  ["ruleAttribute", "owise and priority on a rule", true],
  ["ruleAttribute", "anywhere", false],
  ["registrySortName", "", false],
])("reader rejection %s / %s", async (refusal, detail, named) => {
  oracle({ refusal, detail });
  expect(await respond(request, options)).toEqual({
    end: "rejected", message: "KCore: reader diagnostic", readings,
    ...(named ? { refused: { end: "refusedOwisePriority" } } : {}),
  });
});

test("oracle inability and readiness exit retain their own readings", async () => {
  for (const [reason, status] of [["outOfFuel", 0], ["readiness", 4]] as const) {
    oracle({ reason, verdict: "unsupported" }, status);
    expect(await respond(request, options)).toEqual({ end: "could-not-apply", reason: "KCore gave no answer: " + reason, readings });
  }
});

test("unidentified and ambiguous inputs give no oracle verdict", async () => {
  const unknown = { protocol, inputs: { PGM: { $text: request.inputs.PGM.$text.trim() } } };
  expect(await respond(unknown, options)).toMatchObject({ end: "could-not-apply", readings: profile.readings });
  mkdirSync(join(cases, "duplicate"));
  writeFileSync(join(cases, "duplicate/kore.pgm"), request.inputs.PGM.$text);
  expect(await respond(request, options)).toMatchObject({ end: "could-not-apply", reason: expect.stringContaining("multiple cases") });
});

test("missing executable, build directory and stale stamp are unavailable", async () => {
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no kcore"), readings: profile.readings });
  oracle({ oracle: true });
  expect(await respond(request, { ...options, build: join(dir, "absent") })).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no build directory") });
  writeFileSync(join(cases, "sample/pgm"), "changed");
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", reason: expect.stringContaining("no kompiled text") });
});

test("an executable with a missing interpreter and a host timeout are unavailable", async () => {
  executable("#!/nonexistent/kcore-interpreter\n");
  expect(await respond(request, options)).toMatchObject({ end: "unavailable", readings: profile.readings });
  executable(`#!/bin/sh\nif test "$2" = --readings; then echo '${JSON.stringify({ readings: mode })}'; else exec sleep 5; fi\n`);
  expect(await respond(request, { ...options, timeoutMs: 40 })).toMatchObject({
    end: "unavailable", readings: mode, reason: expect.stringContaining("timeout"),
  });
});

test("empty, malformed or missing oracle hypotheses cannot certify a final", async () => {
  for (const invalid of [[], null, ["kk:bogus#bogus"], ["bad"], [readings[0], readings[0]], undefined]) {
    oracle({ oracle: true, readings: invalid });
    expect(await respond(request, options)).toMatchObject({ end: "could-not-apply", readings: mode });
  }
});

test("refuses a /5 request before lookup", async () => {
  await expect(respond({ ...request, protocol: "kink-implementation/5" }, options)).rejects.toThrow(protocol);
});

test("the saved oracle mode includes every registry default and policy pick and names catalogue readings", () => {
  const repo = resolve(import.meta.dir, "../../../..");
  const registry = Bun.TOML.parse(readFileSync(join(repo, "kcore/open-points.toml"), "utf8"));
  const ids = new Set(profile.readings);
  expect(ids.size).toBe(profile.readings.length);
  expect(ids.has(readings[0])).toBe(true);
  for (const p of registry.parameter as { entry: string; default?: string; picks?: string[] }[]) {
    for (const r of p.default ? [p.default] : p.picks ?? []) expect(ids.has(p.entry + "#" + r)).toBe(true);
  }
  for (const id of ids) {
    const [entry, reading] = id.slice(3).split("#");
    const table = Bun.TOML.parse(readFileSync(join(import.meta.dir, "../texts", entry, "entry.toml"), "utf8"));
    expect((table.reading as { name: string }[]).map(r => r.name)).toContain(reading);
  }
});

test.skipIf(!process.env.KCORE)("the saved mode is the configured oracle's output", async () => {
  const proc = Bun.spawn([process.env.KCORE!, "oracle", "--readings"], { stdout: "pipe" });
  expect(await new Response(proc.stdout).json()).toEqual(profile);
  expect(await proc.exited).toBe(0);
});
