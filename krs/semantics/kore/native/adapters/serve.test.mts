// bun test adapters/serve.test.mts (in native/; KRUST_DIRECT_BINDING, KORE_K_BINDING and
// LLVM_DIRECT_BINDING: the binding's .node file each leg reads; KORE_K_KRUST_DEFINITION: krust's
// kcompile of kore.k, as the adapters read them).
//
// Serve mode (serve.mts, README.md "Serve mode") answers each row as a one-shot run of the same
// command answers it: here each row is asked of one server, in a sequence that repeats a row and
// puts refused and malformed rows before normal ones, and of a one-shot run, and the two are
// compared byte for byte: exit status, stdout (after any call lines) and stderr, and, for a leg
// whose backend calls are memoized, the call lines too. Requests are built from control documents
// as kink builds them: each input of the document's [inputs] as `{"$text": ..}`, a `$file` read
// from beside the document and passed through unread. No KORE or K is read here.
import { describe, expect, test } from "bun:test";
import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import * as readline from "node:readline";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";

const here = path.dirname(fileURLToPath(import.meta.url));
const native = path.resolve(here, "..");
for (const name of ["KRUST_DIRECT_BINDING", "KORE_K_BINDING", "LLVM_DIRECT_BINDING", "KORE_K_KRUST_DEFINITION"]) {
  if (!process.env[name]) throw new Error(`set ${name} (see the header)`);
}
const PROTOCOL = "kink-implementation/6";
const MINUTES = 10 * 60 * 1000;

// The request kink writes for a control document, as one line.
function request(control: string, document = "kore-k.toml", protocol = PROTOCOL): string {
  const dir = path.join(native, "controls", control);
  const doc = Bun.TOML.parse(fs.readFileSync(path.join(dir, document), "utf8")) as { inputs: Record<string, string | { $file: string }> };
  const inputs = Object.fromEntries(
    Object.entries(doc.inputs).map(([name, value]) => [
      name,
      { $text: typeof value === "string" ? value : fs.readFileSync(path.join(dir, value.$file), "utf8") },
    ]),
  );
  return JSON.stringify({ protocol, inputs });
}

type Row = { status: number; stdout: string; stderr: string };

// A one-shot run of `argv` on `stdin`.
function oneShot(argv: string[], stdin: string): Row {
  const ran = spawnSync("bun", argv, { cwd: native, input: stdin, encoding: "utf8", maxBuffer: 1 << 30 });
  return { status: ran.status ?? -1, stdout: ran.stdout, stderr: ran.stderr };
}

// A server of `argv` (the adapter, then `--serve` and the command's arguments).
class Server {
  private lines: AsyncIterator<string>;
  private child;
  constructor(argv: string[], env: NodeJS.ProcessEnv = process.env) {
    this.child = spawn("bun", argv, { cwd: native, env, stdio: ["pipe", "pipe", "inherit"] });
    this.lines = readline.createInterface({ input: this.child.stdout!, crlfDelay: Infinity })[Symbol.asyncIterator]();
  }
  async next(): Promise<any> {
    const line = await this.lines.next();
    if (line.done) throw new Error("the server closed its stdout");
    return JSON.parse(line.value);
  }
  async ready(): Promise<any> {
    return this.next();
  }
  // The row's response; under memoized calls, each line before it is answered by `kink`.
  async ask(line: string, kink?: Kink): Promise<{ row: Row & { oneshot?: boolean; restart?: boolean }; said: string[] }> {
    this.child.stdin!.write(line + "\n");
    const said: string[] = [];
    for (;;) {
      const value = await this.next();
      if ("row" in value) return { row: value.row, said };
      said.push(JSON.stringify(value));
      if (!kink) throw new Error(`a line before the row's response, with no conversation: ${said.at(-1)!.slice(0, 200)}`);
      this.child.stdin!.write(JSON.stringify(kink(value)) + "\n");
    }
  }
  close() {
    this.child.stdin!.end();
  }
  closed(then: () => void) {
    this.child.on("close", then);
  }
}

describe("krust-direct: serve mode answers each row as the one-shot run does", () => {
  const ARGS = ["default", "100"];
  const adapter = "adapters/krust-direct.mts";
  const c75 = request("c75-dd-t03-applied-blocks");
  const rows: [string, string][] = [
    ["c75 strict document (finals)", c75],
    ["a request of another protocol (exit 2)", request("c75-dd-t03-applied-blocks", "kore-k.toml", "kink-implementation/5")],
    ["c75 again", c75],
    ["a hypothesis the default run does not take (adapter-refused)", request("c75-dd-t03-applied-blocks", "kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml")],
    ["a hypothesis the default run takes", request("c75-dd-t03-applied-blocks", "kore-k.t03-applied-rule-blocks.applied-blocks.toml")],
    ["c111-guard-hookless-items (one final, read at KorePattern)", request("c111-guard-hookless-items")],
    ["c1-t409-alone (rejected)", request("c1-t409-alone")],
    ["no JSON (exit 2)", "not a request"],
    ["c113-t407-not-meet-closed (a final)", request("c113-t407-not-meet-closed")],
    ["c10-t211-owise-premise (unsupported)", request("c10-t211-owise-premise")],
    ["c114-kdefaults-t493-injective-value (a final)", request("c114-kdefaults-t493-injective-value")],
    ["c111 again", request("c111-guard-hookless-items")],
    ["c75 a third time", c75],
  ];

  test("one server, rows in sequence, each byte-identical to its one-shot run", async () => {
    const server = new Server([adapter, "--serve", ...ARGS]);
    expect(await server.ready()).toEqual({ serve: "kink-adapter-serve/1", leg: "krust-direct" });
    const statuses: number[] = [];
    for (const [what, line] of rows) {
      const { row } = await server.ask(line);
      const once = oneShot([adapter, ...ARGS], line);
      expect({ what, ...row }).toEqual({ what, ...once });
      statuses.push(row.status);
    }
    server.close();
    // The sequence holds answers and malformed requests alike.
    expect(statuses).toContain(0);
    expect(statuses).toContain(2);
  }, MINUTES);

  test("a malformed command is answered per row, as the one-shot run answers it", async () => {
    const server = new Server([adapter, "--serve", "lenient"]);
    await server.ready();
    const { row } = await server.ask(c75);
    expect(row).toEqual(oneShot([adapter, "lenient"], c75));
    expect(row.status).toBe(2);
    server.close();
  }, MINUTES);

  // A row that throws outside the leg's answers (here the opened definition's directory holds no
  // kcompile, so its open throws at a row with finals): the one-shot run dies of an uncaught
  // exception, exit 1; the server answers status 1, oneshot and restart, and exits.
  test("a defect's row is answered oneshot and restart, and the server exits", async () => {
    const empty = fs.mkdtempSync(path.join(require("node:os").tmpdir(), "serve-test-"));
    try {
      fs.writeFileSync(path.join(empty, "definition.kore"), "");
      const env = { ...process.env, KORE_K_KRUST_DEFINITION: empty };
      const line = request("c111-guard-hookless-items");
      const once = spawnSync("bun", [adapter, ...ARGS], { cwd: native, input: line, encoding: "utf8", env });
      expect(once.status).toBe(1);
      expect(once.stdout).toBe("");
      const server = new Server([adapter, "--serve", ...ARGS], env);
      await server.ready();
      const closed = new Promise((resolve) => server.closed(resolve));
      const { row } = await server.ask(line);
      expect(row).toMatchObject({ status: 1, stdout: "", oneshot: true, restart: true });
      expect(row.stderr.startsWith("krust-direct: serve: the row threw outside the leg's answers; ask it one-shot: ")).toBe(true);
      await closed;
    } finally {
      fs.rmSync(empty, { recursive: true, force: true });
    }
  }, MINUTES);

  test("strict mode: a hypothesis request is refused before krust runs, then a normal row answers", async () => {
    const server = new Server([adapter, "--serve", "strict", "100"]);
    await server.ready();
    for (const line of [request("c75-dd-t03-applied-blocks", "kore-k.t03-applied-rule-blocks.applied-blocks.toml"), c75]) {
      const { row } = await server.ask(line);
      expect(row).toEqual(oneShot([adapter, "strict", "100"], line));
      expect(row.status).toBe(0);
    }
    server.close();
  }, MINUTES);
});

// kink's side of memoized calls (kink-flow README, "Memoized backend calls"), served from the
// committed call records of a leg's answers directory: each record's key members (the digests of
// the call's session, of the session's earlier requests and of its request) name its reply,
// whatever identity wrote it. A call with no record is `unrecorded`, as under a plain compare; a
// `stopAt` call is answered with a stop instead. Fresh per row.
type Kink = (said: any) => unknown;
const sha256 = (text: string) => createHash("sha256").update(Buffer.from(text, "utf8")).digest("hex");
function recordsOf(dir: string): Map<string, unknown> {
  const replies = new Map<string, unknown>();
  for (const file of fs.readdirSync(path.join(native, dir))) {
    if (!file.endsWith(".json")) continue;
    const record = JSON.parse(fs.readFileSync(path.join(native, dir, file), "utf8"));
    if (record.version !== "kink-flow/implementation-call/v1") continue;
    replies.set(JSON.stringify([record.session_sha256, record.earlier_sha256, record.request_sha256]), record.raw);
  }
  return replies;
}
function kinkOf(replies: Map<string, unknown>, served: { calls: number }, stopAt?: number): Kink {
  const earlier = new Map<string, string[]>();
  let asked = 0;
  return (said) => {
    if (!said.call) throw new Error(`the adapter said ${JSON.stringify(said).slice(0, 200)}, and kink makes no call`);
    if (asked++ === stopAt) return { stop: "replay-diverged" };
    const session = sha256(said.call.session);
    const before = earlier.get(session) ?? [];
    const key = JSON.stringify([session, before, sha256(said.call.request)]);
    if (!replies.has(key)) return { unrecorded: true };
    earlier.set(session, [...before, sha256(said.call.request)]);
    served.calls++;
    return { raw: replies.get(key) };
  };
}

// A one-shot run under memoized calls: the request line, each call answered by `kink`, and stdin
// closed once the adapter writes a line that is no call (its answer); with no `kink`, stdin is
// closed after the request, as kink does for a plain request.
async function oneShotConversation(argv: string[], line: string, env: NodeJS.ProcessEnv, kink?: Kink): Promise<{ row: Row; said: string[] }> {
  const child = spawn("bun", argv, { cwd: native, env, stdio: ["pipe", "pipe", "pipe"] });
  let stderr = "";
  child.stderr!.on("data", (chunk) => (stderr += chunk));
  const exited = new Promise<number>((resolve) => child.on("close", (code, signal) => resolve(code ?? (signal ? -1 : -1))));
  child.stdin!.write(line + "\n");
  if (!kink) child.stdin!.end();
  const said: string[] = [];
  let stdout = "";
  let answering = !!kink;
  for await (const out of readline.createInterface({ input: child.stdout!, crlfDelay: Infinity })) {
    if (answering) {
      const value = JSON.parse(out);
      if (value && typeof value === "object" && "call" in value) {
        said.push(JSON.stringify(value));
        const reply = kink!(value);
        child.stdin!.write(JSON.stringify(reply) + "\n");
        if (!("raw" in (reply as object))) child.stdin!.end();
        continue;
      }
      answering = false;
      child.stdin!.end();
    }
    stdout += out + "\n";
  }
  return { row: { status: await exited, stdout, stderr }, said };
}

for (const [leg, answers, bindingVariable] of [
  ["reference-k-direct", "answers-l2", "KORE_K_BINDING"],
  ["llvm-direct", "answers-llvm", "LLVM_DIRECT_BINDING"],
] as const) {
  describe(`${leg}: serve mode answers each row and its conversation as the one-shot run does`, () => {
    const adapter = `adapters/${leg}.mts`;
    // No reference K on this host for the test: a row that would start a backend is unavailable,
    // and every backend reply is a committed record.
    const env = { ...process.env, K_KOMPILE: "" };
    const replies = recordsOf(answers);
    const calls = (line: string) => JSON.stringify({ ...JSON.parse(line), calls: { protocol: "kink-implementation-calls/1", misses: "stop" } });
    const controls = ["c111-guard-hookless-items", "c113-t407-not-meet-closed", "c114-kdefaults-t493-injective-value", "c1-t409-alone", "c75-dd-t03-applied-blocks"];
    type Asked = { what: string; line: string; conversation: boolean; stopAt?: number };
    const rows: Asked[] = [
      ...controls.map((c) => ({ what: `${c} under memoized calls`, line: calls(request(c)), conversation: true })),
      { what: "a request of another protocol (exit 2)", line: request("c111-guard-hookless-items", "kore-k.toml", "kink-implementation/5"), conversation: false },
      { what: "c111 stopped by kink at its first call", line: calls(request("c111-guard-hookless-items")), conversation: true, stopAt: 0 },
      { what: "c111 again, after the stop", line: calls(request("c111-guard-hookless-items")), conversation: true },
      { what: "a DEF that is no KORE definition (could-not-apply)", line: JSON.stringify({ protocol: PROTOCOL, inputs: { DEF: { $text: "no-such-definition" }, PGM: { $text: "x" }, MODULE: { $text: "M" } } }), conversation: false },
      { what: "c111 with no calls: no reference K here (unavailable where a backend would start)", line: request("c111-guard-hookless-items"), conversation: false },
      { what: "no JSON (exit 2)", line: "not a request", conversation: false },
      { what: "c113 again", line: calls(request("c113-t407-not-meet-closed")), conversation: true },
    ];

    test("one server, rows in sequence, each byte-identical to its one-shot run, call lines included", async () => {
      expect(process.env[bindingVariable]).toBeTruthy();
      const child = new Server([adapter, "--serve"], env);
      expect(await child.ready()).toEqual({ serve: "kink-adapter-serve/1", leg });
      const served = { calls: 0 };
      const answered: string[] = [];
      for (const { what, line, conversation, stopAt } of rows) {
        const asked = await child.ask(line, conversation ? kinkOf(replies, served, stopAt) : undefined);
        const once = await oneShotConversation([adapter], line, env, conversation ? kinkOf(replies, { calls: 0 }, stopAt) : undefined);
        expect({ what, ...asked.row, said: asked.said }).toEqual({ what, ...once.row, said: once.said });
        if (asked.row.status === 0 && asked.row.stdout !== "") answered.push(JSON.parse(asked.row.stdout).end);
      }
      child.close();
      // The sequence holds answers of several ends, and, where the records were made on a host
      // like this one (a call's session names the host's memory guard and stack limit, so on
      // another host no record answers and every conversation is unrecorded), a conversation
      // served from the records.
      expect(answered).toContain("could-not-apply");
      if (served.calls > 0) expect(answered).toContain("final");
      else console.warn(`${leg}: no call record answers on this host: every conversation was unrecorded`);
    }, MINUTES);
  });
}
