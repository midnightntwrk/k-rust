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
  constructor(argv: string[]) {
    this.child = spawn("bun", argv, { cwd: native, stdio: ["pipe", "pipe", "inherit"] });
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
  async ask(line: string): Promise<{ row: Row & { oneshot?: boolean; restart?: boolean } }> {
    this.child.stdin!.write(line + "\n");
    return this.next();
  }
  close() {
    this.child.stdin!.end();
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
