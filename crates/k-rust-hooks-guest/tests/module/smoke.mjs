// Runs the toy hook module (examples/toy_module.rs) the way a host does, with no imports:
//   node smoke.mjs MODULE.wasm
// It checks the manifest's header and names, evaluates every entry, and checks that defective
// requests give an encoded Failed outcome rather than a trap.
import { readFileSync } from "node:fs";

const bytes = readFileSync(process.argv[2]);
const module = new WebAssembly.Module(bytes);
let failures = 0;
const check = (name, got, want) => {
  const ok = JSON.stringify(got) === JSON.stringify(want);
  if (!ok) failures++;
  console.log(`${ok ? "ok  " : "FAIL"} ${name}${ok ? "" : `: got ${JSON.stringify(got)}, want ${JSON.stringify(want)}`}`);
};

check("imports", WebAssembly.Module.imports(module), []);
check(
  "exports",
  WebAssembly.Module.exports(module)
    .filter((e) => ["memory", "alloc", "dealloc", "manifest", "evaluate"].includes(e.name))
    .map((e) => `${e.name}:${e.kind}`)
    .sort(),
  ["alloc:function", "dealloc:function", "evaluate:function", "manifest:function", "memory:memory"],
);
const instance = new WebAssembly.Instance(module, {}); // no imports offered
const e = instance.exports;

// A span is an i64 (a BigInt in JS): the address in the low 32 bits, the length in the high.
const take = (span) => {
  const ptr = Number(span & 0xffffffffn);
  const len = Number(span >> 32n);
  if (ptr + len > e.memory.buffer.byteLength) throw new Error(`span ${ptr}+${len} outside memory`);
  const out = Buffer.from(new Uint8Array(e.memory.buffer, ptr, len)); // a copy
  e.dealloc(ptr, len);
  return out;
};
const evaluate = (request) => {
  const ptr = e.alloc(request.length);
  new Uint8Array(e.memory.buffer).set(request, ptr);
  const outcome = take(e.evaluate(ptr, request.length));
  e.dealloc(ptr, request.length);
  return outcome;
};

// The encoding (docs/hook-module-abi.md, "Encoding"), as much as the checks need.
const u32 = (n) => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };
const cat = (...parts) => Buffer.concat(parts.map((p) => Buffer.from(p)));
const bytesOf = (b) => cat(u32(b.length), b);
const intBytes = (n) => { // shortest big-endian two's complement; zero is empty
  if (n === 0n) return Buffer.alloc(0);
  let len = 1;
  while (n < -(1n << BigInt(8 * len - 1)) || n >= 1n << BigInt(8 * len - 1)) len++;
  let v = BigInt.asUintN(8 * len, n);
  const out = Buffer.alloc(len);
  for (let i = len - 1; i >= 0; i--) { out[i] = Number(v & 0xffn); v >>= 8n; }
  return out;
};
const int = (n) => cat([0x00], bytesOf(intBytes(n)));
const bytesValue = (b) => cat([0x02], bytesOf(b));
const pair = (a, b) => cat([0x04], u32(0), u32(2), int(a), int(b));
const value = (v) => cat([0x00], v); // Reading::Value
const MISMATCH = Buffer.from([0x01]);
const request = (entry, ...readings) => cat(u32(entry), u32(readings.length), ...readings);

class Reader {
  constructor(b) { this.b = b; this.at = 0; }
  u8() { return this.b[this.at++]; }
  u32() { const n = this.b.readUInt32LE(this.at); this.at += 4; return n; }
  bytes() { const n = this.u32(); const out = this.b.subarray(this.at, this.at + n); this.at += n; return out; }
  string() { return this.bytes().toString("utf8"); }
  int() {
    const b = this.bytes();
    let n = 0n;
    for (const byte of b) n = (n << 8n) | BigInt(byte);
    return b.length && b[0] >= 0x80 ? n - (1n << BigInt(8 * b.length)) : n;
  }
  value() {
    const tag = this.u8();
    switch (tag) {
      case 0x00: return { Int: this.int().toString() };
      case 0x02: return { Bytes: [...this.bytes()] };
      case 0x04: {
        const requirement = this.u32();
        const fields = Array.from({ length: this.u32() }, () => this.value());
        return { Constructed: { requirement, fields } };
      }
      default: throw new Error(`value tag ${tag}`);
    }
  }
  outcome() {
    const tag = this.u8();
    switch (tag) {
      case 0x00: return { Value: this.value() };
      case 0x01: return "Undefined(Stated)";
      case 0x04: return "NotApplicable";
      case 0x05: return { Failed: this.string() };
      default: throw new Error(`outcome tag ${tag}`);
    }
  }
  end() { if (this.at !== this.b.length) throw new Error(`${this.b.length - this.at} trailing bytes`); }
}
const outcome = (b) => { const r = new Reader(b); const o = r.outcome(); r.end(); return o; };

// The manifest.
const manifest = take(e.manifest());
check("manifest magic and version", manifest.subarray(0, 8).toString("hex"), "006b686d01000000");
{
  const r = new Reader(manifest);
  r.at = 8;
  const provider = r.string();
  const namespaces = Array.from({ length: r.u32() }, () => r.string());
  const entries = r.u32();
  check("manifest provider, namespaces, entries", [provider, namespaces, entries, r.string()], ["toy", ["TOY"], 5, "TOY.add"]);
}
check("manifest is the same bytes again", take(e.manifest()).equals(manifest), true);
console.log(`     manifest: ${manifest.length} bytes`);

// The entries, in manifest order: add, mul, div, reverse, swap.
const big = 1n << 70n;
check("TOY.add(2^70, 5)", outcome(evaluate(request(0, value(int(big)), value(int(5n))))), { Value: { Int: (big + 5n).toString() } });
check("TOY.mul(2^70, -3)", outcome(evaluate(request(1, value(int(big)), value(int(-3n))))), { Value: { Int: (big * -3n).toString() } });
check("TOY.div(-2^70, 7)", outcome(evaluate(request(2, value(int(-big)), value(int(7n))))), { Value: { Int: (-big / 7n).toString() } });
check("TOY.div(1, 0)", outcome(evaluate(request(2, value(int(1n)), value(int(0n))))), "Undefined(Stated)");
check("TOY.reverse(010203)", outcome(evaluate(request(3, value(bytesValue([1, 2, 3]))))), { Value: { Bytes: [3, 2, 1] } });
check(
  "TOY.swap(Pair(1, 2))",
  outcome(evaluate(request(4, value(pair(1n, 2n))))),
  { Value: { Constructed: { requirement: 0, fields: [{ Int: "2" }, { Int: "1" }] } } },
);
check("TOY.add(2, opaque)", outcome(evaluate(request(0, value(int(2n)), Buffer.from([0x02])))), "NotApplicable");
{
  const add = request(0, value(int(40n)), value(int(2n)));
  const first = evaluate(add);
  evaluate(request(3, value(bytesValue(new Uint8Array(1000).fill(7)))));
  check("a request gives the same bytes after other calls", evaluate(add).equals(first), true);
}

// Defective requests are Failed outcomes, not traps.
const failed = (name, req, prefix) => {
  const o = outcome(evaluate(req));
  check(name, typeof o.Failed === "string" && o.Failed.startsWith(prefix), true);
  console.log(`     ${JSON.stringify(o)}`);
};
failed("an empty request", Buffer.alloc(0), "toy: the request does not decode");
failed("an unknown reading tag", request(0, Buffer.from([0x7f]), Buffer.from([0x02])), "toy: the request does not decode");
failed("trailing bytes", cat(request(0, value(int(1n)), value(int(1n))), [0]), "toy: the request does not decode");
failed("an entry outside the manifest", request(9), "toy: a request of entry 9");
failed("a wrong arity", request(0, value(int(1n))), "toy: TOY.add: 1 readings");
failed("a top-level mismatch", request(4, MISMATCH), "toy: TOY.swap: argument 0 is a top-level mismatch");
failed("a reading of another kind", request(3, value(int(1n))), "toy: TOY.reverse: argument 0 is not a reading");

console.log(`     memory: ${e.memory.buffer.byteLength} bytes`);
process.exit(failures ? 1 : 0);
