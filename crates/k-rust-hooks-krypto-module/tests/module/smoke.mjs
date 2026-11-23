// Runs KRYPTO's hook module the way a host does, with no imports:
//   node smoke.mjs MODULE.wasm
// It decodes the whole manifest and checks its provider, namespaces, entries and names, then
// evaluates every entry on known-answer vectors (k-rust-hooks-krypto's test vectors, HM-02's
// spike vectors, node's own digests and signatures), including the outcomes outside the
// documented domains: the chosen failure values of the ECDSA entries and the undescribed
// `\bottom` of a BN128 sum, product or pairing of a non-point.
import { readFileSync } from "node:fs";
import crypto from "node:crypto";

const bytes = readFileSync(process.argv[2]);
const module = new WebAssembly.Module(bytes);
let failures = 0;
let checks = 0;
const check = (name, got, want) => {
  checks++;
  const ok = JSON.stringify(got) === JSON.stringify(want);
  if (!ok) failures++;
  console.log(`${ok ? "ok  " : "FAIL"} ${name}${ok ? "" : `: got ${JSON.stringify(got)}, want ${JSON.stringify(want)}`}`);
};

check("imports", WebAssembly.Module.imports(module), []);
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
const evaluateBytes = (request) => {
  const ptr = e.alloc(request.length);
  new Uint8Array(e.memory.buffer).set(request, ptr);
  const outcome = take(e.evaluate(ptr, request.length));
  e.dealloc(ptr, request.length);
  return outcome;
};

// The encoding (docs/hook-module-abi.md, "Encoding").
const u32 = (n) => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };
const cat = (...parts) => Buffer.concat(parts.map((p) => Buffer.from(p)));
const seq = (items) => cat(u32(items.length), ...items);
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
// Values.
const vInt = (n) => cat([0x00], bytesOf(intBytes(BigInt(n))));
const vBytes = (b) => cat([0x02], bytesOf(b));
const vConstructed = (requirement, fields) => cat([0x04], u32(requirement), seq(fields));
// Readings.
const value = (v) => cat([0x00], v);
const MISMATCH = Buffer.from([0x01]);
const OPAQUE = Buffer.from([0x02]);
const list = (elements, complete = true) => cat([0x03], [complete ? 1 : 0], seq(elements));

class Reader {
  constructor(b) { this.b = b; this.at = 0; }
  u8() { if (this.at >= this.b.length) throw new Error("past the end"); return this.b[this.at++]; }
  u32() { const n = this.b.readUInt32LE(this.at); this.at += 4; return n; }
  flag() { const f = this.u8(); if (f > 1) throw new Error(`flag ${f}`); return f === 1; }
  bytes() {
    const n = this.u32();
    if (this.at + n > this.b.length) throw new Error("bytes past the end");
    const out = this.b.subarray(this.at, this.at + n); this.at += n; return out;
  }
  string() { return this.bytes().toString("utf8"); }
  seq(item) { return Array.from({ length: this.u32() }, () => item()); }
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
      case 0x01: return { Bool: this.flag() };
      case 0x02: return { Bytes: this.bytes().toString("hex") };
      case 0x03: return { String: this.string() };
      case 0x04: {
        const requirement = this.u32();
        return { Constructed: { requirement, fields: this.seq(() => this.value()) } };
      }
      case 0x05: return { List: this.seq(() => this.value()) };
      default: throw new Error(`value tag ${tag}`);
    }
  }
  alternative() {
    const tag = this.u8();
    switch (tag) {
      case 0x00: return { Value: this.value() };
      case 0x01: return { Argument: this.u32() };
      default: throw new Error(`alternative tag ${tag}`);
    }
  }
  chosenClass() {
    const tag = this.u8();
    if (tag !== 0x00) throw new Error(`chosen class ${tag}`);
    return "OutsideDomain";
  }
  outcome() {
    const tag = this.u8();
    switch (tag) {
      case 0x00: return { Value: this.value() };
      case 0x01: return "Undefined(Stated)";
      case 0x02: return { Undescribed: this.seq(() => this.alternative()) };
      case 0x03: {
        const v = this.value();
        const cls = this.chosenClass();
        return { Chosen: { value: v, class: cls, alternatives: this.seq(() => this.alternative()) } };
      }
      case 0x04: return "NotApplicable";
      case 0x05: return { Failed: this.string() };
      default: throw new Error(`outcome tag ${tag}`);
    }
  }
  builtinSort() { return ["Int", "Bool", "Bytes", "String"][this.u8()] ?? (() => { throw new Error("sort"); })(); }
  kind() {
    const tag = this.u8();
    switch (tag) {
      case 0x00: return this.builtinSort();
      case 0x01: return `C${this.u32()}`;
      case 0x02: return `List(${this.kind()})`;
      default: throw new Error(`kind tag ${tag}`);
    }
  }
  entry() {
    return {
      name: this.string(),
      aliases: this.seq(() => this.string()),
      requirements: this.seq(() => `${this.string()}(${this.seq(() => this.builtinSort()).join(", ")})`),
      parameters: this.seq(() => this.kind()),
      result: this.kind(),
      definedness: ["OnEveryArgument", "Partial"][this.u8()],
      mismatch: this.flag() ? this.outcome() : null,
      chosen: this.seq(() => this.chosenClass()),
    };
  }
  end() { if (this.at !== this.b.length) throw new Error(`${this.b.length - this.at} trailing bytes`); }
}
const outcome = (b) => { const r = new Reader(b); const o = r.outcome(); r.end(); return o; };

// The manifest, decoded in full.
const manifest = take(e.manifest());
check("manifest magic and version", manifest.subarray(0, 8).toString("hex"), "006b686d01000000");
const r = new Reader(manifest);
r.at = 8;
const provider = r.string();
const namespaces = r.seq(() => r.string());
const entries = r.seq(() => r.entry());
r.end();
check("manifest provider", provider, "k-rust-hooks-krypto");
check("manifest namespaces", namespaces, ["KRYPTO", "HASH", "SECP256K1"]);
check("manifest entries", entries.length, 15);
check("manifest entry names", entries.map((x) => x.name), [
  "KRYPTO.keccak256", "KRYPTO.sha256", "KRYPTO.sha3256", "KRYPTO.ripemd160",
  "KRYPTO.keccak256raw", "KRYPTO.sha256raw", "KRYPTO.sha512_256raw", "KRYPTO.ripemd160raw",
  "KRYPTO.ecdsaPubKey", "KRYPTO.ecdsaRecover",
  "KRYPTO.bn128valid", "KRYPTO.bn128g2valid", "KRYPTO.bn128add", "KRYPTO.bn128mul", "KRYPTO.bn128ate",
]);
// k-rust's crypto contract (k-rust-hooks-krypto's CRYPTO_CONTRACT_HOOKS).
check("names and aliases are the 20 contract names", entries.flatMap((x) => [x.name, ...x.aliases]).sort(), [
  "HASH.keccak256", "HASH.ripemd160", "HASH.sha256", "HASH.sha3_256",
  "KRYPTO.bn128add", "KRYPTO.bn128ate", "KRYPTO.bn128g2valid", "KRYPTO.bn128mul", "KRYPTO.bn128valid",
  "KRYPTO.ecdsaPubKey", "KRYPTO.ecdsaRecover", "KRYPTO.keccak256", "KRYPTO.keccak256raw",
  "KRYPTO.ripemd160", "KRYPTO.ripemd160raw", "KRYPTO.sha256", "KRYPTO.sha256raw", "KRYPTO.sha3256",
  "KRYPTO.sha512_256raw", "SECP256K1.ecdsaRecover",
]);
const byName = Object.fromEntries(entries.map((x, i) => [x.name, { ...x, index: i }]));
const undescribedArgument0 = { Undescribed: [{ Argument: 0 }] };
const undescribedFalse = { Undescribed: [{ Value: { Bool: false } }] };
check("bn128valid", [byName["KRYPTO.bn128valid"].requirements, byName["KRYPTO.bn128valid"].parameters, byName["KRYPTO.bn128valid"].mismatch],
  [["G1Point(Int, Int)"], ["C0"], { Value: { Bool: false } }]);
check("bn128add", [byName["KRYPTO.bn128add"].parameters, byName["KRYPTO.bn128add"].result, byName["KRYPTO.bn128add"].mismatch, byName["KRYPTO.bn128add"].chosen],
  [["C0", "C0"], "C0", undescribedArgument0, ["OutsideDomain"]]);
check("bn128ate", [byName["KRYPTO.bn128ate"].requirements, byName["KRYPTO.bn128ate"].parameters, byName["KRYPTO.bn128ate"].mismatch],
  [["G1Point(Int, Int)", "G2Point(Int, Int, Int, Int)"], ["List(C0)", "List(C1)"], null]);
check("ecdsaRecover", [byName["KRYPTO.ecdsaRecover"].aliases, byName["KRYPTO.ecdsaRecover"].parameters, byName["KRYPTO.ecdsaRecover"].result, byName["KRYPTO.ecdsaRecover"].chosen],
  [["SECP256K1.ecdsaRecover"], ["Bytes", "Int", "Bytes", "Bytes"], "Bytes", ["OutsideDomain"]]);
check("manifest is the same bytes again", take(e.manifest()).equals(manifest), true);
console.log(`     manifest: ${manifest.length} bytes`);

const call = (name, ...readings) => {
  const entry = byName[name];
  if (!entry) throw new Error(`no entry ${name}`);
  return outcome(evaluateBytes(cat(u32(entry.index), seq(readings))));
};
const hex = (s) => Buffer.from(s, "hex");
const be32 = (n) => hex(n.toString(16).padStart(64, "0"));

// Digests: the four hex entries (String results) and the four raw ones (Bytes results).
const abc = Buffer.from("abc");
const fox = Buffer.from("The quick brown fox jumps over the lazy dog");
const large = Buffer.alloc(200 * 1024 + 7); // over three of the provider's 64 KiB chunks
for (let i = 0; i < large.length; i++) large[i] = (i * 31 + (i >> 8)) & 0xff;
const known = {
  keccak256: {
    "": "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
    abc: "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
    fox: "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15",
  },
  sha256: {
    "": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    abc: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
  },
  "sha3-256": {
    "": "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a",
    abc: "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532",
  },
  "sha512-256": {
    "": "c672b8d1ef56ed28ab87c3622c5114069bdd3ad7b8f9737498d0c01ecef0967a",
    abc: "53048e2681941ef99b2e29b76b4c7dabe4c2d0c634fc6d46e0e2f13107e7af23",
  },
  ripemd160: {
    "": "9c1185a5c5e9fc54612808977ee8f548b2258d31",
    abc: "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc",
  },
};
const inputs = { "": Buffer.alloc(0), abc, fox };
for (const [name, algorithm, raw] of [
  ["KRYPTO.keccak256", "keccak256", false],
  ["KRYPTO.sha256", "sha256", false],
  ["KRYPTO.sha3256", "sha3-256", false],
  ["KRYPTO.ripemd160", "ripemd160", false],
  ["KRYPTO.keccak256raw", "keccak256", true],
  ["KRYPTO.sha256raw", "sha256", true],
  ["KRYPTO.sha512_256raw", "sha512-256", true],
  ["KRYPTO.ripemd160raw", "ripemd160", true],
]) {
  const wrap = (digest) => ({ Value: raw ? { Bytes: digest } : { String: digest } });
  for (const [label, digest] of Object.entries(known[algorithm])) {
    check(`${name}(${JSON.stringify(label)})`, call(name, value(vBytes(inputs[label]))), wrap(digest));
  }
  // node's digest of a large input (keccak256 is not one of node's; it has the fox vector).
  if (algorithm !== "keccak256") {
    const want = crypto.createHash(algorithm).update(large).digest("hex");
    check(`${name}(${large.length} bytes) = node's`, call(name, value(vBytes(large))), wrap(want));
  }
  check(`${name}(opaque)`, call(name, OPAQUE), "NotApplicable");
}

// ECDSA over secp256k1.
const n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
const Gx = "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
const Gy = "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8";
const noPublicKey = { Chosen: { value: { String: "" }, class: "OutsideDomain", alternatives: [{ Value: { String: "00" } }] } };
const noRecoveredKey = { Chosen: { value: { Bytes: "" }, class: "OutsideDomain", alternatives: [{ Value: { Bytes: "00" } }] } };
check("ecdsaPubKey(1) = G", call("KRYPTO.ecdsaPubKey", value(vBytes(be32(1n)))), { Value: { String: Gx + Gy } });
const secret = crypto.createHash("sha256").update("k-rust HM-22a").digest();
const ecdh = crypto.createECDH("secp256k1");
ecdh.setPrivateKey(secret);
const publicKey = ecdh.getPublicKey().subarray(1).toString("hex"); // without the SEC1 tag
check("ecdsaPubKey(secret) = node's", call("KRYPTO.ecdsaPubKey", value(vBytes(secret))), { Value: { String: publicKey } });
for (const [label, s] of [["0", be32(0n)], ["the curve order", be32(n)], ["31 bytes", Buffer.alloc(31, 1)], ["33 bytes", Buffer.alloc(33, 1)], ["empty", Buffer.alloc(0)]]) {
  check(`ecdsaPubKey(${label}) is the chosen failure value`, call("KRYPTO.ecdsaPubKey", value(vBytes(s))), noPublicKey);
}
{
  const key = crypto.createPrivateKey({
    key: { kty: "EC", crv: "secp256k1", d: secret.toString("base64url"), x: hex(publicKey.slice(0, 64)).toString("base64url"), y: hex(publicKey.slice(64)).toString("base64url") },
    format: "jwk",
  });
  const message = Buffer.from("k-rust HM-22a recovery");
  const prehash = crypto.createHash("sha256").update(message).digest();
  const signature = crypto.sign("sha256", message, { key, dsaEncoding: "ieee-p1363" });
  let s = BigInt("0x" + signature.subarray(32).toString("hex"));
  if (s > n / 2n) s = n - s; // low-S form
  const rBytes = signature.subarray(0, 32);
  const recover = (v, hash = prehash, rr = rBytes, ss = be32(s)) =>
    call("KRYPTO.ecdsaRecover", value(vBytes(hash)), value(vInt(v)), value(vBytes(rr)), value(vBytes(ss)));
  const recovered = [27, 28].filter((v) => JSON.stringify(recover(v)) === JSON.stringify({ Value: { Bytes: publicKey } }));
  check("ecdsaRecover recovers node's signer under exactly one of v = 27, 28", recovered.length, 1);
  for (const [label, args] of [
    ["v = 29", [29]], ["v = 26", [26]], ["v = -1", [-1]], ["v = 256", [256]],
    ["a 31-byte hash", [27, prehash.subarray(1)]], ["a 31-byte r", [27, prehash, rBytes.subarray(1)]],
    ["s = 0", [27, prehash, rBytes, be32(0n)]], ["s = the curve order", [27, prehash, rBytes, be32(n)]],
  ]) {
    check(`ecdsaRecover with ${label} is the chosen failure value`, recover(...args), noRecoveredKey);
  }
  check("ecdsaRecover(opaque v)", call("KRYPTO.ecdsaRecover", value(vBytes(prehash)), OPAQUE, value(vBytes(rBytes)), value(vBytes(be32(s)))), "NotApplicable");
}

// alt_bn128 (EIP-196, EIP-197). G1 points are `G1Point(x, y)` (requirement 0); G2 points are
// `G2Point(x.c0, x.c1, y.c0, y.c1)`, requirement 0 of bn128g2valid and 1 of bn128ate.
const p = 21888242871839275222246405745257275088696311157297823662689037894645226208583n;
const order = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const g1 = (x, y) => vConstructed(0, [vInt(x), vInt(y)]);
const g2 = (requirement, [a, b, c, d]) => vConstructed(requirement, [vInt(a), vInt(b), vInt(c), vInt(d)]);
const point = (x, y) => ({ Value: { Constructed: { requirement: 0, fields: [{ Int: BigInt(x).toString() }, { Int: BigInt(y).toString() }] } } });
const G = g1(1n, 2n);
const negG = g1(1n, p - 2n);
const offCurve = g1(1n, 3n);
const twoG = [0x030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3n, 0x15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4n];
const H = [
  10857046999023057135944570762232829481370756359578518086990519993285655852781n,
  11559732032986387107991004021392285783925812861821192530917403151452391805634n,
  8495653923123431417604973247489272438418190587263600148770280649306958101930n,
  4082367875863433681332203403145435568316851327593401208105741076214120093531n,
];
// ethereum/execution-specs' one_point_not_in_subgroup, c0 first.
const notInSubgroup = [8n, 0n, 0x2588360d269af2cd3e0803839ea274c2b8f062a6308e8da85fd774c26f1bcb87n, 0x00d3270b7da683f988d3889abcdad9776ecd45abaca689f1118c3fd33404b439n];
const bool = (b) => ({ Value: { Bool: b } });

check("bn128valid(G)", call("KRYPTO.bn128valid", value(G)), bool(true));
check("bn128valid(0, 0) (infinity)", call("KRYPTO.bn128valid", value(g1(0n, 0n))), bool(true));
check("bn128valid(1, 3) (off the curve)", call("KRYPTO.bn128valid", value(offCurve)), bool(false));
check("bn128valid(p + 1, 2) (not below the modulus)", call("KRYPTO.bn128valid", value(g1(p + 1n, 2n))), bool(false));
check("bn128valid(-1, 2) (negative)", call("KRYPTO.bn128valid", value(g1(-1n, 2n))), bool(false));
check("bn128valid(opaque)", call("KRYPTO.bn128valid", OPAQUE), "NotApplicable");
check("bn128g2valid(H)", call("KRYPTO.bn128g2valid", value(g2(0, H))), bool(true));
check("bn128g2valid(0, 0, 0, 0) (infinity)", call("KRYPTO.bn128g2valid", value(g2(0, [0n, 0n, 0n, 0n]))), bool(true));
check("bn128g2valid(H with c0, c1 swapped)", call("KRYPTO.bn128g2valid", value(g2(0, [H[1], H[0], H[3], H[2]]))), bool(false));
check("bn128g2valid(a point outside the subgroup)", call("KRYPTO.bn128g2valid", value(g2(0, notInSubgroup))), bool(false));

check("bn128add(G, G) = 2G", call("KRYPTO.bn128add", value(G), value(G)), point(...twoG));
check("bn128add(G, -G) = 0", call("KRYPTO.bn128add", value(G), value(negG)), point(0n, 0n));
check("bn128add(0, G) = G", call("KRYPTO.bn128add", value(g1(0n, 0n)), value(G)), point(1n, 2n));
check("bn128add(G, (1, 3)) is undescribed", call("KRYPTO.bn128add", value(G), value(offCurve)), undescribedArgument0);
check("bn128add((1, 3), opaque) is undescribed", call("KRYPTO.bn128add", value(offCurve), OPAQUE), undescribedArgument0);
check("bn128add(G, opaque)", call("KRYPTO.bn128add", value(G), OPAQUE), "NotApplicable");

check("bn128mul(G, 2) = 2G", call("KRYPTO.bn128mul", value(G), value(vInt(2n))), point(...twoG));
check("bn128mul(G, r + 2) = 2G", call("KRYPTO.bn128mul", value(G), value(vInt(order + 2n))), point(...twoG));
check("bn128mul(G, r) = 0", call("KRYPTO.bn128mul", value(G), value(vInt(order))), point(0n, 0n));
check("bn128mul(G, -1) = -G", call("KRYPTO.bn128mul", value(G), value(vInt(-1n))), point(1n, p - 2n));
check("bn128mul(G, 0) = 0", call("KRYPTO.bn128mul", value(G), value(vInt(0n))), point(0n, 0n));
check("bn128mul((1, 3), 2) is undescribed", call("KRYPTO.bn128mul", value(offCurve), value(vInt(2n))), undescribedArgument0);
check("bn128mul(G, opaque)", call("KRYPTO.bn128mul", value(G), OPAQUE), "NotApplicable");

const Q = value(g2(1, H));
check("bn128ate([], []) = true", call("KRYPTO.bn128ate", list([]), list([])), bool(true));
check("bn128ate([G], [H]) = false", call("KRYPTO.bn128ate", list([value(G)]), list([Q])), bool(false));
check("bn128ate([G, -G], [H, H]) = true", call("KRYPTO.bn128ate", list([value(G), value(negG)]), list([Q, Q])), bool(true));
check("bn128ate([2G, -G, -G], [H, H, H]) = true",
  call("KRYPTO.bn128ate", list([value(g1(...twoG)), value(negG), value(negG)]), list([Q, Q, Q])), bool(true));
check("bn128ate([G], []) is undescribed", call("KRYPTO.bn128ate", list([value(G)]), list([])), undescribedFalse);
check("bn128ate([(1, 3)], [H]) is undescribed", call("KRYPTO.bn128ate", list([value(offCurve)]), list([Q])), undescribedFalse);
check("bn128ate([G], [outside the subgroup]) is undescribed",
  call("KRYPTO.bn128ate", list([value(G)]), list([value(g2(1, notInSubgroup))])), undescribedFalse);
check("bn128ate([G, ...], [H]) (an incomplete list)", call("KRYPTO.bn128ate", list([value(G)], false), list([Q])), "NotApplicable");

// Defective requests are Failed outcomes from the glue, not traps.
const failed = (name, o, prefix) => {
  check(name, typeof o.Failed === "string" && o.Failed.startsWith(prefix), true);
  console.log(`     ${JSON.stringify(o)}`);
};
failed("a top-level mismatch", call("KRYPTO.bn128add", value(G), MISMATCH), "k-rust-hooks-krypto: KRYPTO.bn128add: argument 1 is a top-level mismatch");
failed("a G2 element at G1's requirement", call("KRYPTO.bn128ate", list([value(G)]), list([value(g2(0, H))])), "k-rust-hooks-krypto: KRYPTO.bn128ate: argument 1 is not a reading");
failed("an entry outside the manifest", outcome(evaluateBytes(cat(u32(15), seq([])))), "k-rust-hooks-krypto: a request of entry 15");
failed("an empty request", outcome(evaluateBytes(Buffer.alloc(0))), "k-rust-hooks-krypto: the request does not decode");
{
  const again = cat(u32(byName["KRYPTO.bn128mul"].index), seq([value(G), value(vInt(order + 2n))]));
  const first = evaluateBytes(again);
  call("KRYPTO.sha256", value(vBytes(large)));
  check("a request gives the same bytes after other calls", evaluateBytes(again).equals(first), true);
}

console.log(`     ${checks} checks, ${failures} failed; memory: ${e.memory.buffer.byteLength} bytes`);
process.exit(failures ? 1 : 0);
