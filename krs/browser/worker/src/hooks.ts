// Hook modules (docs/hook-module-abi.md) in the page's own WebAssembly engine: the JS side of
// k-rust-wasm's browser provider (crates/k-rust-wasm/src/hooks.rs, HM-60a).
//
// k-rust-wasm validates a module and computes its identity before anything here instantiates it,
// decodes and checks the manifest and every outcome, and polls once per call. This side holds one
// compiled `WebAssembly.Module` per identity and runs each call in a fresh `Instance`, so no call
// sees state an earlier one left (the ABI's "State between calls"). Every hook call is
// synchronous: k-rust-wasm calls `globalThis.kRustHooks.callHook` from inside one of its exports,
// so the host must run in a worker (synchronous instantiation) and must not call back into
// k-rust-wasm while it answers.
//
// A call's answer is a reply, a tag byte and its body (hooks.rs, "Replies"): the span's bytes, a
// trap, a failure without a trap, or an exhausted resource.

/** The k-rust-wasm exports a host needs (`validateHookModule`, `registerHookModule`). */
export interface HookModuleBindings {
  /** Loading steps 1 and 2; throws the validator's diagnostic. */
  validateHookModule(bytes: Uint8Array): ValidatedHookModule;
  /** Loading steps 4 and 5 on the reply to one call of `manifest`; throws the refusal. */
  registerHookModule(identity: string, manifestReply: Uint8Array): string;
}

/** k-rust-wasm's `ValidatedHookModule`. */
export interface ValidatedHookModule {
  /** The SHA-256 of the validated bytes, lowercase hexadecimal. */
  readonly identity: string;
  /** The bytes to instantiate (HM-60b's instrumented module replaces the original there). */
  readonly bytes: Uint8Array<ArrayBuffer>;
  /** A call after which the module's memory exceeds this many bytes is a memory stop. */
  readonly memoryCapBytes: number;
  free(): void;
}

/** What `registerHookModule` reports of a module it serves. */
export interface RegisteredHookModule {
  identity: string;
  provider: string;
  namespaces: string[];
  entries: string[];
}

/** The import k-rust-wasm calls (`#[wasm_bindgen(js_namespace = kRustHooks, js_name = callHook)]`). */
export interface HookImport {
  callHook(module: string, entry: number, args: Uint8Array): Uint8Array;
}

const RETURNED = 0x00;
const TRAPPED = 0x01;
const FAILED = 0x02;
const EXHAUSTED = 0x03;
const MEMORY = 0x01;
const STACK = 0x03;

interface HookExports {
  memory: WebAssembly.Memory;
  alloc: (len: number) => number;
  dealloc: (ptr: number, len: number) => void;
  manifest: () => bigint;
  evaluate: (ptr: number, len: number) => bigint;
}

interface LoadedModule {
  module: WebAssembly.Module;
  memoryCapBytes: number;
}

/** The span a call returned, and the request buffer the host allocated for it, if any. */
interface Returned {
  span: bigint;
  request: [ptr: number, len: number] | null;
}

/** How a call ended other than with a span, as the reply to give. */
class Ended {
  readonly reply: Uint8Array;
  constructor(reply: Uint8Array) {
    this.reply = reply;
  }
}

function withText(tag: number, message: string): Uint8Array {
  const body = new TextEncoder().encode(message);
  const reply = new Uint8Array(1 + body.byteLength);
  reply[0] = tag;
  reply.set(body, 1);
  return reply;
}

function failed(message: string): Ended {
  return new Ended(withText(FAILED, message));
}

function exhausted(resource: number): Ended {
  return new Ended(Uint8Array.of(EXHAUSTED, resource));
}

function messageOf(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

// What an import-free module's code can throw: a `WebAssembly.RuntimeError` is a trap (the
// module's defect); a `RangeError` (V8, JavaScriptCore) or an `InternalError` (SpiderMonkey,
// "too much recursion") is the engine's call stack running out, a stop like the desktop's stack
// limit. Only the module's own calls are classified this way, so no error of this file's code
// (a typed-array view out of range is a RangeError too) is mistaken for a stack overflow.
function classify(what: string, error: unknown): Ended {
  if (error instanceof WebAssembly.RuntimeError) return new Ended(withText(TRAPPED, `${what} trapped: ${error.message}`));
  if (error instanceof RangeError || (error instanceof Error && error.name === "InternalError")) return exhausted(STACK);
  return failed(`${what} failed: ${messageOf(error)}`);
}

/** Serves hook modules to k-rust-wasm. */
export class HookHost implements HookImport {
  readonly #bindings: HookModuleBindings;
  readonly #modules = new Map<string, LoadedModule>();

  constructor(bindings: HookModuleBindings) {
    this.#bindings = bindings;
  }

  /**
   * Loads a module: k-rust-wasm validates it first, then it is compiled (asynchronously),
   * instantiated once for its manifest, and registered. Throws the refusal's diagnostic.
   */
  async load(source: Uint8Array): Promise<RegisteredHookModule> {
    const validated = this.#bindings.validateHookModule(source);
    let identity: string;
    let bytes: Uint8Array<ArrayBuffer>;
    let memoryCapBytes: number;
    try {
      ({ identity, bytes, memoryCapBytes } = validated);
    } finally {
      validated.free();
    }
    let module: WebAssembly.Module;
    try {
      module = await WebAssembly.compile(bytes);
    } catch (error) {
      throw new Error(`the module does not compile: ${messageOf(error)}`);
    }
    if (this.#modules.has(identity)) throw new Error(`the module ${identity} is already loaded`);
    this.#modules.set(identity, { module, memoryCapBytes });
    try {
      const manifestReply = this.#run(identity, "manifest", (exports, memory, cap) => ({
        span: guarded(memory, cap, "manifest", () => exports.manifest()),
        request: null,
      }));
      return JSON.parse(this.#bindings.registerHookModule(identity, manifestReply)) as RegisteredHookModule;
    } catch (error) {
      this.#modules.delete(identity);
      throw error;
    }
  }

  /** The identities of the modules loaded. */
  identities(): string[] {
    return [...this.#modules.keys()];
  }

  /**
   * Evaluating steps 3 to 5 in a fresh instance: `alloc`, the copy of the request, `evaluate`,
   * the span's bytes, then `dealloc` of both buffers. Never throws: every end is a reply.
   */
  callHook(module: string, entry: number, args: Uint8Array): Uint8Array {
    try {
      return this.#run(module, "evaluate", (exports, memory, cap) => {
        const len = args.byteLength;
        const ptr = guarded(memory, cap, "alloc", () => exports.alloc(len | 0)) >>> 0;
        // Read after alloc returns: a growth detaches the buffer read before it.
        const size = memory.buffer.byteLength;
        if (ptr + len > size) throw failed(`alloc(${len}) returned ${ptr}, a buffer outside memory (${size} bytes)`);
        new Uint8Array(memory.buffer, ptr, len).set(args);
        const span = guarded(memory, cap, "evaluate", () => exports.evaluate(ptr | 0, len | 0));
        return { span, request: [ptr, len] };
      });
    } catch (error) {
      return withText(FAILED, `entry ${entry}: ${messageOf(error)}`);
    }
  }

  // One instantiation of `identity` with no imports, `call` on it, and the bytes of the span it
  // returns, as a reply; then `dealloc` of the request and the span, after their bytes are copied
  // out. The instance is dropped afterwards, so `dealloc` cannot affect a later call, and whatever
  // it does (a trap, a growth) is ignored: the reply is fixed before it runs, and the desktop
  // host, which the ABI lets skip it, does not run it at all.
  #run(
    identity: string,
    name: string,
    call: (exports: HookExports, memory: WebAssembly.Memory, cap: number) => Returned,
  ): Uint8Array {
    const loaded = this.#modules.get(identity);
    if (loaded === undefined) return withText(FAILED, `no hook module ${identity} is loaded`);
    try {
      let instance: WebAssembly.Instance;
      try {
        instance = new WebAssembly.Instance(loaded.module, {});
      } catch (error) {
        // A trap is the module's (a segment outside its memory); a RangeError is the engine
        // failing to allocate the instance's memory, a memory stop.
        if (error instanceof RangeError) throw exhausted(MEMORY);
        throw classify("instantiation", error);
      }
      const exports = instance.exports as unknown as HookExports;
      const memory = exports.memory;
      if (!(memory instanceof WebAssembly.Memory)) throw failed("no memory export");
      const returned = call(exports, memory, loaded.memoryCapBytes);
      const bits = BigInt.asUintN(64, returned.span);
      const ptr = Number(bits & 0xffffffffn);
      const len = Number(bits >> 32n);
      const size = memory.buffer.byteLength;
      if (ptr + len > size) throw failed(`${name} returned the span of ${len} bytes at ${ptr}, outside memory (${size} bytes)`);
      const reply = new Uint8Array(1 + len);
      reply[0] = RETURNED;
      reply.set(new Uint8Array(memory.buffer, ptr, len), 1);
      const frees: Array<[number, number]> = returned.request === null ? [] : [returned.request];
      frees.push([ptr, len]);
      for (const [freePtr, freeLen] of frees) {
        try {
          exports.dealloc(freePtr | 0, freeLen | 0);
        } catch {
          // Ignored: the reply is already fixed, and the instance is discarded.
        }
      }
      return reply;
    } catch (error) {
      if (error instanceof Ended) return error.reply;
      return withText(FAILED, `${name}: ${messageOf(error)}`);
    }
  }
}

// A call of the module's code, with the desktop's order of judgement: a memory that grew past the
// cap is a memory stop whatever the module did next (the desktop refuses that growth, and a
// module whose growth fails typically traps), then a thrown error is classified.
function guarded<T>(memory: WebAssembly.Memory, cap: number, what: string, call: () => T): T {
  let result: T;
  try {
    result = call();
  } catch (error) {
    if (memory.buffer.byteLength > cap) throw exhausted(MEMORY);
    throw classify(what, error);
  }
  if (memory.buffer.byteLength > cap) throw exhausted(MEMORY);
  return result;
}

/** Installs `host` as the import k-rust-wasm calls, `globalThis.kRustHooks.callHook`. */
export function installHookHost(host: HookHost, target: object = globalThis): void {
  const hooks: HookImport = { callHook: (module, entry, args) => host.callHook(module, entry, args) };
  (target as { kRustHooks?: HookImport }).kRustHooks = hooks;
}
