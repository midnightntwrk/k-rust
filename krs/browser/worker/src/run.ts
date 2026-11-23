// Runs in the worker: a krs bundle's backend (k-rust-wasm), loaded in the worker's `init`.
//
// The bundle is loaded by its own loader (`loader.js`, krs/crates/krs-cli/src/command/bundle/
// loader.js), whose bytes are checked against the bundle's manifest before they are imported. The
// loader checks every other file, initializes k-rust-wasm, loads each hook module through a
// HookHost (hooks.ts) — k-rust-wasm validates it and instruments it with a fuel meter, the host
// compiles the instrumented copy and reads its manifest, k-rust-wasm registers it — and creates
// the backend with `createBackendWasm`, whose table serves the registered modules, in the
// bundle's rewrite order. All of it happens before the worker reports ready, and a replacement
// worker does it again from the same `init` (controller.ts, "Time limit").
//
// A run is one synchronous call of a backend method. Its hook calls are synchronous too, so
// nothing here can end a run that does not end: the controller does, by terminating the worker.

import { HookHost, installHookHost } from "./hooks.ts";
import { type RunBundle, RUN_OPERATIONS, type RunOperation } from "./protocol.ts";

/** The manifest's file name in a bundle (bundle.rs `MANIFEST`). */
const MANIFEST = "manifest.json";

/** The k-rust-wasm `WasmBackend` methods a run calls. */
type Backend = Record<RunOperation, (options: string) => string>;

/** The part of the bundle loader's module this file uses (loader.js `loadBundle`). */
interface BundleLoader {
  BUNDLE_FORMAT: string;
  loadBundle(
    base: string,
    options: {
      HookHost: typeof HookHost;
      installHookHost: typeof installHookHost;
      manifestSha256?: string;
    },
  ): Promise<{ backend: unknown }>;
}

interface LoaderEntry {
  path: string;
  sha256: string;
  bytes: number;
}

/** What a run's call ended with. */
export type RunOutcome =
  | { ok: true; result: string }
  | {
      ok: false;
      message: string;
      /**
       * The engine trapped (a Rust panic or an engine limit inside k-rust-wasm): its instance
       * may be left inconsistent, so the worker is replaced before the next job.
       */
      trapped: boolean;
    };

/** A loaded bundle's backend. */
export class Runner {
  readonly #backend: Backend;

  private constructor(backend: Backend) {
    this.#backend = backend;
  }

  /** Loads the bundle at `bundle.url` (see the head of this file). Throws what the loader refuses. */
  static async open(bundle: RunBundle): Promise<Runner> {
    const base = bundle.url.endsWith("/") ? bundle.url : `${bundle.url}/`;
    const manifestBytes = await fetchBytes(new URL(MANIFEST, base));
    if (bundle.manifestSha256 !== undefined) {
      const digest = await sha256(manifestBytes);
      if (digest !== bundle.manifestSha256) {
        throw new Error(`${MANIFEST}: its SHA-256 is ${digest}, the page pins ${bundle.manifestSha256}`);
      }
    }
    const manifest = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(manifestBytes)) as { loader?: LoaderEntry };
    const entry = manifest.loader;
    if (entry === undefined || typeof entry.path !== "string") throw new Error(`${MANIFEST}: no loader entry`);
    const loaderUrl = new URL(entry.path, base);
    if (!loaderUrl.href.startsWith(new URL(base).href)) throw new Error(`${entry.path}: outside the bundle`);
    const loaderBytes = await fetchBytes(loaderUrl);
    if (loaderBytes.byteLength !== entry.bytes || (await sha256(loaderBytes)) !== entry.sha256) {
      throw new Error(`${entry.path}: differs from the manifest`);
    }
    const loader = (await importThroughBlob(loaderBytes)) as BundleLoader;
    const loaded = await loader.loadBundle(base, {
      HookHost,
      installHookHost,
      ...(bundle.manifestSha256 === undefined ? {} : { manifestSha256: bundle.manifestSha256 }),
    });
    const backend = loaded.backend as Partial<Backend> | null;
    for (const operation of RUN_OPERATIONS) {
      if (typeof backend?.[operation] !== "function") throw new Error(`the bundle's backend has no ${operation}`);
    }
    return new Runner(backend as Backend);
  }

  /** One backend operation on `options` (JSON text). Never throws. */
  run(operation: RunOperation, options: string): RunOutcome {
    if (!RUN_OPERATIONS.includes(operation)) return { ok: false, message: `unknown operation ${String(operation)}`, trapped: false };
    try {
      return { ok: true, result: this.#backend[operation](options) };
    } catch (error) {
      return {
        ok: false,
        message: error instanceof Error ? error.message : String(error),
        trapped: error instanceof WebAssembly.RuntimeError || error instanceof RangeError,
      };
    }
  }
}

async function fetchBytes(url: URL): Promise<Uint8Array<ArrayBuffer>> {
  const response = await fetch(url);
  if (!response.ok) throw new Error(`${url.href}: ${response.status} ${response.statusText}`);
  return new Uint8Array(await response.arrayBuffer());
}

async function sha256(bytes: Uint8Array<ArrayBuffer>): Promise<string> {
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
  return Array.from(digest, (byte) => byte.toString(16).padStart(2, "0")).join("");
}

/** Imports the ES module whose text is `source`, so that what runs is what was checked. */
async function importThroughBlob(source: Uint8Array<ArrayBuffer>): Promise<unknown> {
  const url = URL.createObjectURL(new Blob([source], { type: "text/javascript" }));
  try {
    return await import(/* @vite-ignore */ url);
  } finally {
    URL.revokeObjectURL(url);
  }
}
