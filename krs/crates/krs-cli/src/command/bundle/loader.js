// The loader of a krs browser bundle (`krs bundle`, krs/crates/krs-cli/src/command/bundle.rs).
//
// A bundle is the engine k-rust-wasm (its module and the wasm-bindgen glue generated with it),
// the compiled definition (`definition.kore`, the KORE a desktop run hands its backend, and
// `rewrite-order.json`, the order in which a desktop run tries the rewrite rules of one priority),
// the hook modules (the bytes whose SHA-256 is each module's identity), this file, and `manifest.json`,
// which lists every file with its length and SHA-256. `loadBundle` fetches each file, checks it
// against the manifest, and uses only the bytes it checked:
//
// 1. k-rust-wasm: the glue is imported from its checked bytes and initialized with the checked
//    module's bytes, so neither is fetched a second time;
// 2. each hook module, in manifest order, through the page's `HookHost`
//    (krs/browser/worker/src/hooks.ts): k-rust-wasm validates it and computes its identity,
//    and instruments it with a fuel meter, then the host compiles the instrumented copy, reads its
//    manifest, and k-rust-wasm registers it. The identity k-rust-wasm reports must be the
//    manifest's digest (the digest of the bytes shipped, not of the instrumented copy the host
//    instantiates), and the module must serve the namespace the manifest names;
// 3. the definition, decoded as UTF-8, and its rewrite order, handed to a backend constructor
//    (`createBackend`).
//
// The page supplies the hook host: its `HookHost` class and `installHookHost`, which makes the
// host the import k-rust-wasm calls. k-rust-wasm calls the host synchronously and the host
// instantiates a module synchronously per call, so the page runs this in a worker. The digests
// are computed with `crypto.subtle`, which a secure context (https, or localhost) provides. The
// manifest itself is checked only when the page pins its digest (`manifestSha256`).
//
// The backend: the default `createBackend` calls k-rust-wasm's `createBackendWasm`, which
// evaluates the definition with the default hook table and every module registered before the
// call (step 2), and tries the rewrite rules of one priority in the bundle's order, so that a run
// takes the path a desktop run of the same definition takes. A page may pass its own
// `createBackend` (to set solver options, for one); it should pass `rewriteOrder` on.

/** The manifest format this loader reads (bundle.rs `FORMAT`). */
export const BUNDLE_FORMAT = "krs-browser-bundle/2";

/** The manifest's file name, in the bundle's directory. */
const MANIFEST = "manifest.json";

/**
 * @typedef {object} BundleFile
 * @property {string} path The file's path, relative to the bundle's directory.
 * @property {string} sha256 Its SHA-256, 64 lowercase hexadecimal digits.
 * @property {number} bytes Its length.
 */

/**
 * @typedef {object} BundleManifest
 * @property {string} format
 * @property {{ wasm: BundleFile, glue: BundleFile }} engine
 * @property {BundleFile & { mainModule: string, definitionIrSha256: string | null, rewriteOrder: BundleFile }} definition
 * @property {Array<BundleFile & { namespace: string }>} hookModules
 * @property {BundleFile} loader
 */

/**
 * The k-rust-wasm exports the loader and the hook host use.
 * @typedef {object} Engine
 * @property {(options: { module_or_path: BufferSource }) => Promise<unknown>} default
 * @property {(bytes: Uint8Array) => any} validateHookModule
 * @property {(identity: string, manifestReply: Uint8Array) => string} registerHookModule
 * @property {(options: string) => unknown} createBackendWasm
 */

/**
 * What `HookHost.load` reports (hooks.ts `RegisteredHookModule`).
 * @typedef {object} RegisteredHookModule
 * @property {string} identity
 * @property {string} provider
 * @property {string[]} namespaces
 * @property {string[]} entries
 */

/**
 * @typedef {object} HookHostLike
 * @property {(source: Uint8Array) => Promise<RegisteredHookModule>} load
 */

/**
 * @typedef {object} BackendInput
 * @property {Engine} engine The initialized k-rust-wasm.
 * @property {string} definitionKore The definition's text.
 * @property {string} mainModule The module the backend is created on.
 * @property {string[]} rewriteOrder The `UNIQUE_ID`s of the rules KRS items write, in the order a desktop run tries them (`rewrite-order.json`).
 * @property {RegisteredHookModule[]} registered The hook modules registered, in manifest order.
 */

/**
 * @template {HookHostLike} H
 * @typedef {object} LoadOptions
 * @property {new (bindings: { validateHookModule: Engine["validateHookModule"], registerHookModule: Engine["registerHookModule"] }) => H} HookHost
 * @property {(host: H, target?: object) => void} installHookHost
 * @property {object} [target] Where `installHookHost` installs the host (default: `globalThis`, where the glue looks up `kRustHooks`; another target is for tests).
 * @property {string} [manifestSha256] The manifest's SHA-256, when the page pins it.
 * @property {(input: URL) => Promise<Response>} [fetch] Default: `globalThis.fetch`.
 * @property {(source: Uint8Array<ArrayBuffer>) => Promise<unknown>} [importModule] Imports an ES module from its text's checked bytes (default: through a blob URL).
 * @property {(input: BackendInput) => unknown} [createBackend] The backend seam (see above).
 */

/**
 * @template {HookHostLike} H
 * @typedef {object} LoadedBundle
 * @property {BundleManifest} manifest
 * @property {Engine} engine
 * @property {H} host
 * @property {RegisteredHookModule[]} registered
 * @property {string} definitionKore
 * @property {string[]} rewriteOrder
 * @property {unknown} backend
 */

/**
 * Loads the bundle in the directory `base`, an absolute URL (a final `/` is added when absent).
 * Throws, naming the file, when a file is missing or differs from the manifest, and passes on
 * k-rust-wasm's and the host's refusals.
 *
 * @template {HookHostLike} H
 * @param {URL | string} base
 * @param {LoadOptions<H>} options
 * @returns {Promise<LoadedBundle<H>>}
 */
export async function loadBundle(base, options) {
  const directory = new URL(String(base).endsWith("/") ? String(base) : `${base}/`);
  const fetcher = options.fetch ?? ((input) => globalThis.fetch(input));
  const importModule = options.importModule ?? importThroughBlob;
  const createBackend = options.createBackend ?? createDefaultBackend;

  const manifestBytes = await fetchBytes(fetcher, new URL(MANIFEST, directory));
  if (options.manifestSha256 !== undefined) {
    const digest = await sha256(manifestBytes);
    if (digest !== options.manifestSha256) {
      throw new Error(`${MANIFEST}: its SHA-256 is ${digest}, the page pins ${options.manifestSha256}`);
    }
  }
  /** @type {BundleManifest} */
  const manifest = JSON.parse(utf8(MANIFEST, manifestBytes));
  if (manifest.format !== BUNDLE_FORMAT) {
    throw new Error(`${MANIFEST}: the format is ${JSON.stringify(manifest.format)}, this loader reads ${BUNDLE_FORMAT}`);
  }
  /** @param {BundleFile} file */
  const read = (file) => checkedBytes(fetcher, directory, file);

  // 1. k-rust-wasm, from the bytes checked.
  const [wasm, glue] = await Promise.all([read(manifest.engine.wasm), read(manifest.engine.glue)]);
  const engine = /** @type {Engine} */ (await importModule(glue));
  for (const name of ["default", "validateHookModule", "registerHookModule", "createBackendWasm"]) {
    if (typeof (/** @type {Record<string, unknown>} */ (engine))[name] !== "function") {
      throw new Error(`${manifest.engine.glue.path}: k-rust-wasm does not export ${name}`);
    }
  }
  await engine.default({ module_or_path: wasm });

  // 2. The hook modules, through the page's host.
  const host = new options.HookHost({
    validateHookModule: (bytes) => engine.validateHookModule(bytes),
    registerHookModule: (identity, reply) => engine.registerHookModule(identity, reply),
  });
  options.installHookHost(host, options.target ?? globalThis);
  /** @type {RegisteredHookModule[]} */
  const registered = [];
  for (const module of manifest.hookModules) {
    const bytes = await read(module);
    let loaded;
    try {
      loaded = await host.load(bytes);
    } catch (error) {
      throw new Error(`${module.path}: ${error instanceof Error ? error.message : String(error)}`);
    }
    if (loaded.identity !== module.sha256) {
      throw new Error(`${module.path}: k-rust-wasm gives the identity ${loaded.identity}, the manifest ${module.sha256}`);
    }
    if (!loaded.namespaces.includes(module.namespace)) {
      throw new Error(`${module.path}: the module serves ${loaded.namespaces.join(", ")}, not ${module.namespace}`);
    }
    registered.push(loaded);
  }

  // 3. The definition and its rewrite order.
  const definitionKore = utf8(manifest.definition.path, await read(manifest.definition));
  const orderFile = manifest.definition.rewriteOrder;
  const rewriteOrder = stringArray(orderFile.path, JSON.parse(utf8(orderFile.path, await read(orderFile))));
  const backend = createBackend({
    engine,
    definitionKore,
    mainModule: manifest.definition.mainModule,
    rewriteOrder,
    registered,
  });
  return { manifest, engine, host, registered, definitionKore, rewriteOrder, backend };
}

/**
 * The default backend: `createBackendWasm`, whose table serves the modules registered (step 2),
 * with the bundle's rewrite order.
 * @param {BackendInput} input
 * @returns {unknown}
 */
function createDefaultBackend({ engine, definitionKore, mainModule, rewriteOrder }) {
  return engine.createBackendWasm(JSON.stringify({ definitionKore, moduleName: mainModule, rewriteOrder }));
}

/**
 * `value`, checked to be an array of strings.
 * @param {string} what
 * @param {unknown} value
 * @returns {string[]}
 */
function stringArray(what, value) {
  if (!Array.isArray(value) || !value.every((item) => typeof item === "string")) {
    throw new Error(`${what}: not a JSON array of strings`);
  }
  return value;
}

/**
 * The bytes of `file`, checked against its length and SHA-256.
 * @param {(input: URL) => Promise<Response>} fetcher
 * @param {URL} directory
 * @param {BundleFile} file
 * @returns {Promise<Uint8Array<ArrayBuffer>>}
 */
async function checkedBytes(fetcher, directory, file) {
  const url = new URL(file.path, directory);
  if (!url.href.startsWith(directory.href)) throw new Error(`${file.path}: outside the bundle`);
  const bytes = await fetchBytes(fetcher, url);
  if (bytes.byteLength !== file.bytes) {
    throw new Error(`${file.path}: ${bytes.byteLength} bytes, the manifest names ${file.bytes}`);
  }
  const digest = await sha256(bytes);
  if (digest !== file.sha256) {
    throw new Error(`${file.path}: its SHA-256 is ${digest}, the manifest names ${file.sha256}`);
  }
  return bytes;
}

/**
 * @param {(input: URL) => Promise<Response>} fetcher
 * @param {URL} url
 * @returns {Promise<Uint8Array<ArrayBuffer>>}
 */
async function fetchBytes(fetcher, url) {
  const response = await fetcher(url);
  if (!response.ok) throw new Error(`${url.href}: ${response.status} ${response.statusText}`);
  return new Uint8Array(await response.arrayBuffer());
}

/**
 * @param {Uint8Array<ArrayBuffer>} bytes
 * @returns {Promise<string>}
 */
async function sha256(bytes) {
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
  return Array.from(digest, (byte) => byte.toString(16).padStart(2, "0")).join("");
}

/**
 * @param {string} what
 * @param {Uint8Array} bytes
 * @returns {string}
 */
function utf8(what, bytes) {
  try {
    return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  } catch {
    throw new Error(`${what}: not UTF-8`);
  }
}

/**
 * Imports the ES module whose text is `source`, so that what runs is what was checked.
 * @param {Uint8Array<ArrayBuffer>} source
 * @returns {Promise<unknown>}
 */
async function importThroughBlob(source) {
  const url = URL.createObjectURL(new Blob([source], { type: "text/javascript" }));
  try {
    return await import(url);
  } finally {
    URL.revokeObjectURL(url);
  }
}
