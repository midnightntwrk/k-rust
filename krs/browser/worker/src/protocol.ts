// Public types of the KRS browser compiler worker.
//
// docs-site imports this module and controller.ts only. Everything here is
// plain data: every value crosses the page/worker boundary by structured clone.

/** Pipeline stages, in execution order. */
export type Stage =
  | "assets"
  | "policy"
  | "expand"
  | "rustc-lesson"
  | "rustc-collector"
  | "collect"
  | "bundle";

export const STAGES: readonly Stage[] = [
  "assets",
  "policy",
  "expand",
  "rustc-lesson",
  "rustc-collector",
  "collect",
  "bundle",
];

/** The lesson manifest's `[policy]` table (LessonPolicy, schema 1). */
export interface LessonPolicy {
  editable_files: string[];
  facade_alias: string;
}

/** Versioned description of one lesson package (schema 1). */
export interface LessonManifest {
  schema: 1;
  /** Lesson id; also the directory name under /workspace. */
  lesson: string;
  /** The pack this lesson was authored against (PackManifest.pack_id). */
  pack_id: string;
  /** "krs-expander" on path C (krs-expand-wasm); "rustc" on path W. */
  expansion: "krs-expander" | "rustc";
  package: {
    cargo_name: string;
    cargo_version: string;
    crate_name: string;
    /** "/workspace/<lesson>" (stable virtual identity). */
    manifest_dir: string;
    edition: string;
    /** `[package.metadata.krs] k-namespace`. */
    k_namespace: string;
    /** Cargo source kind passed to PackageContext::new (krs-cli: "workspace"). */
    cargo_source: string;
    /** The self-contained Cargo.toml text mounted at <manifest_dir>/Cargo.toml; workspace inheritance is a protocol error. */
    cargo_toml: string;
  };
  /** The facade dependency: `alias` is the extern name, `path` its absolute path. */
  facade: { alias: string; path: string };
  /** The editable file that holds the definition (the policy allows src/lib.rs or src/main.rs). */
  display_file: string;
  policy: LessonPolicy;
  /** Lint flags rendered from the manifest's `[lints.rust]` table, e.g. ["-D", "warnings"]. */
  rustc_lint_flags: string[];
}

export interface CompileRequest {
  /** Monotonic per controller. */
  generation: number;
  lesson: LessonManifest;
  /** Package-relative path -> UTF-8 text; keys must be in lesson.policy.editable_files. */
  files: Record<string, string>;
  /** Attach expanded text, rustc arguments, VFS listings, and raw stderr to the result. */
  debugEvidence?: boolean;
  /** Test-only fault injection (diagnostic cases D005, D006, D009); the docs site never sets it. */
  faultInjection?: FaultInjection;
}

/**
 * Test-only faults that no authored input can produce without a defect, so the diagnostic parity gate can exercise those paths.
 *
 * - `registration-table-missing-factory`: after expansion, the first
 *   registration's factory reference inside the generated-only registration
 *   table is renamed to a same-length name that no item has, so rustc reports
 *   E0425 wholly inside generated text (D009). Byte offsets, and therefore the
 *   source map, are unchanged.
 * - `collector-source`: after both rustc stages, the collector's view of the
 *   named lesson files (package-relative) is replaced by the given text, or
 *   removed when the value is null; rustc still compiled the request's files
 *   (stale source D005, missing source D006).
 */
export type FaultInjection =
  | { kind: "registration-table-missing-factory" }
  | { kind: "collector-source"; files: Record<string, string | null> };

export type DiagnosticOrigin = "policy" | "expander" | "rustc" | "collector";

export type CompileEvent =
  | { type: "progress"; generation: number; stage: Stage; state: "start" | "end"; ms?: number }
  | { type: "diagnostics"; generation: number; origin: DiagnosticOrigin; entries: Diagnostic[] }
  | { type: "success"; generation: number; bundle: Uint8Array; bundleSha256: string; evidence?: Evidence }
  | {
      type: "failure";
      generation: number;
      stage: Stage;
      code: FailureCode;
      message: string;
      diagnostics: Diagnostic[];
      evidence?: Evidence;
    }
  | { type: "cancelled"; generation: number; reason: "cancel" | "superseded" | "disposed" }
  | {
      /**
       * The job was ended because a resource ran out (controller.ts, "Time limit"). It is a stop:
       * there is no result and no claim about the input. It is not a failure and not a
       * cancellation, so a UI must show it as neither. The controller reports only `"time"`:
       * the job's wall-clock limit, which the page enforces by terminating the worker. The page
       * cannot see what the job was doing when the limit fell, so the stop names no hook or
       * module.
       */
      type: "stopped";
      generation: number;
      resource: ExhaustedResource;
      /** The limit that ended the job, in milliseconds (KrsCompilerOptions.timeLimitMs). */
      limitMs: number;
      /** How long the job had run when the page ended it: at least `limitMs`, more when the page's timers were late. */
      elapsedMs: number;
      /** The stage of the last `progress` start the page received before the stop; absent when there was none. */
      stage?: Stage;
    };

/**
 * A resource whose exhaustion is a stop, never a failure (docs/hook-module-abi.md, "Outcomes,
 * failures and stops"), named as k-rust-hooks' `Exhausted` names it.
 */
export type ExhaustedResource = "fuel" | "memory" | "time" | "stack";

export type FailureCode =
  | "pack-integrity"
  | "policy"
  | "expansion"
  | "compile-error"
  | "compiler-trap"
  | "out-of-memory"
  | "link-error"
  | "collector-error"
  | "collector-trap"
  | "protocol-mismatch";

export type MappingClass = "exact-authored" | "invocation-level" | "generated-only" | "unmappable";

export interface SourceRange {
  file: string;
  /** UTF-8 byte offsets, end exclusive. */
  start: number;
  end: number;
}

export interface Diagnostic {
  origin: DiagnosticOrigin;
  code: string | null;
  severity: "error" | "warning" | "note" | "help";
  message: string;
  class: MappingClass;
  /** Authored range in the editable file (package-relative path). */
  authored: SourceRange | null;
  /** Generated range (rustc coordinates); always retained when present. */
  generated: SourceRange | null;
  rendered?: string;
}

/** Debug evidence, attached only when CompileRequest.debugEvidence is set. */
export interface Evidence {
  stageMs: Partial<Record<Stage, number>>;
  /** The applied test-only fault, with what it changed. */
  fault?: { kind: FaultInjection["kind"]; detail: string };
  expandedText?: string;
  expandedSha256?: string;
  sourceMap?: unknown;
  registrations?: unknown;
  rustc: { lesson?: RustcRecord; collector?: RustcRecord };
  vfs: { rustc: VfsEntry[]; collector: VfsEntry[] };
  artifacts: { lessonRlib?: ArtifactDigest; collectorWasm?: ArtifactDigest };
  collector?: {
    exitCode: number | null;
    trap: string | null;
    stderr: string;
    compileMs: number;
    instantiateMs: number;
    runMs: number;
    memoryBytes: number | null;
    args: string[];
    env: string[];
    preopens: string[];
  };
  memory?: MemorySample[];
}

export interface RustcRecord {
  args: string[];
  env: string[];
  preopens: string[];
  exitCode: number | null;
  trap: string | null;
  stderr: string;
  instantiateMs: number;
  runMs: number;
  /** Linear memory of the rustc.wasm instance at exit. */
  memoryBytes: number | null;
  riwl: Record<string, number> | null;
}

export interface VfsEntry {
  path: string;
  bytes: number;
  sha256: string;
}

export interface ArtifactDigest {
  bytes: number;
  sha256: string;
}

export interface MemorySample {
  at: string;
  label: string;
  /** Whatever the host exposes: rss (Node/Bun), usedJSHeapSize (Chromium), or wasm memory bytes. */
  values: Record<string, number>;
}

// ---------------------------------------------------------------- pack

export interface PackAsset {
  /** Path relative to the pack root that the loader reads from. */
  path: string;
  sha256: string;
  bytes: number;
}

export interface PackArtifact extends PackAsset {
  role: "target-rlib" | "proc-macro-metadata" | "sysroot-supplement";
  crate_name: string;
  /** Absolute path in the rustc VFS, e.g. /pack/deps/libkrs-….rlib. */
  mount: string;
}

export interface MountedSource extends PackAsset {
  /** Absolute VFS path, e.g. /krs/crates/krs/src/lib.rs. */
  mount: string;
}

/**
 * Normalized pack manifest consumed by the worker (schema 1). pack-manifest.ts
 * derives it from a pack-manifest.toml (schema_version 2) plus the
 * expander and policy modules, which the pack does not carry.
 */
export interface PackManifest {
  schema: 1;
  kind: "krs-browser-worker-pack";
  /** The pack_id ("sha256:<hex>"), recomputed by the loader. */
  pack_id: string;
  source: { format: string; sha256: string; path: string };
  /** How the loader recomputes pack_id: the pack-manifest rule over every asset under `root`. */
  integrity: { rule: "sorted-artifact-lines"; root: string };
  krs_revision: string;
  /** git tree id of crates/ the pack was built from (pack-manifest [[input]] "KRS crates/ tree"). */
  crates_tree: string;
  fork_revision: string;
  cfg_version: string;
  /** Collector wire protocol version the pack's krs-ir writes. */
  protocol_version: number;
  compiler: { rustc: PackAsset; sysroot_bundle: PackAsset; host_rustc_vv: string[] };
  /** Policy and expander modules, built from the same crates/ tree. */
  modules: { policy: PackAsset; expander: PackAsset; krs_revision: string; crates_tree: string };
  artifacts: PackArtifact[];
  framework_sources: MountedSource[];
  /** Absolute VFS paths of the extern crates. */
  externs: { facade: string; host_runtime: string; collector_runtime: string };
  direct_rustc: {
    edition: string;
    target: string;
    sysroot: string;
    /** Flags every rustc stage passes (panic strategy, -Zproc-macro-metadata-only, ...). */
    common_flags: string[];
    /** Additional flags for the collector binary (optimization level). */
    collector_flags: string[];
    /** WASI environment for every rustc.wasm run (CLIF2WASM_OBJECT=1, ...). */
    env: string[];
    /** Absolute VFS directories passed as -L dependency=<dir>. */
    library_dirs: string[];
  };
}

/**
 * Assets after the loader verified every hash against the pack manifest
 * (activation rule). Modules are compiled once per page and cloned.
 */
export interface VerifiedAssets {
  packId: string;
  modules: { rustc: WebAssembly.Module; policy: WebAssembly.Module; expander: WebAssembly.Module };
  sysrootBundle: Uint8Array;
  /** Pack-relative asset path -> bytes, for every artifact and framework source. */
  files: Record<string, Uint8Array>;
  /** Pack-relative asset path -> SHA-256 the loader computed. */
  verified: Record<string, string>;
}

/**
 * Verified pack assets that each worker reads from Cache Storage itself
 * The page installs a release through PackCache (pack-cache.ts),
 * compiles the three modules, and keeps no asset bytes; each worker reads the
 * rlibs, the sysroot bundle, and the framework sources from the release's
 * cache namespace and verifies them again (readStoredAssets). Starting or
 * replacing a worker then clones only the compiled modules, not about 120 MB
 * of bytes on the page thread, which dominated browser memory and delayed
 * the cancelled event of a replaced worker.
 */
export interface StoredAssets {
  packId: string;
  modules: VerifiedAssets["modules"];
  /** SHA-256 the page computed for the three module assets (their bytes are not stored for the worker). */
  verified: Record<string, string>;
  store: {
    kind: "cache-storage";
    /** Cache Storage name: the pack's PackCache namespace (namespaceFor). */
    cacheName: string;
    /** PackManifest asset path (= release asset id) -> absolute content-addressed URL of its cache entry. */
    urls: Record<string, string>;
  };
}

// ---------------------------------------------------------------- runs (k-rust-wasm)

/**
 * The krs bundle (`krs bundle`, krs/crates/krs-cli/src/command/bundle.rs) a worker runs
 * definitions from. Every worker loads it in its `init`, before it reports ready, through the
 * bundle's own loader (`loader.js`, checked against the manifest): k-rust-wasm, then each hook
 * module (validated, instrumented with a fuel meter, compiled and registered), then the backend
 * over a table that serves them, with the bundle's rewrite order. A replacement worker replays
 * the same `init`, so a run never depends on what an earlier job left in a worker.
 */
export interface RunBundle {
  /** The bundle's directory, an absolute URL. */
  url: string;
  /** The manifest's SHA-256, when the page pins it; without it the manifest itself is unchecked. */
  manifestSha256?: string;
}

/** The backend operations a run may ask for: k-rust-wasm `WasmBackend` methods taking the request's JSON. */
export type RunOperation =
  | "execute"
  | "executeObserved"
  | "search"
  | "searchPaths"
  | "searchPattern"
  | "searchPatternPaths"
  | "searchObserved"
  | "searchPathsObserved"
  | "searchPatternObserved"
  | "searchPatternPathsObserved"
  | "simplify"
  | "implies"
  | "getModel"
  | "prove";

export const RUN_OPERATIONS: readonly RunOperation[] = [
  "execute",
  "executeObserved",
  "search",
  "searchPaths",
  "searchPattern",
  "searchPatternPaths",
  "searchObserved",
  "searchPathsObserved",
  "searchPatternObserved",
  "searchPatternPathsObserved",
  "simplify",
  "implies",
  "getModel",
  "prove",
];

export interface RunRequest {
  /** Monotonic per controller, shared with compile requests. */
  generation: number;
  operation: RunOperation;
  /** The operation's request, as k-rust-wasm reads it (JSON text). */
  options: string;
}

/**
 * How a run ended. A run's result reports a hook's fuel, memory or stack stop itself (k-rust's
 * stop cause); `stopped` is the page ending the run at its wall-clock limit (controller.ts, "Time
 * limit"), as for a compile.
 */
export type RunEvent =
  | { type: "result"; generation: number; operation: RunOperation; result: string }
  | {
      type: "error";
      generation: number;
      /** The backend refused the request, or the worker could not run it. */
      message: string;
    }
  | Extract<CompileEvent, { type: "cancelled" | "stopped" }>;

// ---------------------------------------------------------------- worker messages (internal)

export const WORKER_PROTOCOL = 2;

export type ToWorker =
  | {
      type: "init";
      protocol: number;
      pack: PackManifest;
      assets: VerifiedAssets;
      /** Web Locks name the worker holds in shared mode for its lifetime (pack-cache.ts cleanup lease). */
      lease?: string;
      /** The bundle runs use, loaded before the worker reports ready (RunBundle). */
      run?: RunBundle;
    }
  | {
      type: "init-stored";
      protocol: number;
      pack: PackManifest;
      stored: StoredAssets;
      /** As for init; taken before the worker reads the store, so cleanup cannot delete it mid-read. */
      lease?: string;
      run?: RunBundle;
    }
  | {
      /** A worker that only runs: no pack, so a compile it receives fails. */
      type: "init-run";
      protocol: number;
      run: RunBundle;
      lease?: string;
    }
  | { type: "compile"; request: CompileRequest }
  | { type: "run"; request: RunRequest };

export type FromWorker =
  | { type: "ready"; protocol: number }
  | { type: "init-error"; message: string }
  | { type: "event"; event: CompileEvent }
  | { type: "run-event"; event: RunEvent }
  | { type: "done"; generation: number; replaceWorker: boolean };
