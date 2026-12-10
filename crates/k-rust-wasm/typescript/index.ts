import initBindings, {
  compileBackendWasm,
  compileDefinitionWasm,
  compileFrontendWasm,
  createBackendWasm,
  createFrontendFromJsonWasm,
  formatKoreDefinitionWasm,
  initSync as initBindingsSync,
  parseKastWasm,
  parseKoreWasm,
  parseProgramWasm,
  printKastWasm,
  printKoreWasm,
  runFuzzCampaignWasm,
  WasmBackend as WasmBackendBinding,
  WasmFrontend as WasmFrontendBinding,
} from '../generated/bindings.js'

export interface KastSort {
  node: 'KSort'
  name: string
  params: KastSort[]
}

export interface KastLabel {
  node: 'KLabel'
  name: string
  params: KastSort[]
}

export type KastTerm =
  | { node: 'KToken'; sort: KastSort; token: string }
  | { node: 'KApply'; label: KastLabel; arity: number; args: KastTerm[] }
  | { node: 'KSequence'; arity: number; items: KastTerm[] }
  | { node: 'KVariable'; name: string; sort?: KastSort }
  | { node: 'KRewrite'; lhs: KastTerm; rhs: KastTerm }
  | { node: 'KAs'; pattern: KastTerm; alias: KastTerm }
  | { node: 'InjectedKLabel'; label: KastLabel }

export interface Kast {
  format: 'KAST'
  version: 4
  term: KastTerm
}

export type KoreSort =
  | { tag: 'SortVar'; name: string }
  | { tag: 'SortApp'; name: string; args: KoreSort[] }

export type KorePattern =
  | { tag: 'String'; value: string }
  | { tag: 'EVar' | 'SVar'; name: string; sort: KoreSort }
  | { tag: 'App'; name: string; sorts: KoreSort[]; args: KorePattern[] }
  | { tag: 'Top' | 'Bottom'; sort: KoreSort }
  | { tag: 'And' | 'Or'; sort: KoreSort; patterns: KorePattern[] }
  | { tag: 'Not'; sort: KoreSort; arg: KorePattern }
  | { tag: 'Next'; sort: KoreSort; dest: KorePattern }
  | { tag: 'Implies' | 'Iff'; sort: KoreSort; first: KorePattern; second: KorePattern }
  | { tag: 'Rewrites'; sort: KoreSort; source: KorePattern; dest: KorePattern }
  | {
      tag: 'Exists' | 'Forall'
      sort: KoreSort
      var: string
      varSort: KoreSort
      arg: KorePattern
    }
  | { tag: 'Mu' | 'Nu'; var: string; varSort: KoreSort; arg: KorePattern }
  | { tag: 'Ceil' | 'Floor'; argSort: KoreSort; sort: KoreSort; arg: KorePattern }
  | {
      tag: 'Equals' | 'In'
      argSort: KoreSort
      sort: KoreSort
      first: KorePattern
      second: KorePattern
    }
  | { tag: 'DV'; sort: KoreSort; value: string }
  | { tag: 'LeftAssoc' | 'RightAssoc'; symbol: string; sorts: KoreSort[]; argss: KorePattern[] }

export interface Kore {
  format: 'KORE'
  version: 1
  term: KorePattern
}

export interface Source {
  /** Stable virtual filename used for `requires` resolution and diagnostics. */
  name: string
  text: string
}

export interface ParseProgramOptions {
  definition: string
  moduleName: string
  sort: string
  program: string
  sourceName?: string
  /** Additional virtual files keyed by the names used in `requires`. */
  sources?: Readonly<Record<string, string>> | readonly Source[]
  markdownSelector?: string
  /**
   * Load the embedded standard prelude before the definition, as the native build does; its
   * builtin files also resolve for `requires`. Defaults to false.
   */
  includePrelude?: boolean
  /**
   * Return per-occurrence byte ranges and referenced typed production/field metadata alongside
   * the KAST term (`ParsedProgram.provenance`). Purely observational. Defaults to false.
   */
  includeProvenance?: boolean
  /**
   * Return the scanner's winning `#Layout` observations (whitespace/comment spans, extent,
   * completeness, and tied pattern identities) as `ParsedProgram.layout`. Purely observational.
   * Defaults to false.
   */
  includeLayout?: boolean
}

export type CompilationBackend = 'rust' | 'llvm'

export interface CompileDefinitionOptions {
  definition: string
  moduleName: string
  backend?: CompilationBackend
  sourceName?: string
  /** Additional virtual files keyed by the names used in `requires`. */
  sources?: Readonly<Record<string, string>> | readonly Source[]
  markdownSelector?: string
  /**
   * Load the embedded standard prelude before the definition, as the native build does; its
   * builtin files also resolve for `requires`. Defaults to false.
   */
  includePrelude?: boolean
  koreWidth?: number
}

export interface Diagnostic {
  severity: 'error' | 'warning'
  /** Stable diagnostic identifier, for example `UndefinedKLabel` (`DiagnosticCode::as_str`). */
  code: string
  message: string
  source?: string
  startLine?: number
  startColumn?: number
  endLine?: number
  endColumn?: number
  inputAddresses: readonly InputAddress[]
}

export interface InputAddress {
  input: 'structured' | 'compile'
  module: string
  index: number
}

export interface ProductionField {
  index: number
  name: string | null
  sort: KastSort
}

export interface ProductionMetadata {
  id: string
  sort: KastSort
  parameters: KastSort[]
  label: KastLabel | null
  token: boolean
  fields: ProductionField[]
}

export interface TermOccurrence {
  index: number
  parent: number | null
  childIndex: number | null
  start: number | null
  end: number | null
  production: string | null
}

export interface ParseProvenance {
  occurrences: TermOccurrence[]
  productions: Record<string, ProductionMetadata>
}

export type BuiltinLayoutKind = 'block-comment' | 'line-comment' | 'whitespace'

export interface LayoutPatternInfo {
  index: number
  canonical: string
  source: string
  builtinKind: BuiltinLayoutKind | null
  production: string | null
}

export interface LayoutSpan {
  start: number
  end: number
  patterns: number[]
  tied: boolean
}

export interface LayoutObservation {
  patterns: LayoutPatternInfo[]
  spans: LayoutSpan[]
  observedExtent: number
  inputLength: number
  complete: boolean
}

export interface ParsedProgram {
  text: string
  kast: Kast
  diagnostics: Diagnostic[]
  provenance?: ParseProvenance
  layout?: LayoutObservation
}

export interface CompileFrontendOptions extends CompileDefinitionOptions {
  /** Module used for parsing programs (defaults to `moduleName`). */
  syntaxModule?: string
}

export interface CreateFrontendFromJsonOptions {
  /** Precompiled frontend JSON (`KRUST-PROVENANCE` or `Definition` JSON). */
  frontendJson: string
  mainModule: string
  syntaxModule?: string
  /** Declared configuration variable sorts keyed by variable name (with or without `$`). */
  configurationVariables: Readonly<Record<string, string>>
  /** Optional `syntaxDefinition.kore` text enabling `Frontend.unparse()`. */
  syntaxDefinitionKore?: string
  /** Optional `macros.kore` text used with `syntaxDefinitionKore` for alias reversal in `Frontend.unparse()`. */
  macrosKore?: string
}

export type UnparseMode = 'program' | 'pretty'
export type UnparseListSpelling = 'program' | 'k'

export type UnparseWarningKind =
  | 'unprintable'
  | 'short-colors'
  | 'invalid-format'
  | 'reversal-bound'
  | 'regex-terminal'
  | 'instance'
  | 'ungrouped'
  | 'grouped'
  | 'empty-list'

export interface UnparseWarning {
  kind: UnparseWarningKind
  message: string
  symbols?: string[]
  sorts?: string[]
  symbol?: string
}

export type FrontendUnparseInput =
  | { kore: Kore; koreText?: never; kast?: never }
  | { koreText: string; kore?: never; kast?: never }
  | { kast: Kast; kore?: never; koreText?: never }

export type FrontendUnparseOptions = FrontendUnparseInput & {
  /** Printing mode: `'program'` (strict surface syntax with read-back verification) or `'pretty'` (default, `krun --output pretty`). */
  mode?: UnparseMode
  /** Target K sort for `'program'` mode read-back verification (inferred from KORE or `$PGM` when omitted). */
  sort?: string
  /** Syntax module for `'program'` mode read-back and KAST token hooks (defaults to `syntaxModule`). */
  moduleName?: string
  /** Emit 256-color ANSI escape codes (defaults to false). */
  color?: boolean
  /** Reverse `alias` / `alias-rec` rules (defaults to true in `'pretty'` mode; `'program'` mode tries reversed then unreversed when omitted). */
  reverseAliases?: boolean
  /** Sort associative-commutative collection items by their printed text (defaults to true in `'pretty'` mode and false in `'program'` mode so unsorted AST collections round-trip verbatim). */
  sortCollections?: boolean
  /** How user lists are written (`'program'` or `'k'`). */
  listSpelling?: UnparseListSpelling
  /** Throw if any warning occurred or (in `'program'` mode) read-back verification failed (defaults to false). */
  strict?: boolean
}

export interface UnparsedTerm {
  text: string
  warnings: UnparseWarning[]
  grouped: string[]
  /** Present in `'program'` mode: whether `parseProgram(text)` reproduced the input term. */
  verified?: boolean
  /** Present in `'program'` mode when `verified === false`: why read-back failed. */
  readBackError?: string
}

export interface FrontendParseProgramOptions {
  sort: string
  program: string
  moduleName?: string
  includeProvenance?: boolean
  includeLayout?: boolean
}

export type ConfigBinding = { text: string; kast?: never } | { kast: Kast; text?: never }

export interface AssembleConfigurationOptions {
  /** Binding for `$PGM` (concrete surface text or typed KAST JSON v4). */
  program?: ConfigBinding
  /** Optional start sort override when binding `$PGM` as surface text. */
  sort?: string
  /** Bindings for configuration variables (names with or without `$`). */
  variables?: Readonly<Record<string, ConfigBinding>>
  /** Optional `$STDIN` UTF-8 text. */
  stdin?: string
  /** Enable stream I/O defaults (defaults to false). */
  io?: boolean
  koreWidth?: number
}

export interface AssembledConfiguration {
  text: string
  kore: Kore
  startReadings: ParameterReading[]
}

export interface FrontendBackendOptions {
  rewriteOrder?: readonly string[]
  smtTimeoutMs?: number
  smtResourceLimit?: number
  smtRetryLimit?: number
}

export interface CompiledDefinition {
  definitionKore: string
  syntaxDefinitionKore: string
  macrosKore: string
  diagnostics: Diagnostic[]
}

export interface SerializedKast {
  text: string
  kast: Kast
}

export interface SerializedKore {
  text: string
  kore: Kore
}

/** One axiom sentence: where its author wrote it, when it says so, and its place in the KORE definition, which no other sentence shares. */
export interface RuleOrigin {
  source: string | null
  location: string | null
  /** Omitted for a sentence the backend read on its own rather than from its definition. */
  sentence?: RuleSentence
}

/** The declaring module and the sentence's zero-based index among all of that module's sentences, whatever their kind. */
export interface RuleSentence {
  module: string
  index: number
}

/** An application of a symbol declared total (or functional) that one of its equations reduced to bottom. */
export interface ContradictedTotal {
  /** KORE name of the symbol whose attribute is contradicted. */
  symbol: string
  /** The K label that KORE name encodes (e.g. 'tDiv(_)_M_Int_Int'), as the CLI prints it. */
  kLabel?: string
  /** The equation's compiled id, as in ruleCatalog. */
  ruleId: string
  ruleLabel?: string
  /** Where the equation is written, when the KORE carries it. */
  origin?: RuleOrigin
  /** The application the equation rewrote. */
  application: Kore
  /** The undefined term the equation's result reached. */
  undefined: Kore
}

/** One compiled axiom, after equivalent written axioms have been combined. */
export interface CompiledRule {
  id: string
  kind: 'rewrite' | 'function-equation' | 'simplification' | 'definedness'
  executable: boolean
  label: string | null
  priority: number
  origins: RuleOrigin[]
  sharedIdentity: boolean
}

export interface BackendCapabilities {
  execution: boolean
  simplification: boolean
  implication: boolean
  modelGeneration: boolean
  proving: boolean
  moduleAddition: boolean
  smt: boolean
  stepTimeouts: boolean
  search: boolean
  observation: boolean
  /** `execute` and `executeObserved` accept `collectCoverage`. */
  coverage: boolean
  /** `execute` and `executeObserved` accept `collectOffered` beside `collectCoverage`. */
  coverageOffered: boolean
  /** `execute` and `executeObserved` accept `collectCounts` beside `collectCoverage`. */
  coverageCounts: boolean
  /** `execute` and `executeObserved` accept `collectConditions` beside `collectCoverage`. */
  coverageConditions: boolean
  /** `execute` and `executeObserved` accept `collectGuards` beside `collectCoverage`. */
  coverageGuards: boolean
  /** Guard outcomes are order free within a priority group: every function application gives an entry of each matching equation of the group that applied, and every rewrite step one of each matching rule of its deciding group, tried or not ('undecided-untried'). */
  coverageGuardsUntried: boolean
  /** `execute` and `executeObserved` accept `collectBindings` beside `collectCoverage`. */
  coverageBindings: boolean
  /** `execute` and `executeObserved` accept `collectCommitted` beside `collectCoverage`. */
  coverageCommitted: boolean
  /** `execute` and `executeObserved` accept `collectWindows` beside `collectCoverage`. */
  coverageWindows: boolean
  /** `execute` and `executeObserved` accept `collectBindings.depth`, and report `RunBindings.paths`. */
  coverageBindingPaths: boolean
  /** `execute` and `executeObserved` accept `matchStates` and report `stateMatches`. */
  stateMatches: boolean
  /** `execute` and `executeObserved` report `stackStops`. */
  stackStops: boolean
  /** `execute` and `executeObserved` report `smtUnknowns`. */
  smtUnknowns: boolean
  /** `execute` and `executeObserved` accept `maxPolls` and report `polls`. */
  pollBound: boolean
  /** `execute`, `executeObserved` and every search mark leaves, states, witnesses and matches with 'implementation-chosen-value' and report `implementationChosenValues`. */
  implementationChosenValues: boolean
  /** `execute`, `executeObserved` and every search mark leaves, states, witnesses and matches with 'contradicted-claim' and report `contradictedClaims`. */
  contradictedClaims: boolean
  /** `execute`, `executeObserved` and every search report `allowanceRefusals`. */
  allowanceRefusals: boolean
  /** `execute`, `executeObserved` and every search report `unsupportedHooks`. */
  unsupportedHooks: boolean
  /** `execute`, `executeObserved` and every search report `shortCircuitReadings`. */
  shortCircuitReadings: boolean
  /** `execute` and `executeObserved` report `passedStops`. */
  passedStops: boolean
  /** `execute` and `executeObserved` take `stopCount` and report each leaf's `stops`. */
  stopCount: boolean
  /** `execute`, every search and `prove` take `readingMode` and report `readings`. */
  readingModes: boolean
  /** `execute` and every search take `startReadings`, the readings their start state rests on. */
  startReadings: boolean
  /** The SHA-256 (64 lowercase hex digits) of the UTF-8 bytes of krust's canonical open-parameter registry text, compiled into the build (one `name=...` line per parameter, each ending in a newline); not the bytes of KCore's `kcore/open-points.toml`. With the reading mode, the identity a stored result resting on readings is keyed on. */
  registrySha256: string
}

/**
 * The WebAssembly build has no solver: `smtTimeoutMs`, `smtResourceLimit` and `smtRetryLimit`
 * are read and checked as the native binding reads them (both bounds together are refused), and
 * bound nothing.
 */
export interface CreateBackendOptions {
  definitionKore: string
  moduleName: string
  /**
   * The order in which a run tries the rewrite rules of one priority: the `UNIQUE_ID`s of the
   * rules KRS items write, as `krs bundle` writes them (`rewrite-order.json`); listed rules come
   * first in this order, the others after them by `UNIQUE_ID`. Absent, the rules keep the
   * definition's order. The backend is evaluated with the default hook table and every hook
   * module registered before the call.
   */
  rewriteOrder?: readonly string[]
  /**
   * Bound each solver query by the clock instead of Z3 resource units: this many milliseconds
   * for its first attempt, doubled on each retry. Answers then depend on the machine's speed and
   * load. Never with `smtResourceLimit`.
   */
  smtTimeoutMs?: number
  /**
   * The Z3 resource units of each solver query's first attempt, doubled on each retry
   * (default 370,000): an answer is then a function of the query, the units and the Z3 build.
   */
  smtResourceLimit?: number
  smtRetryLimit?: number
}

/**
 * How a run, search or proof reads the parameters of KCore's registry:
 * 'default' (when absent) steps on a decided parameter's default or policy pick and lists it in
 * the `readings` of every state or leaf whose path took it; 'strict' stops at such a step,
 * taking no reading of it (an 'open-point' cause). A run stops so at an undecided parameter in
 * both modes.
 */
export type ReadingMode = 'default' | 'strict'

/** A reading of an open parameter a step of a path took in default mode: the parameter's registry name and one of its catalogue entry's readings. */
export interface ParameterReading {
  parameter: string
  reading: string
}

export interface ExecuteOptions {
  state: Kore
  moduleName?: string
  maxDepth?: number
  maxBreadth?: number
  maxSimplificationIterations?: number
  strategy?: 'all' | 'any'
  stopAtBranch?: boolean
  cutPointRules?: string[]
  terminalRules?: string[]
  /** The arrival at a stop of `cutPointRules` or `terminalRules` a path ends at (default 1, its first); earlier arrivals are steps like any other. */
  stopCount?: number
  stepTimeoutMs?: number
  movingAverageTimeout?: boolean
  assumeStateDefined?: boolean
  /**
   * `state-set` (default) merges structurally equal final configurations into one leaf;
   * `path-set` returns one leaf per explored path, each with its own trace, branch and
   * observations.
   */
  resultModality?: 'state-set' | 'path-set'
  /**
   * Report the run's coverage as `ExecutionResult.coverage`: the rules and equations it applied,
   * and those whose condition it began to decide (docs/compatibility.md, "Run coverage").
   */
  collectCoverage?: boolean
  /**
   * With `collectCoverage`, also report `RunCoverage.offered`: the rules and equations whose
   * left-hand side matched a subject the run selected them as candidates for, tried there or
   * not. A request that sets it without `collectCoverage` is refused. A candidate never tried
   * costs one match at every visit of its site while it has not matched (docs/compatibility.md,
   * "Run coverage").
   */
  collectOffered?: boolean
  /**
   * With `collectCoverage`, also report `RunCoverage.appliedCounts`: how many times the run
   * applied each rule and equation of `applied`. A request that sets it without
   * `collectCoverage` is refused; asking changes no other field (docs/compatibility.md, "Run
   * coverage").
   */
  collectCounts?: boolean
  /**
   * With `collectCoverage`, also report `RunCoverage.conditions`: for each rewrite rule named
   * (by id or label) whose `requires` the run began to decide, the bindings of the variables the
   * condition reads, the condition with every node's truth and its atoms' operands evaluated
   * under the instance, and the attempt's verdict.
   * A request that sets it without `collectCoverage` is refused; asking changes no other field
   * (docs/compatibility.md, "Run coverage").
   */
  collectConditions?: ConditionCollection
  /**
   * With `collectCoverage`, also report `coverage.guards`: for each named rule and equation whose
   * `requires` the run entered, the outcomes each node of the written condition took where it was
   * reached, the entries' guard outcomes and their valuation combinations. A request that sets it
   * without `collectCoverage` is refused; asking changes no other field (docs/compatibility.md,
   * "Run coverage").
   */
  collectGuards?: GuardCollection
  /**
   * With `collectCoverage`, also report `coverage.bindings`: per rule and equation, the named
   * symbols that were the head of an operand of a fired instance (a committed rewrite step, an
   * equation instance that gave a result), and the values of the selected template binders. A
   * request that sets it without `collectCoverage`, or selects one binder twice, is refused;
   * asking changes no other field (docs/compatibility.md, "Run coverage").
   */
  collectBindings?: BindingCollection
  /**
   * The most states the run may visit across all its paths; absent: no bound. A run that
   * reaches it ends with one 'work-bound' leaf for the state it did not visit, the last leaf,
   * and does not explore the other pending states (docs/compatibility.md, "Work budget").
   */
  maxWork?: number
  /**
   * The most polls the run may count, the unit `polls` reports; absent: no bound. Unlike
   * `maxWork` it bounds the work inside a step too. A run that reaches it ends with one
   * 'poll-bound' leaf for the state it was expanding, the last leaf, and does not explore the
   * other pending states; it is never an error. The count, and so the stop, is the same on a
   * fresh and on a reused backend (docs/compatibility.md, "Poll budget").
   */
  maxPolls?: number
  /**
   * Whether each leaf carries its path's `trace` (default `true`). With `false` every leaf's
   * `trace` is empty and every other field is unchanged, so the traces no longer grow with the
   * total path length. An observed run's `branch` and `observations` stay proportional to each
   * leaf's depth, so only an unobserved branching run's output is then linear in its leaves.
   */
  trace?: boolean
  /**
   * What the request answers when a cancellation ends its run: 'partial' (the default) returns the
   * leaves finished before it and the stopped state as a 'cancelled' leaf; 'error' fails with the
   * cancellation and builds no leaf beyond the stopped state's own. This host cannot cancel a
   * request, so the field changes nothing here (a failed solver prelude is an error under both);
   * it is accepted for parity with the wire protocol, where an embedder that cancels (the Rust
   * `CancellationToken`) gets the error shape.
   */
  cancelledResult?: 'partial' | 'error'
  /**
   * Match every state the run reaches against `pattern` and report a summary of the verdicts as
   * `ExecutionResult.stateMatches`. The run is never stopped by a match: every other field is the
   * field of the same request without it, except under a `chain`, where a `state-set` run may
   * expand states it would otherwise merge (docs/compatibility.md, "State matches", "Chains").
   */
  matchStates?: StateMatchRequest
  /**
   * With `collectCoverage`, also report `RunCoverage.committed`: the rewrite rules whose
   * successor the run committed to. A request that sets it without `collectCoverage` is refused;
   * asking changes no other field (docs/compatibility.md, "Committed transitions").
   */
  collectCommitted?: boolean
  /**
   * With `collectCoverage`, also report `RunCoverage.windows` up to this length `d`, a positive
   * integer: every sequence of at most `d` rewrite rules some path committed to as consecutive
   * steps. A request that sets it without `collectCoverage` is refused; asking changes no other
   * field (docs/compatibility.md, "Rule windows").
   */
  collectWindows?: number
  /** How the run reads the parameters of KCore's registry (default 'default'). */
  readingMode?: ReadingMode
  /**
   * The readings of KCore's registry the start state's own content rests on, each named as the
   * registry names it; absent, none. Whoever builds the start state takes its reading: a state
   * built by krust's start of a kompiled definition carries krust's choice, and a run of it
   * passes that start's readings here unchanged; a state the caller wrote whole is the caller's
   * choice, and krust takes no reading of it, so absent means krust took none. A default-mode
   * run records each on every path; a strict run stops at the start, at `open(<parameter>)`. A
   * pair naming no reading of a registry parameter is refused before the run.
   */
  startReadings?: ParameterReading[]
  schemaVersion?: number
}

/** The pattern an execute request matches every reached state against (`matchStates`). */
export interface StateMatchRequest {
  /** The target, internalized as `searchPattern` internalizes its pattern; it may carry a `requires`. */
  pattern: Kore
  /**
   * Whether a verdict must also hold in proof mode, where a value the definition leaves to the
   * implementation stays unevaluated (default false): a state then reaches only when both modes
   * match it, and is refuted only when both refute it. It applies to every part of `chain` too.
   */
  proofAgreement?: boolean
  /**
   * A chain of patterns the run also matches its states against, reported as
   * `StateMatches.chain`; `pattern` is matched and reported as without it.
   */
  chain?: ChainRequest
}

/**
 * Steps `P1, [U2] P2, ..., [Un] Pn`. The chain holds on a path when the path has states
 * `s1`, ..., `sn`, each at or after the previous one, matching the steps under one assignment of
 * the variables they share, with no state strictly between `s(i-1)` and `si` matching `Ui`
 * (docs/compatibility.md, "Chains").
 */
export interface ChainRequest {
  /** The steps, in order; the first has no `unless` and no import. */
  steps: ChainStepRequest[]
  /** The most partial occurrences one path keeps; beyond it the largest are evicted and the path is reported overflowed. */
  partialCap: number
}

export interface ChainStepRequest {
  /** The step's target, internalized as `StateMatchRequest.pattern` is; its `requires` may name an import. */
  pattern: Kore
  /** The element variables an earlier step binds, substituted into `pattern` before it is matched. */
  imports?: Kore[]
  /** The element variables `pattern` binds that a later step or `unless` names. */
  exports?: Kore[]
  /** What no state strictly between the previous step's state and this step's may match. */
  unless?: UnlessRequest
}

export interface UnlessRequest {
  pattern: Kore
  imports?: Kore[]
}

/**
 * The summary of an execution's state matches, in the run's depth-first order. A state reaches
 * when it is decided (no constraint, no variable), ceil-free and matched with empty constraints
 * (in both modes under `proofAgreement`); a reach is clean when the diagnostics of its path up to
 * it carry no 'implementation-chosen-value', 'contradicted-claim',
 * 'simplification-budget-exhausted', 'rule-condition-unsimplified', 'rule-condition-failed' or
 * 'undefined-initial-instances'. Matching stops after the first clean reach whose term holds no
 * term-level `\and`; such a reach is preferred as `firstCleanReach`. At most five states are kept.
 */
export interface StateMatches {
  /** The first state that reaches on a clean prefix (a merged arrival's own clean prefix included). */
  firstCleanReach?: StateMatch
  /** The first state that reaches on a prefix that is not clean. */
  firstDirtyReach?: StateMatch
  /** How many matched states reached on a prefix that is not clean; absent when none. */
  dirtyReaches?: number
  /** For each reason, the first undecided state and the count; absent when none. */
  undecided?: UndecidedStateMatches[]
  /** The states matched. */
  matched: number
  /** The states every required mode refuted. */
  refuted: number
  /**
   * For each count of states that have no entry of their own, keyed by the count's name, the
   * readings their matches took; absent when no count lists one.
   */
  countReadings?: CountReadings
  /** The undecided solver answers of the matcher, which the run's `smtUnknowns` leaves out; absent when none. */
  smtUnknowns?: number
  /** The matcher's stops for lack of native stack, which the run's `stackStops` leaves out; absent when none. */
  stackStops?: number
  /** The chain's matching, present exactly when the request asked for a `chain`. */
  chain?: ChainMatches
}

/**
 * The summary of a run's chain matching, in the run's depth-first order. A step matches a state as
 * a state reaches `pattern`, with the step's imports substituted; an `unless` matches without the
 * existence check. Matching stops after the first clean completion no step state of which holds a
 * term-level `\and`.
 */
export interface ChainMatches {
  /** The first completion on a clean path, preferring one with no term-level `\and`. */
  firstCleanCompletion?: ChainCompletion
  /** The first completion on a path that is not clean. */
  firstDirtyCompletion?: ChainCompletion
  /** How many completions were on paths that are not clean; absent when none. */
  dirtyCompletions?: number
  /** For each part and reason, the first undecided match and the count; absent when none. */
  undecided?: ChainUndecided[]
  /** The paths on which a partial occurrence was evicted beyond `partialCap`; absent when none. */
  overflowedPaths?: number
  /** The most partial occurrences one path kept. */
  peakPartials: number
  /** The states processed. */
  states: number
  /** The step and unless matches made. */
  evaluations: number
  /** The chain matcher's undecided solver answers; absent when none. */
  smtUnknowns?: number
  /** The chain matcher's stops for lack of native stack; absent when none. */
  stackStops?: number
}

export interface ChainCompletion {
  steps: ChainStepMatch[]
  diagnostics?: BackendDiagnostic[]
  /** The readings of open parameters the path's steps took; absent when none. */
  readings?: ParameterReading[]
  /** Present (true) when a step state's term holds a term-level `\and`. */
  termConjunction?: boolean
}

/** One step of a completion: the step (from 1), its state's depth, the state, and the step's own bindings. */
export interface ChainStepMatch {
  step: number
  depth: number
  state: Kore
  bindings?: BackendBinding[]
  /** As `StateMatch.unwritable`, of the step's state. */
  unwritable?: UnwritableMark
  /**
   * The first collection value one of `bindings`' values holds that has no writing in the text's
   * symbols; absent when each has one. When present, that binding's `value` is not its writing.
   */
  bindingsUnwritable?: UnwritableMark
}

export interface ChainUndecided {
  part: ChainPart
  /** The step (from 1) the part is, or whose `unless` it is. */
  step: number
  reason: UndecidedMatchReason
  count: number
  first: StateMatch
  /** The values of the imported variables the part was matched with. */
  bindings?: BackendBinding[]
  /** As `ChainStepMatch.bindingsUnwritable`, of `bindings`. */
  bindingsUnwritable?: UnwritableMark
}

export type ChainPart = 'step' | 'unless'

/** One matched state: its depth (committed steps from the initial configuration), the state, and its path's diagnostics up to it. */
export interface StateMatch {
  depth: number
  state: Kore
  diagnostics?: BackendDiagnostic[]
  /**
   * The readings of open parameters the verdict holds under: those the path's steps took up to the
   * state and those the state's own match took in the run's reading mode (never among the run's
   * readings); absent when none.
   */
  readings?: ParameterReading[]
  /** Present (true) when the state's term holds a term-level `\and`. */
  termConjunction?: boolean
  /**
   * The first collection value the state holds that has no writing in the text's symbols;
   * absent when every value it holds has one. When present, `state` is not the state's writing.
   */
  unwritable?: UnwritableMark
}

export interface UndecidedStateMatches {
  reason: UndecidedMatchReason
  count: number
  first: StateMatch
}

/**
 * The readings each count of `StateMatches` rests on, keyed by the count's name, for the counts
 * whose states have no entry of their own: each key lists the readings of open parameters those
 * states' own matches took in the run's reading mode (never among the run's readings), sorted,
 * each once, and is absent when it lists none. A strict run's match takes none, and a state whose
 * verdict would rest on one is 'undecided-match' there instead. `smtUnknowns` and `stackStops`
 * have no key (they count answers and stops), nor has an `undecided` entry's count (an undecided
 * state is no answer).
 */
export interface CountReadings {
  /** Those of the refuted states (`refuted`). */
  refuted?: ParameterReading[]
  /** Those of the dirty reaches after the first (`dirtyReaches`); `firstDirtyReach` lists its own. */
  dirtyReaches?: ParameterReading[]
  /**
   * Those of the states counted in `matched` and left without an entry: a refuted state, a clean
   * reach `firstCleanReach` replaced or never kept, and a dirty reach after the first.
   */
  matched?: ParameterReading[]
}

/**
 * 'undecided-state' (a constraint or a variable), 'not-ceil-free' (the pattern matches a term
 * that may denote nothing), 'undecided-match' (the matcher did not decide, matched only under
 * constraints, the modes disagreed, or a stop interrupted it), 'placement-bound' (the matcher
 * placed a list pattern's items on the state's list and stopped at its counted bound of
 * placements tried before a way it decided matched).
 */
export type UndecidedMatchReason =
  | 'undecided-state'
  | 'not-ceil-free'
  | 'undecided-match'
  | 'placement-bound'

export interface BackendTraceEntry {
  depth: number
  kind: 'simplification' | 'rewrite' | 'claim' | 'remainder'
  label?: string
  uniqueId: string
}

export interface ExecutionLeaf {
  state: Kore
  diagnostics?: BackendDiagnostic[]
  /**
   * The readings of open parameters the steps of this leaf's path took (`readingMode`
   * 'default'), sorted, each once: the leaf is those readings' answer. Absent when none.
   */
  readings?: ParameterReading[]
  /** Present on branch and cut-point halts. */
  candidates?: ExecutionCandidate[]
  /** The branch's remaining path candidate, when one remains. */
  remainder?: ExecutionRemainder
  depth: number
  /**
   * 'trivial' is an undefined step: under the state's constraint some rule applies to every
   * instance and, under strategy 'all', none has a defined successor (under 'any', none from a
   * rule of that priority through the collection candidate the step follows); the constraint is
   * not checked for satisfiability.
   * 'work-bound': the request's `maxWork` was reached before this state was visited; the state is
   * where exploration stopped, unexpanded and unnormalised, not a result, and the pending states
   * were not explored.
   * 'poll-bound': the request's `maxPolls` was reached while this state was being expanded; the
   * state is as it stood when the bound stopped it, not a result, and the pending states were
   * not explored.
   * Under strategy 'all' without stops, bounds or diagnostics, the leaves' constraints cover the initial state.
   * An 'indeterminate' leaf whose cause is 'open-point' stopped at a step depending on that parameter, taking no reading of it: in a rule's attempt (the cause names the rule) or while normalising a state (no rule; the cause carries the term).
   * 'stop-undecided', 'probe-difference' and 'probe-done' come only from an in-process execution with a stop condition or a probe, which these bindings do not offer; 'probe-mark' is the halt of an in-process probe's mark, never of a leaf.
   */
  reason:
    | 'cancelled'
    | 'stuck'
    | 'trivial'
    | 'vacuous'
    | 'branch'
    | 'cut-point'
    | 'terminal'
    | 'stop-undecided'
    | 'probe-difference'
    | 'probe-done'
    | 'probe-mark'
    | 'depth-bound'
    | 'breadth-bound'
    | 'work-bound'
    | 'poll-bound'
    | 'indeterminate'
    | 'unsupported-hook'
    | 'simplification-error'
    | 'timeout'
  /** Rule responsible for a 'trivial' leaf, when its halt names one. */
  ruleId?: string
  /** Optional label of that rule, as in rule catalog and observations. */
  ruleLabel?: string
  /**
   * Present on a 'trivial' or 'vacuous' leaf whose emptiness comes from an equation of a symbol
   * declared total (or functional) that reduced an application of it to bottom: the definition
   * contradicts the attribute on that input. Diagnostic only; reason and state are unaffected.
   */
  contradictedTotal?: ContradictedTotal
  /** The stopped step's cause, on every 'indeterminate', 'simplification-error' and 'unsupported-hook' leaf: the undecided step's reason or the simplification's failure (`{ kind: 'stack-exhausted' }` for a state that ran out of stack); same encoding as search's failures. Branch on it, never on `detail`. */
  cause?: SearchFailure
  /** Legacy human-readable context only; use cause, candidates and remainder for halt evidence. */
  detail?: string
  trace: BackendTraceEntry[]
  /** Filter-independent transition identities; absent in unobserved execution. */
  branch?: TransitionId[]
  /** Ordered effects committed on this branch, independent of observation. */
  effects?: BackendEffect[]
  observations?: ObservationEvent[]
  /** The arrivals at a stop this leaf's path counted, present exactly when the request set `stopCount`; a 'cut-point-rule' or 'terminal-rule' leaf counts the arrival it ends at. */
  stops?: number
  /** Every arrival at a stop this leaf's path passed, present only for an in-process execution with a stop condition, which these bindings do not offer; 'stop-undecided' likewise. */
  arrivals?: number
  /**
   * The first collection value the leaf's state holds that has no writing in the text's symbols;
   * absent when every value it holds has one. When present, `state` is not the state's writing.
   */
  unwritable?: UnwritableMark
}

export interface ExecutionCandidate {
  state: Kore
  uniqueId: string
  label?: string
  diagnostics?: BackendDiagnostic[]
  readings?: ParameterReading[]
  /** As `ExecutionLeaf.unwritable`, of the candidate's state. */
  unwritable?: UnwritableMark
}

export interface ExecutionRemainder {
  state: Kore
  ruleIds: string[]
  diagnostics?: BackendDiagnostic[]
  readings?: ParameterReading[]
  /** As `ExecutionLeaf.unwritable`, of the remainder's state. */
  unwritable?: UnwritableMark
}

export interface ExecutionResult {
  /**
   * `false` where the backend holds no text of the module (created with a `rewriteOrder`): the
   * run's states were not watched against the text's coverages and overload axioms, so each
   * state is a raw step result, not an answer. Absent where the run was checked.
   */
  checked?: false
  /** The reading of `leaves` selected by `ExecuteOptions.resultModality`. */
  modality: 'state-set' | 'path-set'
  leaves: ExecutionLeaf[]
  /** Compatibility copy of effects when execution retains exactly one leaf. */
  effects: BackendEffect[]
  discarded?: UncommittedObservation[]
  /** The states the run visited across all its paths, the unit `maxWork` bounds. */
  work: number
  /**
   * The polls the run counted, the unit `maxPolls` bounds, reported whether or not a bound was
   * set; the same on a fresh and on a reused backend (docs/compatibility.md, "Poll budget").
   */
  polls: number
  /**
   * The visited states whose rewrite step ran and answered, whatever the answer (successors,
   * a branch or cut-point report, or a verdict that ends the state such as stuck or trivial);
   * at most `work`, and deterministic exactly where `work` is (docs/compatibility.md,
   * "Work budget").
   */
  expanded: number
  /** Present exactly when the request set `collectCoverage`. */
  coverage?: RunCoverage
  /**
   * The stops for lack of native stack the run met, those that ended a state and those met while
   * a result was only refined; absent when none. A run that reports any is outside the
   * determinism contract (docs/compatibility.md, "Determinism and concurrency").
   */
  stackStops?: number
  /**
   * The undecided answers (`unknown`: a timeout, the solver's resource limit or its
   * incompleteness) the solver delivered to the run's decisions, each counted once after
   * retries; absent when none, and always absent without a solver. A run that reports none took
   * every decision from a decided answer, so within the determinism contract it gives one result
   * on a fresh backend and on a reused one (docs/compatibility.md, "Determinism and
   * concurrency").
   */
  smtUnknowns?: number
  /**
   * Every distinct value the definition leaves open that the run read, in first-read order;
   * absent when none (docs/compatibility.md, "Implementation-chosen hook values"). It includes
   * the values read by work that ended on no reported leaf (a vanished candidate, a state a
   * `state-set` merge absorbed). When absent, every model of the definition that agrees with the
   * request's inputs and k-rust's order of console effects gives the run the same leaves. In a
   * run with `maxWork` or `maxBreadth` every leaf carries every value listed here, and so does,
   * under `state-set`, every leaf a leaf of another halt class may stand for in the final merge (a
   * `depth-bound` or other unexplored or undecided leaf, and with `terminalRules` a `stuck` or
   * `terminal` one).
   */
  implementationChosenValues?: ChosenValue[]
  /**
   * Every distinct contradicted claim the run observed, and those the load of its definition
   * observed, in first-observed order; absent when none (docs/compatibility.md, "A contradicted
   * total attribute is named, not repaired"). It includes the records of work that ended on no
   * reported leaf (a candidate a defined sibling covered, a state a `state-set` merge absorbed).
   * It is complete for contradictions found by evaluation on ground arguments; a symbolic state
   * trusts the claim, so its absence says nothing about a non-ground run. Each record says who
   * observed it (`observedIn`): the load's records are facts about the definition, on this list
   * and on no leaf, and a contradiction the load and the run both observed is listed once for each.
   */
  contradictedClaims?: ContradictedClaim[]
  /**
   * Every distinct `Bytes` result the memory allowance refused in the run or in the load of its
   * definition, in first-met order, including a refusal inside work that was undone or passed
   * over, which leaves no diagnostic; absent when none. A result without it is the result under
   * every allowance of at least as many bytes (docs/compatibility.md, "Resource bounds").
   */
  allowanceRefusals?: UnevaluatedHook[]
  /**
   * Every distinct application left unevaluated as an unsupported hook, other than an allowance
   * refusal, in the run or in the load of its definition, in first-met order, whatever became of
   * the work that met it; absent when none.
   */
  unsupportedHooks?: UnevaluatedHook[]
  /**
   * Every distinct place where the run, or the load of its definition, used the strict
   * definedness of an operand that a short-circuiting reading skips and did not find it defined,
   * in first-observed order, whatever became of the work; absent when none
   * (docs/compatibility.md, "Short-circuit readings"). A fact of the run only, on no leaf; the
   * load lists its undefined readings only. When it is absent and the run completed, a backend
   * that evaluates the deciding operand of `#if`, `andThenBool`, `orElseBool`, `andBool`,
   * `orBool` and `impliesBool` and skips the operand after it once that operand decides the value
   * gives the run the same states, leaves and lists; an entry is no evidence that it does not.
   */
  shortCircuitReadings?: ShortCircuitReading[]
  /**
   * Each rule that `cutPointRules` or `terminalRules` selects and that the run went on past at
   * a step where it was not its state's one successor, with the shallowest depth at which it did,
   * in order of depth and then of name; one entry per rule, absent when none
   * (docs/compatibility.md, "Passed stops"). A stop rule stops a run only as its state's one
   * successor, so where this lists a rule the run went on past a step at which a system that ends
   * at every step of a selected rule would end, and its leaves need not be that system's final
   * configurations.
   */
  passedStops?: PassedStop[]
  /** Present exactly when the request set `matchStates` (docs/compatibility.md, "State matches"). */
  stateMatches?: StateMatches
}

/** A selected stop rule the run went on past (`ExecutionResult.passedStops`). */
export interface PassedStop {
  /** The name the request selected the rule by, as `cutPointRules` or `terminalRules` gives it: a label or a `UNIQUE_ID`. */
  rule: string
  /** The depth of the state of the shallowest step at which the run went on past the rule. */
  depth: number
}

/** A hook application a run left unevaluated, with the reason the 'unsupported-hook-unevaluated' diagnostic gives, and who met it. */
export interface UnevaluatedHook {
  hook: string
  reason: string
  observedIn: ObservedIn
}

/** Who observed a run-level record: the load of the definition (a fact about the definition, on the result's lists only) or the run that reports it. */
export type ObservedIn = 'load' | 'run'

/**
 * A place where a run used the strict definedness of an operand that a short-circuiting reading
 * skips, and did not find it defined (docs/compatibility.md, "Short-circuit readings").
 * `operator`: the hook of the application whose operand it is ('KEQUAL.ite', 'BOOL.andThen',
 * 'BOOL.orElse', 'BOOL.and', 'BOOL.or', 'BOOL.implies'), absent where the reading is the decision
 * of a deferred definedness atom. `outcome`: 'undefined' when the operand is bottom in k-rust's
 * run (so the strict application is), 'undecided' when k-rust kept its definedness as an open
 * condition. `head`: the KORE symbol at the root of `operand`, absent for a variable, a domain
 * value, a collection, an injection or a conjunction. `operand`: one instance, an example that is
 * no part of the entry's identity. `written`: the operand as the application wrote it, where it
 * differs from `operand` (the right operand of `andBool`, `orBool` or `impliesBool` before its
 * simplification). `openAtom`: the subject of the first definedness atom left open that made the
 * reading 'undecided'. Both are examples as `operand` is, absent where the site has none.
 * `rewriteRule*`: the rewrite rule whose work used the
 * definedness (a memo's reuse included), absent for work outside every rule's scope. `observedIn`: whether the
 * definition's load or this run noted it.
 */
export interface ShortCircuitReading {
  operator?: string
  outcome: 'undefined' | 'undecided'
  head?: string
  operand: Kore
  written?: Kore
  openAtom?: Kore
  rewriteRuleId?: string
  rewriteRuleLabel?: string
  rewriteRuleOrigin?: RuleOrigin
  observedIn: ObservedIn
}

/**
 * A claim of the definition an evaluation found contradicted by the definition's own equations,
 * one of five kinds told apart by `claim`:
 * - `claim: 'total'`: a symbol declared total (or functional) whose equation reduced an
 *   application to defined arguments to bottom, with the fields of `ContradictedTotal`;
 * - `claim: 'preserves-definedness'`: a rule declared so (`ruleId`, `ruleLabel`, `origin`) whose
 *   result term as the step built it (`application`; for a disjunctive right-hand side, every
 *   alternative's, of which the first is named) its normalization found bottom (`undefined`:
 *   where, a subterm of it or of a callee's equation result), with no `symbol` or `kLabel`;
 * - `claim: 'ceil-equation'`: an unconditional ceil equation `#Ceil(l) => #Top` (`ruleId`,
 *   `ruleLabel`, `origin`) that states an application defined (`application`) which an equation
 *   of the definition, applied to it, reduced to bottom (`undefined`: where), with no `symbol` or
 *   `kLabel`.
 * - `claim: 'equation-tie'`: two function equations of one priority group (`ruleId`,
 *   `ruleLabel`, `origin`: the first; `tie`: the sibling and both values) that both apply at an
 *   application (`application`, also `undefined`: it has no allowed denotation) with values that
 *   share no element, one of them non-empty, with no `symbol` or `kLabel`;
 * - `claim: 'owise-tie'`: the same, where every equation of the group is marked owise alone.
 * The other fields are `ContradictedClaimFields`.
 */
export type ContradictedClaim =
  | ({ claim: 'total'; symbol: string; kLabel?: string } & ContradictedClaimFields)
  | ({ claim: 'preserves-definedness' } & ContradictedClaimFields)
  | ({ claim: 'ceil-equation' } & ContradictedClaimFields)
  | ({ claim: 'equation-tie'; tie: ContradictedTie } & ContradictedClaimFields)
  | ({ claim: 'owise-tie'; tie: ContradictedTie } & ContradictedClaimFields)

/** The sibling equation of a tie record and the two values: the first equation's, then its. */
export interface ContradictedTie {
  otherRuleId: string
  otherRuleLabel?: string
  otherOrigin?: RuleOrigin
  values: Kore[]
}

/**
 * The fields of a `ContradictedClaim` of any kind. `rewriteRule*` name the rewrite rule whose
 * attempt or successor's normalization observed it, absent when no rule's work did. `ground`: the
 * application is variable-free and the work that refuted the claim depended on nothing that may
 * differ between models (it read no value the definition leaves open, among the other path facts,
 * and assumed nothing but true: for `total` and `ceil-equation`, no constraint of the state; for
 * `preserves-definedness`, every constraint of the step simplified to true, so its `requires` was
 * decided), so the claim is false at that input in every model that agrees with the request's
 * inputs (on the I/O route, the console state too) and with k-rust's order of console effects; a
 * non-ground record shows nothing. `observedIn`: whether the definition's
 * load or this run observed it; a leaf's records are always 'run'.
 */
export interface ContradictedClaimFields {
  ruleId: string
  ruleLabel?: string
  origin?: RuleOrigin
  application: Kore
  undefined: Kore
  rewriteRuleId?: string
  rewriteRuleLabel?: string
  rewriteRuleOrigin?: RuleOrigin
  ground: boolean
  observedIn: ObservedIn
  /** `ceil-equation` only: the equation is a `simplification` claim no site applies (no row decides it at its hooked head), a diagnostic of the text on which no step rests and which bears on no verdict. Absent otherwise. */
  withheldClaim?: boolean
  /** `ceil-equation` only: the equation is an axiom (no `simplification`), a sentence of the theory true in every model, so a ground record leaves the text no model. Never together with `withheldClaim`. Absent otherwise. */
  axiom?: boolean
}

/**
 * A value the definition leaves open that a run read: the hook that computed it and what is open
 * about it. For `fresh-association`, a choice of the compiler, `hook` is the `UNIQUE_ID` of the
 * rule with two or more `!` names whose candidate a step built. For `literal`, a literal whose
 * element the literal rules leave open, `hook` is the `UNIQUE_ID` of the rule or equation holding
 * it, which a step attempted, or the request's own literal as written. `row` is the open-point
 * registry row the value names, absent for an `outside-domain` value of a hook the shared row set
 * has no row for, for `rangemap-order`, which no row reads (kk:t566-rangemap-keys-list-values), for
 * `float-spelling`, which none reads either (kk:t471-float2string-spelling), and for `json-term`,
 * `json-edge-term` and `json-text`, which no row reads (kk:t475-json-string-conversions,
 * kk:t805-json-valid-text-edges).
 */
export interface ChosenValue {
  hook: string
  class: ChosenClass
  row?: string
}

export type ChosenClass =
  | 'order'
  | 'item'
  | 'fresh-name'
  | 'effect-order'
  | 'fresh-association'
  | 'float-rounding'
  | 'outside-domain'
  | 'rangemap-order'
  | 'float-spelling'
  | 'json-term'
  | 'json-edge-term'
  | 'json-text'

/**
 * The `UNIQUE_ID`s of the rules and equations a run used, each list sorted: `applied` those it
 * applied, `matched` those plus every one whose condition it began to decide for a matched
 * instance. Both cover every explored path, whatever the result modality.
 */
export interface RunCoverage {
  applied: string[]
  matched: string[]
  /**
   * Present exactly when the request set `collectOffered`: `matched` plus every rule and equation
   * whose left-hand side matched a subject the run selected it as a candidate for, whether or not
   * the run went on to decide its condition there.
   */
  offered?: string[]
  /**
   * Present exactly when the request set `collectConditions`: the records of each named rule
   * whose `requires` the run began to decide, by rule id.
   */
  conditions?: RuleConditions[]
  /**
   * Present exactly when the request set `collectCounts`: each id of `applied` with the number
   * of times the run applied it (at least 1): for a rewrite rule, the successors and
   * undefined-step entries its steps built; for an equation, the instances that gave a result.
   */
  appliedCounts?: Record<string, number>
  /**
   * Present exactly when the request set `collectCommitted`: every rewrite rule whose successor
   * the run committed to (its own normalization showed it defined); a candidate rolled back for an
   * undefined successor is left out, and a successor a `state-set` merge absorbed is in it.
   */
  committed?: string[]
  /**
   * Present exactly when the request set `collectGuards`: the guard outcomes of each named rule
   * and equation whose `requires` the run entered, by id.
   */
  guards?: AxiomGuard[]
  /**
   * Present exactly when the request set `collectBindings`: the operand heads and binder values
   * of the run's fired instances.
   */
  bindings?: RunBindings
  /**
   * Present exactly when the request set `collectWindows` to `d`: every sequence of at most `d`
   * rewrite rules, by id, some path committed to as consecutive steps, sorted; its windows of
   * length 1 are `committed`, and no equation or cut-point rule's proposed step is in one.
   */
  windows?: string[][]
  /**
   * Present exactly when not empty: each pair of equations, by id, where the run applied `child`
   * while it evaluated the `requires` or the right-hand side of an instance of `parent`, sorted,
   * each once. An application with no parent equation is no edge; like `applied`, the list can
   * miss an edge but never invents one (docs/compatibility.md, "Equation edges").
   */
  equationEdges?: { parent: string; child: string }[]
  tieMatched?: string[]
  definednessTrusted?: string[]
}

/** What an execute request records of its run's fired instances (`collectBindings`). */
export interface BindingCollection {
  /** Symbols by KORE name, recorded where one is the head (through injections) of an operand. */
  symbols?: string[]
  /** Template binders: a rule or equation by `UNIQUE_ID` or label, a variable by its name in the definition, and the most values kept. */
  binders?: { axiom: string; variable: string; cap: number }[]
  /**
   * The longest syntax path recorded, a positive integer: the sequences of the named symbols
   * along consecutive argument positions, of length 2 up to it, that start at a position a fired
   * instance inspected, built or took as an operand. Absent: no path is recorded.
   */
  depth?: number
}

/** The bindings of a run's fired instances. */
export interface RunBindings {
  /** Per rule and equation, by id, the named symbols that were the head of an operand. */
  operands: { axiom: string; symbols: string[] }[]
  /**
   * Per selected binder bound at some fired instance: the least `cap` `Int` literals bound, in
   * decimal and ascending; `truncated` (present when true) when a further one was left out;
   * `nonliteral` (present when true) when some instance bound a value that is no `Int` literal.
   */
  binders: {
    axiom: string
    variable: string
    values: string[]
    truncated?: boolean
    nonliteral?: boolean
  }[]
  /**
   * Present exactly when the collection set `depth`: per rule and equation, by id, the syntax
   * paths its fired instances touched, each `symbols` (KORE names, outermost first) and
   * `positions` (the 0-based argument positions between them).
   */
  paths?: { axiom: string; paths: { symbols: string[]; positions: number[] }[] }[]
}

/** Which rules' and equations' guard outcomes an execute request collects (`collectGuards`). */
export interface GuardCollection {
  /** Rules and equations by `UNIQUE_ID` or label. */
  axioms: string[]
  /** The largest entry, in term nodes, the run's cache keeps (default 256). */
  maxValueSize?: number
  /** The most polls one entry's evaluation may make (default 1000000); what it stops is 'undecided-stopped'. */
  recordPolls?: number
  /** The most entries the run's cache recognizes before it is cleared (default 4096). */
  cacheKeys?: number
  /** The most valuation combinations kept per axiom, the least in their order (default 256). */
  combinationLimit?: number
}

/**
 * The guard outcomes of one rule or equation. A node's outcome counts only where it is reached in
 * written order: an operand of a conjunction where every operand before it is 'true', of a
 * disjunction where every one before it is 'false'.
 */
export interface AxiomGuard {
  axiom: string
  /** The nodes of the written `requires`, in preorder. */
  nodes: GuardNode[]
  outcomes: GuardOutcome[]
  /** Distinct valuations of the atoms ('term' and 'predicate' nodes, in preorder) with the guard outcome. */
  combinations: { atoms: ConditionTruth[]; outcome: GuardOutcome }[]
  /** Present (true) when a further combination was left out by the limit. */
  combinationsTruncated?: boolean
}

export interface GuardNode {
  /** The conjunct's index, then the operand's index at each level down. */
  path: number[]
  shape:
    | { node: 'connective'; connective: ConditionConnective }
    | { node: 'equals'; literal: boolean }
    | { node: 'term' | 'predicate'; term: Kore }
  reached: GuardNodeOutcome[]
}

export type GuardNodeOutcome =
  | 'true'
  | 'false'
  | 'undefined'
  | 'undecided-symbolic'
  | 'undecided-unevaluated'
  | 'undecided-stopped'

export type GuardOutcome =
  | 'held'
  | 'refuted-false'
  | 'refuted-undefined'
  | 'refuted-decided'
  | 'undecided-no-solver'
  | 'undecided-solver-unknown'
  | 'undecided-untranslatable'
  | 'undecided-inconsistent-path'
  | 'undecided-solver-error'
  | 'undecided-simplification'
  | 'undecided-open'
  | 'undecided-untried'
  | 'stopped'

/** Which rules' condition entries an execute request records (`collectConditions`). */
export interface ConditionCollection {
  /** Rewrite rules by `UNIQUE_ID` or label. */
  rules: string[]
  /** The most records kept per rule: the first distinct entries in the run's order, with no preference among them (default 32). */
  limit?: number
  /** The largest value a record holds, in term nodes (default 256); larger ones are 'omitted'. */
  maxValueSize?: number
  /**
   * The most polls one record's evaluation may make (default 1000000); what it stops is 'stopped' or
   * 'undecided'. Records run off the step clock: with a step timeout, a run may exceed it in wall
   * time by up to (rules recorded x `limit`) records of this many polls each.
   */
  recordPolls?: number
}

export interface RuleConditions {
  /** The rule's `UNIQUE_ID`. */
  rule: string
  /** The distinct entries into the rule's `requires`, in the order the run first made them. */
  records: ConditionRecord[]
  /** Present (true) when a further distinct entry was left out by the limit. */
  truncated?: boolean
}

/** One entry into a rule's `requires`: its bindings, the condition with every node's truth, and the attempt's verdict. */
export interface ConditionRecord {
  /** The bindings of the condition's variables, named as the rule is written, sorted. */
  bindings: RecordedBinding[]
  /** The `requires` as written, one predicate node per conjunct; it holds exactly when every conjunct is 'true'. */
  condition: ConditionNode[]
  /** What the attempt decided about the condition, with the run's solver. */
  verdict?: ConditionVerdict
  /** Present (true) when the run had read an implementation-chosen value: terms may be one model's. */
  chosen?: boolean
}

/**
 * 'held' (the condition holds; the attempt goes on to build the successor, which can still fail),
 * 'refuted' (false, undefined or contradicted by the path), 'undecided', 'stopped', or 'reentered'
 * (the condition bound variables the match left unbound; the rule's next record is the complete
 * entry).
 */
export type ConditionVerdict = 'held' | 'refuted' | 'undecided' | 'stopped' | 'reentered'

/**
 * A node's truth without a solver: 'true' and 'false' are decisions; 'undefined' (Boolean nodes
 * only) says the node's term denotes no value (a partial operation outside its domain, or path
 * conditions without a model); 'undecided' decides nothing.
 */
export type ConditionTruth = 'true' | 'false' | 'undefined' | 'undecided'

export interface RecordedBinding {
  variable: Kore
  value: RecordedValue
}

/**
 * A term of a record: 'value' (constructors and domain values only), 'unevaluated' (variable-free
 * with an application left as it is), 'symbolic' (with variables), 'undefined', 'stopped' (its
 * evaluation was interrupted), or 'omitted' (larger than `maxValueSize`).
 */
export type RecordedValue =
  | { kind: 'value' | 'unevaluated' | 'symbolic'; term: Kore }
  | { kind: 'undefined' | 'stopped' | 'omitted' }

/**
 * The K Boolean connectives (strict functions on Bool) and the matching-logic ones (on two-valued
 * predicates).
 */
export type ConditionConnective =
  | 'notBool'
  | 'andBool'
  | 'andThenBool'
  | 'orBool'
  | 'orElseBool'
  | 'impliesBool'
  | 'xorBool'
  | '\\not'
  | '\\and'
  | '\\or'
  | '\\implies'
  | '\\iff'

/**
 * A node of a condition as written, with its truth: a connective, `\equals(b, literal)` of a Boolean
 * term ('equals': 'true' exactly where `b` is defined and equal to `literal`), or an atom.
 */
export type ConditionNode =
  | { node: 'connective'; connective: ConditionConnective; children: ConditionNode[]; value: ConditionTruth }
  | { node: 'equals'; literal: boolean; child: ConditionNode; value: ConditionTruth }
  | ({ node: 'atom' } & ConditionAtom)

export interface ConditionAtom {
  /** The KORE symbol, a matching-logic connective such as `\equals`, 'absent', or absent for a variable or literal. */
  head?: string
  /** The symbol's hook, such as 'INT.lt'. */
  hook?: string
  /** The operands, simplified under the instance. */
  operands: RecordedValue[]
  /** The positions in the record's `bindings` of the variables the atom mentions; absent when none. */
  reads?: number[]
  /** The atom's truth. */
  value: ConditionTruth
}

export interface TransitionId {
  rule: string
  /** Lowercase SHA-256 of canonical compact successor KORE. */
  target: string
}

export interface BackendBinding {
  variable: Kore
  value: Kore
}

export interface BackendTermPair {
  left: Kore
  right: Kore
}

export type BackendEffect = { kind: 'user-log'; message: string }

/** The kind of committed transition. */
export type TransitionClass =
  | 'rewrite'
  | 'remainder'
  /** Reserved for a circularity or trusted claim applied inside an observable proof; no operation emits it yet. */
  | 'claim'

/** The kind of rule applied while normalizing a branch state. */
export type EvaluationClass = 'function-equation' | 'simplification' | 'builtin'

/** A committed transition; `id` is an element of the branch it is reported on, in order. */
export interface TransitionObservation {
  kind: 'transition'
  id: TransitionId
  class: TransitionClass
  ruleLabel?: string
  bindings: BackendBinding[]
  introducedPredicates: Kore[]
  before: Kore
  after: Kore
  /** Attributes committed branch effects to this observed transition. */
  effects: BackendEffect[]
  /**
   * The first collection value `before` holds that has no writing in the text's symbols; absent
   * when every value it holds has one. When present, `before` is not the state's writing.
   */
  beforeUnwritable?: UnwritableMark
  /** As `beforeUnwritable`, of `after`. */
  afterUnwritable?: UnwritableMark
}

/**
 * An equation, simplification, or builtin application that normalized a state of the branch.
 * `anchor` is the number of branch entries preceding it: the normalized state is the one reached
 * by the first `anchor` transitions (the initial state when 0). Diagnostic only: presence,
 * multiplicity, and order depend on the simplifier's strategy.
 */
export interface EvaluationObservation {
  kind: 'evaluation'
  rule: string
  class: EvaluationClass
  ruleLabel?: string
  anchor: number
  before: Kore
  after: Kore
  effects: BackendEffect[]
  /** As `TransitionObservation.beforeUnwritable`, of `before`. */
  beforeUnwritable?: UnwritableMark
  /** As `TransitionObservation.afterUnwritable`, of `after`. */
  afterUnwritable?: UnwritableMark
}

export interface UncommittedObservation {
  kind: 'uncommitted'
  id: TransitionId
  ruleLabel?: string
  /** Effects attempted by a rolled-back transition; no leaf commits them. */
  effects: BackendEffect[]
  reason: 'rolled-back'
}

export type ObservationEvent =
  | TransitionObservation
  | EvaluationObservation
  | UncommittedObservation

export interface ObservationOptions {
  /** Exact executable rewrite, equation, simplification, or definedness ids. [] emits no events but retains every branch identity. Omit to include builtins. */
  rules?: string[]
}

export type SearchType = 'final' | 'all' | 'one-step' | 'one-or-more-steps'

export interface SearchOptions {
  state: Kore
  moduleName?: string
  searchType?: SearchType
  maxDepth?: number
  maxBreadth?: number
  /**
   * Maximum materialized states, witnesses, or matches. Truncation is always reported by a
   * `result-bound` entry. Path searches can enumerate exponentially many acyclic witnesses, so
   * callers should set this bound when the definition can converge repeatedly.
   */
  maxResults?: number
  maxSimplificationIterations?: number
  /** How the search reads the parameters of KCore's registry (default 'default'). */
  readingMode?: ReadingMode
  /**
   * Named readings the search runs under, each a reading id `kk:<entry>#<reading>` or
   * `kk:<entry>/<point>#<reading>`: at a point they name the search takes their reading, in
   * either mode, and every state's `readings` lists them; elsewhere it reads as `readingMode`
   * says. A malformed list, or a reading krust has no path for (or one the definition's load
   * contradicts), is refused before the search runs. Every search reads it, a pattern search
   * included.
   */
  readings?: string[]
  /**
   * The readings the start state's own content rests on, as `ExecuteOptions.startReadings`
   * states them. Every search reads it, a pattern search included.
   */
  startReadings?: ParameterReading[]
  schemaVersion?: number
}

export interface SearchPatternOptions extends SearchOptions {
  pattern: Kore
}

export interface SearchState {
  state: Kore
  /** Diagnostics of the path in `trace`, each distinct one once, in first-occurrence order. */
  diagnostics?: BackendDiagnostic[]
  /** The readings of open parameters the path's steps took; absent when none. */
  readings?: ParameterReading[]
  depth: number
  trace: BackendTraceEntry[]
  branch?: TransitionId[]
  observations?: ObservationEvent[]
  /**
   * The first collection value the state holds that has no writing in the text's symbols;
   * absent when every value it holds has one. When present, `state` is not the state's writing.
   */
  unwritable?: UnwritableMark
}

/**
 * A reported state holds a value of the collection sort `sort` whose writing needs `role`,
 * which no symbol of the signature plays (a symbol plays a role only by the role's hook,
 * `entry` = `kk:t794-collection-sort-keys`). The state's KORE writes the value with the plain
 * symbol the sort's key names for the role, which states another value.
 */
export interface UnwritableMark {
  /** The collection sort, as KORE text. */
  sort: string
  role: 'unit' | 'element' | 'concat'
  entry: string
}

export interface PathWitness {
  id: TransitionId[]
  state: Kore
  /** Diagnostics of this witness's path, as for `SearchState.diagnostics`. */
  diagnostics?: BackendDiagnostic[]
  /** The readings of open parameters the path's steps took; absent when none. */
  readings?: ParameterReading[]
  depth: number
  trace: BackendTraceEntry[]
  observations?: ObservationEvent[]
  /** As `SearchState.unwritable`. */
  unwritable?: UnwritableMark
}

export type BuiltinFailure =
  | { kind: 'wrong-arity'; hook: string; expected: number; actual: number }
  | { kind: 'unexpected-sort'; hook: string; expected: string; actual: string }
  | { kind: 'alternative-sorts-differ'; thenSort: string; elseSort: string }
  | { kind: 'incompatible-map-sorts'; left: string; right: string }
  | { kind: 'invalid-float-token'; hook: string; token: string }
  | { kind: 'hook-failed'; hook: string; provider: string; message: string }

export type TranslationFailure =
  | { kind: 'non-boolean-and'; term: Kore }
  | { kind: 'placeholder-out-of-bounds'; placeholder: number; arguments: number }
  | { kind: 'unsupported-predicate'; predicate: string }
  | { kind: 'parametric-sort'; sort: string }
  | { kind: 'smt-lemma-surplus-mappings'; rule: string; terms: Kore[] }
  | { kind: 'smt-lemma-surplus-predicates'; rule: string; predicates: Kore[] }
  | { kind: 'missing-smt-lemma-variable'; rule: string; variable: Kore }

export type ConditionIndeterminacy =
  | { kind: 'no-solver' }
  | { kind: 'implication-indeterminate' }
  | { kind: 'smt-unknown'; reason: string }
  | { kind: 'inconsistent-path-condition' }
  | { kind: 'untranslatable'; error: TranslationFailure }
  | { kind: 'non-functional-binding' }
  | { kind: 'unbound-result-variables'; variables: string[] }

/** A variable of an equation as an `undecided-condition` diagnostic's predicates spell it (`Eq-hVarY`) and as the definition names it (`VarY`). */
export type RuleVariable = { name: string; definitionName: string }

export type BackendDiagnostic =
  | {
      /** Reported only for an attempt whose outcome the simplification kept: the equation applied, or no other equation rewrote the subject and the simplification's result still holds it. An attempt whose `requires` was refuted, one that another equation superseded, one whose subject a later part of the same simplification dropped, and one made while simplifying the condition of an enclosing attempt that was itself refuted, superseded or dropped report nothing. */
      kind: 'undecided-condition'
      ruleId: string
      /** The first written sentence of the equation's axiom, the first of its ruleCatalog entry's `origins`; with `ruleId` it names an equation whose id is 'UNKNOWN'. */
      origin?: RuleOrigin
      reason: ConditionIndeterminacy
      /** The equation's instantiated `requires` (the equation was not used), or, once it held, the definedness of the terms the match bound (the result carries them). */
      predicates: Kore[]
      /** The equation's own variables that `predicates` name free, with their names in the definition. */
      ruleVariables: RuleVariable[]
    }
  | { kind: 'undecided-predicate'; predicate: Kore; reason: ConditionIndeterminacy }
  | { kind: 'simplification-budget-exhausted'; limit: number; subject: 'term' | 'predicates' }
  | {
      kind: 'rule-condition-unsimplified'
      ruleId: string
      /** The first written sentence of the rule's axiom, as for 'undecided-condition'; with `ruleId` it names a rule whose id is 'UNKNOWN'. */
      origin?: RuleOrigin
      limit: number
    }
  | {
      kind: 'rule-condition-failed'
      ruleId: string
      /** The first written sentence of the rule's axiom, as for 'undecided-condition'; with `ruleId` it names a rule whose id is 'UNKNOWN'. */
      origin?: RuleOrigin
      failure: SearchFailure
    }
  | { kind: 'unsupported-hook-unevaluated'; hook: string; reason: string }
  | { kind: 'undefined-initial-instances'; definedness: Kore[] }
  /**
   * The path read a value of `hook` the definition leaves open: in another model of the
   * definition this leaf may differ or be absent. A leaf without one is a leaf in every such
   * model; under `state-set` that covers its configuration and halt, not its depth and trace. A
   * path fact: it stays on the paths that depend on the work that found it, whatever became of
   * that work, and never causes or prevents a `state-set` merge.
   */
  | { kind: 'implementation-chosen-value'; hook: string; class: ChosenClass; row?: string }
  /**
   * The path's decisions rest on an evaluation that found a claim of the definition contradicted
   * by its own equations (a condition it refuted, a candidate it removed, the halt); the fields
   * are those of `ContradictedClaim`. k-rust reads the undefined value as undefined, the answer
   * without the claim; in a model of the claim the decision may differ. A path fact: it stays on
   * the paths that depend on the work that found it, whatever became of that work, and never
   * causes or prevents a `state-set` merge.
   */
  | ({ kind: 'contradicted-claim' } & ContradictedClaim)

export type SmtFailure =
  | { kind: 'translation'; error: TranslationFailure }
  | { kind: 'unavailable' }
  | { kind: 'unknown'; reason: string }
  | { kind: 'inconsistent-ground-truth' }
  /** An internal error of the solver: it answered nothing; `reason` is its text for the error. */
  | { kind: 'solver-fault'; reason: string }
  /** `translationBlamed` (only ever `true`): the script held only text k-rust's translation wrote, so the rejection is a defect of k-rust. */
  | { kind: 'malformed-script'; message: string; translationBlamed?: true }
  | { kind: 'missing-model' }
  | { kind: 'missing-model-value'; variable: Kore }
  | { kind: 'invalid-model-value'; variable: Kore; value: string }

export type SearchSatisfiability =
  | { kind: 'sat' }
  | { kind: 'unsat' }
  | { kind: 'unknown'; reason: string }
  | { kind: 'error'; error: SmtFailure }

/**
 * How a stop open at several parameters rests on them: 'alternatives', a reading of any one
 * suffices; 'joint', the step needs a reading of every one; 'conditional', the step needs some
 * outright and each other one only where a parameter it bears under takes another reading than a
 * named one (a fixed relation of the registry, which the stop's message states). A stop at one
 * parameter has none.
 */
export type OpenPointsKind = 'alternatives' | 'joint' | 'conditional'

export type SearchFailure =
  | { kind: 'stack-exhausted' }
  /** A macro or alias survived preprocessing; no solver query is reported. */
  | { kind: 'surviving-macro-or-alias'; symbol: string }
  | { kind: 'builtin'; error: BuiltinFailure }
  | { kind: 'conflicting-results'; rules: string[] }
  /** A rule query was undecided; error kind unavailable means this build lacks a solver. */
  | { kind: 'smt'; rule?: string; error: SmtFailure }
  /** A predicate query was undecided; error kind unavailable means this build lacks a solver. */
  | { kind: 'smt-predicate'; predicate: Kore; error: SmtFailure }
  | { kind: 'inconsistent-ground-truth'; rule?: string }
  | { kind: 'iteration-limit'; limit: number; term: Kore | null }
  | { kind: 'predicate-iteration-limit'; limit: number; predicate: Kore | null }
  | { kind: 'evaluation-cycle'; steps: number; term: Kore }
  | { kind: 'invalid-builtin-result-symbol'; hook: string; symbol: string }
  | { kind: 'unsupported-hook'; hook: string; reason: string; term: Kore }
  /** Unsupported unification remainder; an earlier unevaluated equation may still depend on a solver. */
  | { kind: 'match'; rule: string; bindings: BackendBinding[]; remainder: BackendTermPair[] }
  /** Rule variables remain unbound; this does not report a missing solver. */
  | { kind: 'instantiation'; rule: string; missingVariables: Kore[] }
  /** Rule condition needs a solver absent from this build. */
  | { kind: 'requires'; rule: string; predicates: Kore[] }
  | { kind: 'concreteness'; rule: string; variable: Kore }
  /** Priority-group remainder is undecided; satisfiability error kind unavailable means no solver. */
  | {
      kind: 'remainder'
      rules: string[]
      predicates: Kore[]
      satisfiability: SearchSatisfiability
    }
  /**
   * The run stopped at a step depending on `parameter`, a parameter of KCore's registry, taking
   * no reading of it (`readingMode` 'strict', or an undecided parameter), and the step gives no
   * successors: `rule` is the rule whose attempt stopped there, `term` the term the step depends
   * on, where known. A stop open at several parameters names them in `parameters`, a parameter
   * after one it bears under, and has no `parameter`; `pointsKind` says how it rests on them
   * (`OpenPointsKind`), so a joint or conditional stop is never read as alternatives. `at` is
   * 'end' where the stop stands at an end, not a step: the state is reached and reported (a final
   * or bound leaf, a terminal, cut-point or branch leaf, a search's result, bound entry or
   * witness), and only its claim to be reached rests on the parameters (the count its path owes);
   * absent at a step.
   */
  | ({ kind: 'open-point'; rule?: string; term?: Kore; at?: 'end' } & ({ parameter: string } | { parameters: string[]; pointsKind: OpenPointsKind }))

export type SearchIncomplete =
  | { kind: 'result-bound' }
  | { kind: 'depth-bound'; state: SearchState }
  | { kind: 'breadth-bound'; states: SearchState[] }
  | { kind: 'indeterminate'; state: SearchState; reason: SearchFailure }
  | { kind: 'cancelled'; state: SearchState }
  | { kind: 'simplification'; state: SearchState; error: SearchFailure }
  | {
      kind: 'match'
      state: SearchState
      bindings: BackendBinding[]
      remainder: BackendTermPair[]
    }
  /** The target's list scan stopped at `bound` placements tried; the ways it decided are matches. */
  | { kind: 'placement-bound'; state: SearchState; bound: number }
  | { kind: 'smt'; state: SearchState; error: SmtFailure }

export interface SearchResult {
  /** As `ExecutionResult.checked`. */
  checked?: false
  schemaVersion: number
  modality: 'state-set'
  states: SearchState[]
  effects: BackendEffect[]
  incomplete: SearchIncomplete[]
  /** Every initial state had no instance before any step; absent when false. */
  initialBottom?: true
  /**
   * Every distinct value the definition leaves open that the search read, in first-read order;
   * absent when none. When absent, every model of the definition that agrees with the request's
   * inputs and k-rust's order of console effects gives the same results, entries and end.
   */
  implementationChosenValues?: ChosenValue[]
  /** Every distinct contradicted claim the search and its definition's load observed, as for `ExecutionResult.contradictedClaims`; absent when none. */
  contradictedClaims?: ContradictedClaim[]
  /** Every distinct `Bytes` result the memory allowance refused, as for `ExecutionResult.allowanceRefusals`; absent when none. */
  allowanceRefusals?: UnevaluatedHook[]
  /** Every other distinct application left unevaluated as an unsupported hook, as for `ExecutionResult.unsupportedHooks`; absent when none. */
  unsupportedHooks?: UnevaluatedHook[]
  /** Every distinct short-circuit reading the search and its definition's load noted, as for `ExecutionResult.shortCircuitReadings`; absent when none. */
  shortCircuitReadings?: ShortCircuitReading[]
  /** Every reading of an open parameter the search took, the work that decided whether further results may exist included; absent when none. */
  readings?: ParameterReading[]
}

/** The answer of `simplify`: the simplified pattern, and the readings of open parameters the simplification took (outside every reading scope, or in the request's `readingMode`), the conditions the pattern rests on. */
export interface SimplifyResult {
  state: Kore
  /** Every reading of an open parameter the simplification took; absent when none. */
  readings?: ParameterReading[]
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: { row: string; pick: string }[]
}

export interface PathSearchResult {
  /** As `ExecutionResult.checked`. */
  checked?: false
  schemaVersion: number
  modality: 'path-set'
  witnesses: PathWitness[]
  effects: BackendEffect[]
  incomplete: SearchIncomplete[]
  /** Every initial state had no instance before any step; absent when false. */
  initialBottom?: true
  /**
   * Every distinct value the definition leaves open that the search read, in first-read order;
   * absent when none. When absent, every model of the definition that agrees with the request's
   * inputs and k-rust's order of console effects gives the same results, entries and end.
   */
  implementationChosenValues?: ChosenValue[]
  /** Every distinct contradicted claim the search and its definition's load observed, as for `ExecutionResult.contradictedClaims`; absent when none. */
  contradictedClaims?: ContradictedClaim[]
  /** Every distinct `Bytes` result the memory allowance refused, as for `ExecutionResult.allowanceRefusals`; absent when none. */
  allowanceRefusals?: UnevaluatedHook[]
  /** Every other distinct application left unevaluated as an unsupported hook, as for `ExecutionResult.unsupportedHooks`; absent when none. */
  unsupportedHooks?: UnevaluatedHook[]
  /** Every distinct short-circuit reading the search and its definition's load noted, as for `ExecutionResult.shortCircuitReadings`; absent when none. */
  shortCircuitReadings?: ShortCircuitReading[]
  /** Every reading of an open parameter the search took, the work that decided whether further results may exist included; absent when none. */
  readings?: ParameterReading[]
}

export interface SearchMatch {
  bindings: BackendBinding[]
  constraints: Kore[]
  state: SearchState
  /** Diagnostics of matching `state` against the pattern, apart from `state.diagnostics`. */
  diagnostics?: BackendDiagnostic[]
  /** The readings of open parameters the match took, apart from `state.readings`; absent when none. */
  readings?: ParameterReading[]
}

export interface PatternSearchResult {
  /** As `ExecutionResult.checked`. */
  checked?: false
  schemaVersion: number
  modality: 'state-set'
  matches: SearchMatch[]
  effects: BackendEffect[]
  incomplete: SearchIncomplete[]
  /** Every initial state had no instance before any step; absent when false. */
  initialBottom?: true
  /**
   * Every distinct value the definition leaves open that the search read, in first-read order;
   * absent when none. When absent, every model of the definition that agrees with the request's
   * inputs and k-rust's order of console effects gives the same results, entries and end.
   */
  implementationChosenValues?: ChosenValue[]
  /** Every distinct contradicted claim the search and its definition's load observed, as for `ExecutionResult.contradictedClaims`; absent when none. */
  contradictedClaims?: ContradictedClaim[]
  /** Every distinct `Bytes` result the memory allowance refused, as for `ExecutionResult.allowanceRefusals`; absent when none. */
  allowanceRefusals?: UnevaluatedHook[]
  /** Every other distinct application left unevaluated as an unsupported hook, as for `ExecutionResult.unsupportedHooks`; absent when none. */
  unsupportedHooks?: UnevaluatedHook[]
  /** Every distinct short-circuit reading the search and its definition's load noted, as for `ExecutionResult.shortCircuitReadings`; absent when none. */
  shortCircuitReadings?: ShortCircuitReading[]
  /** Every reading of an open parameter the search took, the work that decided whether further results may exist included; absent when none. */
  readings?: ParameterReading[]
}

export interface PathSearchMatch {
  bindings: BackendBinding[]
  constraints: Kore[]
  witness: PathWitness
  /** Diagnostics of matching `witness` against the pattern, apart from `witness.diagnostics`. */
  diagnostics?: BackendDiagnostic[]
  /** The readings of open parameters the match took, apart from `witness.readings`; absent when none. */
  readings?: ParameterReading[]
}

export interface PathPatternSearchResult {
  /** As `ExecutionResult.checked`. */
  checked?: false
  schemaVersion: number
  modality: 'path-set'
  matches: PathSearchMatch[]
  effects: BackendEffect[]
  incomplete: SearchIncomplete[]
  /** Every initial state had no instance before any step; absent when false. */
  initialBottom?: true
  /**
   * Every distinct value the definition leaves open that the search read, in first-read order;
   * absent when none. When absent, every model of the definition that agrees with the request's
   * inputs and k-rust's order of console effects gives the same results, entries and end.
   */
  implementationChosenValues?: ChosenValue[]
  /** Every distinct contradicted claim the search and its definition's load observed, as for `ExecutionResult.contradictedClaims`; absent when none. */
  contradictedClaims?: ContradictedClaim[]
  /** Every distinct `Bytes` result the memory allowance refused, as for `ExecutionResult.allowanceRefusals`; absent when none. */
  allowanceRefusals?: UnevaluatedHook[]
  /** Every other distinct application left unevaluated as an unsupported hook, as for `ExecutionResult.unsupportedHooks`; absent when none. */
  unsupportedHooks?: UnevaluatedHook[]
  /** Every distinct short-circuit reading the search and its definition's load noted, as for `ExecutionResult.shortCircuitReadings`; absent when none. */
  shortCircuitReadings?: ShortCircuitReading[]
  /** Every reading of an open parameter the search took, the work that decided whether further results may exist included; absent when none. */
  readings?: ParameterReading[]
}

export interface PatternOptions {
  state: Kore
  moduleName?: string
  schemaVersion?: number
}

/**
 * The options of `simplify`: a pattern's, and the reading mode the simplification answers in.
 * Absent, the simplification is a plain one, which opens no reading scope: a decision resting on
 * a reading of an open parameter is withheld (left unevaluated), except where work in no scope is
 * answered as a default-mode run (hook-at-declared-sort), whose readings `readings` lists. Named,
 * it is a request in that mode, as `krust kore simplify` answers one: `default` takes a decided
 * parameter's default where a step depends on one and lists every reading taken, the definition's
 * load readings included; where it takes no reading of a parameter a step depends on (`strict`,
 * or an undecided parameter), `simplify` throws naming that open point.
 */
export interface SimplifyOptions extends PatternOptions {
  readingMode?: ReadingMode
}

export interface ImplicationOptions {
  antecedent: Kore
  consequent: Kore
  moduleName?: string
  schemaVersion?: number
}

export interface ImplicationCondition {
  predicate: Kore
  substitution: Kore
  witnesses: Kore
}

export interface ImplicationResult {
  schemaVersion: 2
  /**
   * `invalid` only when an instance of the antecedent outside the consequent was shown; a
   * refutation whose antecedent may be empty is `unknown`, with its condition and failure kept.
   */
  status: 'valid' | 'invalid' | 'unknown'
  condition?: ImplicationCondition
  /**
   * On an 'invalid' or 'unknown' result that found one, the part of the consequent that the
   * antecedent's instances outside it fail: 'term-mismatch' (the consequent's term does not
   * match; no condition), 'partial-coverage' (a remainder of that match fails; condition is the
   * part of the antecedent that would lie in the consequent), 'consequent-condition' (the term
   * matches and the consequent's condition is refuted, or on 'unknown' fails on part of the
   * antecedent; condition is the match's).
   */
  failure?:
    | 'term-mismatch'
    | 'partial-coverage'
    | 'consequent-condition'
}

export interface ModelResult {
  satisfiable: 'sat' | 'unsat' | 'unknown'
  substitution?: Kore
  reason?: string
}

export interface ProveOptions {
  moduleName?: string
  claim?: string
  /** Guarded circularities; default: selected claim and trusted claims. An empty list disables them. */
  circularities?: string[]
  maxDepth?: number
  minDepth?: number
  breadthLimit?: number
  maxCounterexamples?: number
  maxSimplificationIterations?: number
  allowVacuous?: boolean
  depthFirst?: boolean
  stepTimeoutMs?: number
  movingAverageTimeout?: boolean
  /** How the proof reads the parameters of KCore's registry (default 'default'). */
  readingMode?: ReadingMode
  schemaVersion?: number
}

export interface ProofLeaf {
  state: Kore
  depth: number
  /** True only when this stuck leaf certifies a counterexample. */
  certified?: boolean
  /** Proven by vacuity; the displayed predecessor is not necessarily empty. */
  vacuous?: boolean
  /** Actual claim applications on this path; not a termination certificate. */
  claimSteps?: BackendTraceEntry[]
  /** A total declaration contradicted on an empty leaf. */
  contradictedTotal?: ContradictedTotal
  /**
   * 'proven': the state implies the claim's right-hand side. 'trusted': the claim is trusted and
   * this is its left-hand side, unexplored. 'stuck': outside the right-hand side with no
   * successor (it disproves the claim only under status 'disproved'). 'trivial': an undefined
   * step, a rule applies and its result is empty. 'vacuous': the constraint is bottom.
   * 'depth-bound', 'breadth-bound': left unexplored at the bound. 'timeout': the step passed its
   * deadline, ending the proof. 'stack-exhausted': the step ran out of stack, the proof goes on.
   * 'indeterminate': the implication, the step or a circularity was not decided.
   */
  outcome:
    | 'proven'
    | 'trusted'
    | 'stuck'
    | 'trivial'
    | 'vacuous'
    | 'depth-bound'
    | 'breadth-bound'
    | 'timeout'
    | 'stack-exhausted'
    | 'indeterminate'
  /** Why a 'timeout', 'stack-exhausted' or 'indeterminate' leaf ended there, for a reader only. */
  detail?: string
  /** The parameter P of an 'indeterminate' leaf that stopped at a step depending on P, taking no reading of it (strict mode, or an undecided parameter); what lies past the step may or may not differ between P's readings. Absent otherwise, and on a leaf open at several parameters together, which names them in `openPoints` instead. */
  openPoint?: string
  /** The parameters of an 'indeterminate' leaf that stopped at a step open at all of them together (it parts only where every one takes another reading than the one that restores it), taking no reading of any, in the registry's row order. Absent otherwise. */
  openPoints?: string[]
  /** How a leaf at `openPoints` rests on them (`OpenPointsKind`). Present exactly where `openPoints` is. */
  openPointsKind?: OpenPointsKind
}

export interface ProofResult {
  claim: string
  status: 'proven' | 'disproved' | 'failed' | 'indeterminate' | 'depth-bound' | 'breadth-bound'
  exploredStates: number
  unexploredStates: number
  /** Trusted reachability claims available to the request, not all definition axioms. */
  trustedClaims?: string[]
  /**
   * The provided hooks the proof evaluated, by hook-table entry name; absent when it evaluated
   * none. The status holds for the functions these hooks' providers compute.
   */
  providedHooks?: string[]
  leaves: ProofLeaf[]
  /** The readings of open parameters the proof's steps took; the status holds under them. Absent when none. */
  readings?: ParameterReading[]
}

/**
 * A definition a fuzz campaign runs on: its sources, loaded and compiled for the Rust backend
 * as `krust kcompile` does, on krun's route.
 */
export interface FuzzDefinitionOptions {
  definition: string
  moduleName: string
  /** The module whose grammar parses the program; selected as `krust kcompile` does when absent. */
  syntaxModule?: string
  sourceName?: string
  /** Additional virtual files keyed by the names used in `requires`. */
  sources?: Readonly<Record<string, string>> | readonly Source[]
  markdownSelector?: string
  /**
   * Load the embedded standard prelude before the definition, as the native build does; its builtin
   * files also resolve for `requires`. Defaults to false.
   */
  includePrelude?: boolean
}

export interface FuzzCampaignOptions extends FuzzDefinitionOptions {
  /** The mutant of a differential target: given exactly when the target is differential. */
  mutant?: FuzzDefinitionOptions
  campaign: FuzzCampaign
}

/**
 * A campaign specification, in the fuzz library's JSON (kebab-case fields).
 *
 * Exactly one of `program` and `kore-template` is given. `options`, `proposers` and `bounds`
 * are partial: each field given replaces the library default, and an unknown field throws.
 * The seed, the rejection cap and the budget's limit are canonical decimal strings, which
 * JavaScript reads and writes exactly at any size, as the report writes them.
 */
export interface FuzzCampaign {
  program?: FuzzProgramSource
  /** A KORE initial configuration whose free element variables are the holes, as KORE text. */
  'kore-template'?: string
  holes?: FuzzHole[]
  target: FuzzTarget
  options?: Partial<FuzzCaseOptions>
  proposers?: Partial<FuzzProposers>
  bounds?: Partial<FuzzGenerationBounds>
  /** Rejected cases after which the campaign ends with `rejected-out`; defaults to `"10000"`. */
  'rejection-cap'?: string
  seed: string
  /**
   * Recorded in the report as given. Without it, the report's `k-rust-revision` is the build
   * identity of the k-rust this package links (`<version>+src.<digest>`), with no stack size.
   */
  identity?: { 'k-rust-revision': string; 'thread-stack-size'?: number | null }
  budget: FuzzBudget
}

/** The unmodified program and its configuration-variable bindings (name without `$`, K text). */
export interface FuzzProgramSource {
  program?: { name: string; text: string; 'start-sort': string } | null
  'config-vars': [string, string][]
}

/** A hole value; integers are decimal strings and bytes lowercase hex. */
export type FuzzValue =
  | { int: string }
  | { bool: boolean }
  | { string: string }
  | { bytes: string }
  | { 'm-int': { width: number; value: string } }
  | { token: { sort: string; text: string } }
  | { list: FuzzValue[] }
  | { set: FuzzValue[] }
  | { map: [FuzzValue, FuzzValue][] }
  | { apply: { symbol: string; arguments: FuzzValue[] } }

export type FuzzHoleLocation =
  | { kind: 'span'; program: string; line?: number | null; column?: number; find: string; literal: string }
  | { kind: 'config-var'; name: string }
  | { kind: 'kore-variable'; name: string }

export interface FuzzConstraints {
  range?: { min?: string | null; max?: string | null } | null
  length?: { min?: number | null; max?: number | null } | null
  elements?:
    | { collection: 'elements'; element: string }
    | { collection: 'entries'; key: string; value: string }
    | null
  choices?: FuzzValue[] | null
}

export interface FuzzHole {
  name: string
  sort: string
  location: FuzzHoleLocation
  constraints?: FuzzConstraints
  'allow-refused-sort'?: boolean
}

export type FuzzRuleRef =
  | { by: 'label'; value: string }
  | { by: 'unique-id'; value: string }
  /** Any line of the rule, from its first to its last, in `source` (a catalog path or a suffix of it). */
  | { by: 'source'; value: { source: string; line: number } }

/** Observer targets are library-only: one read from JSON carries no observer and throws. */
export type FuzzTargetKind =
  | { kind: 'rule'; rule: FuzzRuleRef; mode: 'fired' | 'covered' | 'condition-reached' }
  | { kind: 'pattern'; pattern: string; at: 'final' | 'any-state' }
  | { kind: 'differential' }
  | { kind: 'observer'; name: string }

export interface FuzzTarget {
  kind: FuzzTargetKind
  'run-to-completion': boolean
  'negated-property': boolean
  /**
   * With `run-to-completion`, a rule or pattern hit's end must also be data (constructors,
   * injections, domain values, well-formed collections and irreducible overload applications);
   * `true` when absent. A negated property is exempt: its counterexample is decided by its
   * match.
   */
  'data-end'?: boolean
  /**
   * A rule or pattern hit must also have a run of every path that kink can compare: complete,
   * decided, no diagnostic on any leaf, no stop, chosen value, contradicted claim, allowance
   * refusal or unsupported hook in the run or the load. `false` when absent.
   */
  comparable?: boolean
  /**
   * A pattern hit must also carry no diagnostic anywhere in its run, no run fact, and no term-level
   * `\and` in the matched state: necessary for kink's query to confirm it, not sufficient. `false`
   * when absent.
   */
  'query-confirmable'?: boolean
}

export type FuzzPathMode = 'one-path' | 'all-paths'

export interface FuzzCaseOptions {
  paths: FuzzPathMode
  'max-depth': number | null
  'max-work': number | null
  'max-simplification-iterations': number
  'normal-end-pattern': string | null
  /**
   * Must stay `null`: WebAssembly has no clock to read a deadline from and no thread to stop a case
   * at it, so a limit throws. Bound cases with `max-work` or `max-depth`.
   */
  'safety-limit-ms': number | null
  backend: { 'smt-timeout-ms': number; 'smt-retry-limit': number }
  shrink: boolean
  /**
   * Findings of the definitions' critical-pair checks the data judgement reads as resolved (a
   * pair as joined, an equation as agreeing with its hook), each named as the report's
   * `definition-findings` name it (`FIRST,SECOND@POSITION`, `hook:EQUATION`,
   * `equation:EQUATION`, `precondition:...`); a `decided` finding is refused. Every verdict then
   * holds only under them. Absent: none.
   */
  'assume-joined'?: string[]
  /**
   * The stop every request carries: each path ends before a step of a rule of `before`, or after
   * one of `after` (by label or `UNIQUE_ID`), that is its state's one successor, at the `count`th
   * such step; a leaf there is a natural end. A run that steps by such a rule beside another
   * successor passes the stop, and its case is unjudged (`passed-stop`). Absent: none (report
   * version 11).
   */
  stop?: { before?: string[]; after?: string[]; count: number }
}

export type FuzzProposerKind = 'blind' | 'dictionary' | 'climb' | 'corpus' | 'solve'

export interface FuzzProposers {
  'anchors-first': boolean
  explicit: Record<string, FuzzValue>[]
  /**
   * A weight of 0 disables a proposer; a positive weight for a proposer this build does not provide
   * throws, and `solve` always does here: this build links no solver.
   */
  weights: Partial<Record<FuzzProposerKind, number>>
}

export interface FuzzGenerationBounds {
  'int-bits': number
  length: number
  depth: number
}

export type FuzzBudget = { cases: string } | { work: string }

export type FuzzOutcomeClass =
  | 'hit'
  | 'miss'
  | 'stuck'
  | 'reached-unfinished'
  | 'depth-bound'
  | 'work-bound'
  | 'timeout'
  | 'undefined'
  | 'unsupported'
  | 'rejected'
  | 'baseline-incomplete'

export type FuzzDefinitionRole = 'baseline' | 'mutant'

export interface FuzzDefinitionIdentity {
  role: FuzzDefinitionRole
  'main-module': string
  'syntax-module': string
  'execution-digest': string
  route: 'source-execution' | 'from-definition'
  'frontend-digest': string
  'execution-definition-digest': string
  'syntax-definition-digest': string
  'initial-configuration-digest': string | null
  'execution-rewrite-order-digest': string | null
}

export interface FuzzReportIdentity {
  'engine-version': number
  'k-rust-revision': string
  /**
   * The k-rust-fuzz build that classified, judged and reported (its version and a digest of its
   * sources and krs-unparse's), which the k-rust revision does not cover (report version 10).
   */
  'fuzz-revision': string
  definitions: FuzzDefinitionIdentity[]
  'program-digest': string
  'overlay-digest': string
  'target-digest': string
  /** For a rule target: the rule its reference resolved to. */
  'target-rule'?: { id: string; name: FuzzRuleName }
  options: FuzzCaseOptions
  /**
   * How each kind of run the campaign makes reports its paths (report version 9): `cases`, the
   * program's run of every path that judges comparability (rule and pattern targets) and the run
   * an `at: any-state` pattern is judged on. Absent only from an older report read back.
   */
  'execution-modality'?: FuzzExecutionModality
  proposers: FuzzProposers
  bounds: FuzzGenerationBounds
  caps: {
    'int-bits': number
    length: number
    depth: number
    enumeration: number
    'value-size': number
  }
  'rejection-cap': string
  seed: string
  budget: FuzzBudget
  'thread-stack-size': string | null
  solver: 'z3' | 'none'
  /**
   * Whether the k-rust-fuzz build has debug assertions, whose panics a release build does not
   * raise, so the profile decides which crashes a report holds (report version 10).
   */
  'debug-assertions': boolean
  /**
   * The parser's diagnostic work limit (`KRUST_PARSE_DIAGNOSTIC_WORK`; `unlimited`, or the floor
   * in chart steps as a decimal string), which changes the text of parse diagnostics a warning
   * may quote (report version 10).
   */
  'parse-diagnostic-work': string
  /** The dictionary proposer's fixed parameters; present exactly when its weight is positive. */
  dictionary?: FuzzDictionaryParameters
  /** The climb's fixed parameters; present exactly when its weight is positive. */
  climb?: FuzzClimbParameters
  /** The corpus proposer's fixed parameters; present exactly when its weight is positive. */
  corpus?: FuzzCorpusParameters
  /**
   * The solve proposer's fixed parameters; present exactly when its weight is positive (never in
   * the WebAssembly package, which refuses that weight).
   */
  solve?: FuzzSolveParameters
  /**
   * The holes generated under narrower constraints than they declare, because the program's
   * syntax cannot hold the values left out at the hole (an `Int` literal position that reads no
   * negative integer back); absent when no hole was narrowed.
   */
  'effective-constraints'?: FuzzEffectiveConstraints[]
  /** The identity of the client's witness filter the campaign ran with; absent without one. */
  filter?: string
}

/**
 * How a run reports its paths: one leaf per path (`path-set`), or one leaf per distinct
 * configuration of a depth, converging paths merged (`state-set`).
 */
export type FuzzResultModality = 'path-set' | 'state-set'

/** The result modality of each kind of run a campaign makes (`identity.execution-modality`). */
export interface FuzzExecutionModality {
  cases: FuzzResultModality
  'every-path'?: FuzzResultModality
  'any-state'?: FuzzResultModality
}

/** A hole whose generation constraints are narrower than its declared ones. */
export interface FuzzEffectiveConstraints {
  hole: string
  declared: FuzzConstraints
  effective: FuzzConstraints
  /** No probed negative integer, written at the hole, read back as itself. */
  reason: 'negative-not-read-back'
  /** The definition whose grammar refused every probe. */
  side: FuzzDefinitionRole
  /** Every probe, in the order tried; each was refused. */
  probes: FuzzNarrowingProbe[]
}

/** One refused probe of a narrowed hole. */
export interface FuzzNarrowingProbe {
  /** The value written at the hole, as K text (`-1`). */
  value: string
  outcome: 'reads-as' | 'does-not-parse'
  /** For `reads-as`: the term the position held instead, as K text (or KORE without one). */
  'reads-as'?: string
  /** For `reads-as`: the K label of that term's head symbol, when it is an application. */
  head?: string
}

/** Probabilities are `[numerator, denominator]`. */
export interface FuzzDictionaryParameters {
  radius: number
  'draw-probability': [number, number]
  expansion: number
  'distance-weight-base': number
  'exact-probability': [number, number]
}

/** Probabilities and shares are `[numerator, denominator]`. */
export interface FuzzClimbParameters {
  'budget-share': [number, number]
  'initial-exponent': number
  'jump-probability': [number, number]
  'keep-direction-probability': [number, number]
  'second-hole-probability': [number, number]
  'read-probability': [number, number]
  'accept-equal': boolean
  'max-attempts': number
  /** `target-and-keyed-predecessors` for a rule target, `none` for an observer target. */
  'condition-rules': string
  'condition-limit': number
  'condition-value-size': number
  /** A proposal from a best case with a pool of run-time literals is a change from it. */
  'runtime-probability': [number, number]
  'max-comparisons': number
  /** `dictionary-guard-rules` for a rule target, `none` for an observer target. */
  'runtime-condition-rules': string
  /** The rule-graph radius of `dictionary-guard-rules`. */
  'runtime-guard-radius': number
}

/** Probabilities and shares are `[numerator, denominator]`. */
export interface FuzzCorpusParameters {
  'budget-share': [number, number]
  'newest-probability': [number, number]
  'second-mutation-probability': [number, number]
  /** Harvested literal, fresh draw, nudge, splice. */
  'source-weights': [number, number, number, number]
  /** Replace, insert, delete, keep a prefix, append, cross over. */
  'collection-weights': [number, number, number, number, number, number]
  'nudge-exponents': number
  'max-entries': number
  'max-attempts': number
  /** A rule's applied counts are exact below it; from it on, one bucket per power of two. */
  'count-exact-below': number
  /** The harvest its literals come from (its draw probability does not apply). */
  harvest: FuzzDictionaryParameters
  /** A proposal from a kept case with a pool of run-time literals is a change from it. */
  'runtime-probability': [number, number]
  /** The proposal after its own missed case with a pool is a change of that case. */
  'follow-probability': [number, number]
  'follow-depth': number
  'max-comparisons': number
  /** `dictionary-guard-rules` for a rule target, `none` for another target. */
  'runtime-condition-rules': string
}

/** The solve proposer's fixed parameters; its share is `[numerator, denominator]`. */
export interface FuzzSolveParameters {
  'budget-share': [number, number]
  'stall-cases': number
  'work-factor': number
  'work-slack': number
  'max-model-queries': number
  'run-resource-units': number
  'run-retries': number
  'model-resource-units': number
  'model-retries': number
  /** The Z3 library whose search counts the resource units. */
  'z3-version': string
  'pending-limit': number
  'futile-limit': number
  'symbolic-sorts': string[]
  'condition-rules': string
  'chain-radius': number
}

/** What the solve proposer's symbolic runs gave. */
export interface FuzzSolveTotals {
  attempts: number
  candidates: number
  'no-path': number
  unsatisfiable: number
  unknown: number
  inadmissible: number
  failed: number
  /** The work of its runs and model queries, included in `totals.work`. */
  work: number
  'outside-determinism': number
  'first-failure'?: string
  /** Failed runs whose query panicked (a k-rust defect, no finding: no concrete input); absent when 0. */
  panicked?: number
}

export interface FuzzHoleValue {
  name: string
  location: FuzzHoleLocation
  'k-text'?: string
  kore: string
  value: FuzzValue
}

export interface FuzzWitnessCase {
  holes: FuzzHoleValue[]
  /** The instantiated program text; absent for a KORE template or without a program. */
  program?: string
  /**
   * The instantiated configuration-variable bindings by name (report version 7); absent for a KORE
   * template or a program without bindings.
   */
  'config-vars'?: Record<string, string>
  class: FuzzOutcomeClass
  sides: {
    role: FuzzDefinitionRole
    'initial-configuration': string
    'final-configurations': string[]
    /** The halt of each final configuration, in order (`trivial`: an undefined step, no end). */
    halts?: Array<ExecutionLeaf['reason']>
    /** Per final configuration, the rule of a `trivial` leaf's undefined step, else null; absent when none names one. */
    'undefined-rules'?: Array<string | null>
    /** The work of the side's run (the states it visited). */
    work?: number
  }[]
  /**
   * `step`: for an observer target, the step of the leaf's path at which the observer hit; for a
   * pattern `at: any-state`, the depth of the reaching configuration (0: the initial
   * configuration), which may exceed every leaf's. `configuration`: for a pattern `at: any-state`,
   * that configuration as KORE text (not among `final-configurations`); such a witness names no
   * `leaf` and no `steps`.
   */
  reaching: { role: FuzzDefinitionRole; leaf?: number; step?: number; configuration?: string }
  kill?: 'added-end' | 'removed-end'
  steps?: number
  /** For a rule or pattern witness: whether the program's run of every path is comparable. */
  comparable?: {
    holds: boolean
    reasons: FuzzComparableCondition[]
    /** Per failed condition whose facts rest on a hook, the hooks the judged run names; absent when empty. */
    hooks?: Partial<Record<FuzzComparableCondition, FuzzReasonHooks>>
  }
}

/**
 * The hooks behind one unjudged reason or failed comparable condition: sorted by hook and class,
 * at most 8, with `omitted` counting the rest. `class` names the implementation-chosen value a hook
 * read (`order`, `item`, ...); it is absent for a hook k-rust left unevaluated.
 */
export interface FuzzReasonHooks {
  hooks: { hook: string; class?: string }[]
  omitted?: number
  /** In the totals: how many of the reason's cases named a hook; absent in `comparable.hooks`. */
  cases?: number
}

export interface FuzzWitness {
  label: 'hit' | 'property-failure'
  first: FuzzWitnessCase
  shrunk: FuzzWitnessCase | null
  'clean-leaf-facts': string[]
  'krun-command': string | null
  /** Differential witnesses: the krun line on the mutant (`<mutant-dir>`). */
  'mutant-krun-command'?: string
  /** For a witness the client's witness filter repaired: the refused hit it started from. */
  'repaired-from'?: { case: number; holes: FuzzCrashHole[]; cause: string }
}

/** The bounded statement of a campaign without a witness; never a claim that none exists. */
export interface FuzzNoWitness {
  statement: string
  'path-mode': FuzzPathMode
}

export type FuzzCampaignOutcome =
  | { status: 'witness-found'; witness: FuzzWitness }
  | { status: 'no-witness-found'; 'no-witness': FuzzNoWitness }
  | { status: 'equivalent' }
  | { status: 'not-comparable'; sides: ('baseline' | 'mutant')[]; statement: string }
  | { status: 'rejected-out'; 'no-witness': FuzzNoWitness }
  | { status: 'cancelled'; 'no-witness': FuzzNoWitness }
  | {
      status: 'aborted'
      kind: FuzzAbortKind
      reason: string
      /** For `client-panic` (the observer or witness filter) and `client-defect`: the case, its hole values, and the panic. */
      case?: number
      holes?: FuzzCrashHole[]
      panic?: FuzzPanicRecord
      'no-witness': FuzzNoWitness
    }

/** Why a campaign aborted (report version 8). */
export type FuzzAbortKind =
  | 'solver-prelude-inconsistent'
  | 'solver-prelude-malformed'
  | 'solver-prelude-unknown'
  | 'solver-init'
  | 'client-panic'
  | 'rebuild-failed'
  | 'client-defect'

/** What a panic left: its message and, when the campaign's hook saw it, its `file:line:column`. */
export interface FuzzPanicRecord {
  message: string
  location?: string
}

/** A hole and its value in a crash finding. */
export interface FuzzCrashHole {
  name: string
  value: FuzzValue
}

/** The identity of a crash; crashes with equal signatures count as one finding. */
export interface FuzzCrashSignature {
  kind: 'panic' | 'internal-error' | 'internal-halt'
  side: 'baseline' | 'mutant' | 'engine'
  stage: 'execute' | 'judge' | 'engine'
  /**
   * `location`: the panic's location from its crate's `src`; `message`: the message's class;
   * `cause`: an internal halt's structured cause, as `<cause kind>:<hook or symbol>`.
   */
  'site-kind': 'location' | 'message' | 'cause'
  site: string
}

/**
 * The first case of one crash signature: a panic or internal error of k-rust or k-rust-fuzz during
 * a case, a k-rust defect (the definition may have triggered it, but k-rust should have rejected or
 * reported it), or a leaf whose halt's cause is one (`internal-halt`: of k-rust, or of the
 * definition's hook declaration). The case keeps its class (`unsupported`, or
 * `baseline-incomplete`) with the reason `panic`, `internal-error` or `internal-halt` (k-rust-fuzz
 * README, "Crash findings").
 */
export interface FuzzCrashFinding {
  signature: FuzzCrashSignature
  phase: 'case' | 'confirmation' | 'shrink' | 'comparability' | 'repair'
  /** At most 1 KiB. */
  message: string
  case: number
  holes: FuzzCrashHole[]
  /** The values the crash shrank to under the same signature, when shrinking moved them. */
  'shrunk-holes'?: FuzzCrashHole[]
  /** Cases of the campaign with this signature. */
  count: number
  /** Whether a re-run on a fresh backend crashed alike; absent when the clock stopped the run. */
  reproduced?: boolean
  'shrunk-reproduced'?: boolean
  /** Never known to repeat: `outside` (the clock, or no reproduction) or `unknown`. */
  determinism: 'outside' | 'unknown'
  clock: boolean
  'debug-assertions': boolean
  'krun-command'?: string
  program?: string
  'config-vars'?: Record<string, string>
}

export type FuzzRejectionReason =
  | 'generation'
  | 'constraint'
  | 'print'
  | 'assembly'
  | 'round-trip'
  | 'backend-refused'

/**
 * Why a case could not be judged (`unsupported` or `baseline-incomplete`); a case is counted
 * once, under the first of its reasons in this order.
 */
export type FuzzUnjudgedReason =
  | 'panic'
  | 'internal-error'
  | 'internal-halt'
  | 'mutant-refused-state'
  | 'too-deep'
  | 'stack-mapping-refused'
  | 'stack-exhausted'
  | 'passed-stop'
  | 'clock'
  | 'cancelled'
  | 'work-bound'
  | 'depth-bound'
  | 'halt-indeterminate'
  | 'halt-unsupported-hook'
  | 'halt-iteration-limit'
  | 'halt-smt'
  | 'halt-unsupported-construct'
  | 'halt-open-point'
  | 'halt-vacuous'
  | 'halt-unexpected'
  | 'not-ceil-free'
  | 'undecided-state'
  | 'internalization-failed'
  | 'implementation-chosen-value'
  | 'contradicted-claim'
  | 'iteration-exhaustion'
  | 'simplification-failure'
  | 'undecided-match'
  | 'stack-stops'
  | 'smt-unknowns'
  | 'allowance-refusal'
  | 'unsupported-hook'
  | 'run-fact-off-leaves'
  | 'fired-off-trace'
  | 'any-state-unattributed'
  | 'reached-undefined-step'
  | 'reached-cut-path'
  | 'reached-end-not-data'
  | 'natural-end-undecided'
  | 'unobservable'
  | 'kill-without-evidence'
  | 'definition-not-confluent'
  | 'end-names-undeclared-symbol'
  | 'mutant-end-not-data'
  | 'baseline-end-not-data'
  | 'unconfirmed'
  | 'engine-defect'
  | 'client-refused'
  | `end-not-comparable:${FuzzComparableCondition}`
  | `query-not-confirmable:${FuzzComparableCondition}`

/** A condition kink's comparability or query hit rests on that a run fails, in report order. */
export type FuzzComparableCondition =
  | 'run-failed'
  | 'crash'
  | 'clock'
  | 'work-bound'
  | 'depth-bound'
  | 'halt'
  | 'passed-stop'
  | 'undecided-state'
  | 'not-ceil-free'
  | 'internalization-failed'
  | 'term-conjunction'
  | 'undefined-initial-instances'
  | 'simplification-budget-exhausted'
  | 'rule-condition-unsimplified'
  | 'rule-condition-failed'
  | 'undecided-condition'
  | 'undecided-predicate'
  | 'unsupported-hook-unevaluated'
  | 'end-not-data'
  | 'smt-unknowns'
  | 'stack-stops'
  | 'implementation-chosen-value'
  | 'contradicted-claim'
  | 'run-fact-off-leaves'
  | 'allowance-refusal'
  | 'unsupported-hook'

/** Which normal end a definition's classes rest on. */
export type FuzzNormalEndKind = 'single-k' | 'every-k' | 'pattern'

/** Where a catalog entry is written: its source file and the lines it spans. */
export interface FuzzRuleLocation {
  source: string
  /** The shortest path suffix that names this file alone: `reference:line` names the rule. */
  reference: string
  line: number
  'end-line': number
}

/** A rule's names besides its unique id (`totals.coverage.names`). */
export interface FuzzRuleName {
  kind: 'rewrite' | 'function-equation' | 'simplification' | 'definedness'
  label: string | null
  locations: FuzzRuleLocation[]
}

/** `totals.best-score`: lexicographic, the level first, smaller nearer the target. */
export interface FuzzBestScore {
  'scored-cases': number
  /** Absent when no case was scored. */
  best?: {
    case: number
    /** Rule-graph distance to the target; absent when no rule-graph path reaches it. */
    level?: number
    /** Exact fraction `N/D`; absent when no guard instance gave a distance. */
    'guard-distance'?: string
  }
}

export interface FuzzTotals {
  cases: number
  work: number
  classes: Partial<Record<FuzzOutcomeClass, number>>
  'rejection-rate-permille': number
  rejections: Partial<Record<FuzzRejectionReason, number>>
  /** `unsupported` cases per reason; the counts sum to `classes.unsupported`. */
  'unsupported-reasons': Partial<Record<FuzzUnjudgedReason, number>>
  /** `baseline-incomplete` cases per reason; the counts sum to `classes['baseline-incomplete']`. */
  'baseline-incomplete-reasons': Partial<Record<FuzzUnjudgedReason, number>>
  /** Per `unsupported` reason whose facts rest on a hook, the hooks its cases named; absent when empty. */
  'unsupported-hooks'?: Partial<Record<FuzzUnjudgedReason, FuzzReasonHooks>>
  /** Per `baseline-incomplete` reason whose facts rest on a hook, the hooks its cases named; absent when empty. */
  'baseline-incomplete-hooks'?: Partial<Record<FuzzUnjudgedReason, FuzzReasonHooks>>
  /** Rule ids reached, and the names of each: kind, label and source locations. */
  coverage: {
    applied: string[]
    matched: string[]
    names: Record<string, FuzzRuleName>
  }
  'target-blocked': number
  /** Pattern targets only: clean end leaves that matched the pattern's configuration without its `requires`; 0 warns of a vacuous pattern when some case's ends were judged. */
  'pattern-body-matches'?: number
  /** Pattern targets only: cases with an end clean enough to be judged against the pattern; present exactly when `pattern-body-matches` is. */
  'pattern-body-judged'?: number
  /** The best score of the scored `miss` cases; null when no proposer scores (climb, solve). */
  'best-score': FuzzBestScore | null
  /**
   * Cases a clock, a solver `unknown`, a stop for lack of stack or an allowance refusal decided,
   * outside the determinism contract: a re-run with the same inputs may differ from the first of
   * them on.
   */
  'outside-determinism': number
  /** The first case outside the determinism contract, counted from 0; absent when none (report version 10). */
  'first-outside-determinism'?: number
  unconfirmed: number
  'case-sequence-digest': string
  /** The solve proposer's runs; present exactly when its weight is positive. */
  solve?: FuzzSolveTotals
  /** The work of the runs that examined crashes (charged to no budget, not in `work`); absent when 0. */
  'crash-work'?: number
  /** What the client's witness filter refused and what its repairs cost; absent when it refused nothing. */
  filter?: {
    /** Refused hits per cause (each `unsupported`, `client-refused`). */
    refused?: Record<string, number>
    'refused-shrink-candidates'?: number
    repairs?: number
    'repairs-skipped'?: number
    'repair-candidates'?: number
    /** Included in `work`. */
    'repair-work'?: number
  }
  /**
   * The holes' finite domain, present exactly when every hole has finitely many values and at
   * most 4096 assignments; `exhausted` when every assignment ran (report version 10).
   */
  domain?: { assignments: number; tried: number; exhausted: boolean }
  /**
   * Differential `work-bound` cases that stopped the mutant where the baseline reached all its
   * ends, and the most work the baseline spent in one; absent when none (report version 10).
   */
  diverging?: { cases: number; 'baseline-work': number }
  /** The last case (from 0) that added a rule to `coverage`; absent when none (report version 10). */
  'coverage-last-grew'?: number
}

/**
 * The first case of the class `stuck` or `undefined` of the semantics under test (a differential
 * campaign's baseline), kept as information, not as a failure (k-rust-fuzz README, "Incidental
 * findings").
 */
export interface FuzzIncidentalCase {
  /** The case's number, counted from 0. */
  case: number
  holes: FuzzHoleValue[]
  /** How many leaves the run has; the finding's leaf is one path's outcome among them. */
  leaves: number
  leaf: number
  /** The leaf's depth; an undefined step is the step after it. */
  steps: number
  /** The first item of each `<k>` cell that holds one, in order, as K text. */
  'k-heads'?: string[]
  /** The leaf's configuration, as KORE text. */
  configuration: string
  /** Re-runs the semantics under test (a differential campaign's baseline, on all paths). */
  'krun-command': string | null
  /**
   * `true` when the run is a differential campaign's baseline run, on all paths and classed
   * alone, so its class need not be the case's; absent otherwise.
   */
  'baseline-run'?: boolean
}

/** A campaign's report: schema `krust-fuzz-report`, version 11 (docs/compatibility.md). */
export interface FuzzReport {
  schema: 'krust-fuzz-report'
  version: number
  identity: FuzzReportIdentity
  outcome: FuzzCampaignOutcome
  totals: FuzzTotals
  /** Which normal end each definition's classes rest on; absent when no case ran. */
  'normal-end'?: { baseline: FuzzNormalEndKind; mutant?: FuzzNormalEndKind }
  /** The first `stuck` and the first `undefined` case; absent when no case had either class. */
  incidental?: { stuck?: FuzzIncidentalCase; undefined?: FuzzIncidentalCase }
  /** The first case of each crash signature (at most 16); absent when no case crashed. */
  crashes?: FuzzCrashFinding[]
  /** Crashed cases of signatures beyond those kept; absent when 0. */
  'crashes-omitted'?: number
  /** The first refused hit of each cause the client's witness filter gave (at most 16). */
  'client-refusals'?: {
    cause: string
    detail: string
    remedy?: string
    case: number
    holes: FuzzCrashHole[]
    count: number
    repaired: boolean
  }[]
  'load-records': { kind: string; detail: string }[]
  /**
   * The readings of decided parameters of KCore's registry the counted cases' runs took (version
   * 18), sorted, each once; the outcome and counts hold under them. Absent when none.
   */
  readings?: { parameter: string; reading: string }[]
  'sort-overrides': { hole: string; sort: string; refusal: string }[]
  warnings: string[]
  /**
   * The findings of each definition's full critical-pair check, when the judgement reads data
   * ends and the check reports something; absent when there is none.
   */
  'definition-findings'?: FuzzDefinitionFinding[]
  'engine-defects': { case: number | null; description: string }[]
}

/**
 * One finding of a definition's full critical-pair check. `genuine`: at a ground instance both
 * equations apply and the input has two different results, two normal forms or a normal form
 * and an undefined value (`instance.stuck`), so k-rust's result for it depends on the order it
 * tries the equations; `decided`: an equation headed by a constructor or an injection,
 * or indexed at a collection or a bare variable, so the terms it describes are not distinct
 * normal forms, or one that leaves a right-hand-side variable unbound (a fact about the definition, which `assume-joined` refuses); `undecided`: not shown to join, which may be a limit of the check.
 */
export interface FuzzDefinitionFinding {
  side: 'baseline' | 'mutant'
  verdict: 'genuine' | 'undecided' | 'decided'
  kind: 'pair' | 'equation' | 'precondition'
  /** The name `assume-joined` takes for this finding. */
  name?: string
  equations: string[]
  position?: string
  reason: string
  overlap?: string
  reducts?: string[]
  conditions?: string
  instance?: {
    assignment: string[]
    overlap: string
    values: string[]
    /**
     * Per value, in order: `null` when built from data only, `'total'` for a normal form holding
     * an application of a declared total function that no equation rewrites, `'partial'` for an
     * undefined value holding such an application of a declared partial function.
     */
    stuck: ('total' | 'partial' | null)[]
  }
  assumed?: boolean
}

export interface FuzzCampaignResult {
  /** The report's canonical JSON: equal reports are equal strings. */
  json: string
  report: FuzzReport
}

/** A persistent portable backend. Check `capabilities.smt` before SMT-only operations. */
export class Backend {
  readonly #wasm: WasmBackendBinding

  constructor(wasm: WasmBackendBinding) {
    this.#wasm = wasm
  }

  get capabilities(): BackendCapabilities {
    return JSON.parse(this.#wasm.capabilities) as BackendCapabilities
  }

  ruleCatalog(moduleName?: string): CompiledRule[] {
    return JSON.parse(this.#wasm.ruleCatalog(moduleName)) as CompiledRule[]
  }

  execute(options: ExecuteOptions): ExecutionResult {
    return JSON.parse(this.#wasm.execute(JSON.stringify(options))) as ExecutionResult
  }

  executeObserved(
    options: ExecuteOptions,
    observation: ObservationOptions = {},
  ): ExecutionResult {
    return JSON.parse(
      this.#wasm.executeObserved(JSON.stringify({ request: options, rules: observation.rules })),
    ) as ExecutionResult
  }

  search(options: SearchOptions): SearchResult {
    return JSON.parse(this.#wasm.search(JSON.stringify(options))) as SearchResult
  }

  searchPaths(options: SearchOptions): PathSearchResult {
    return JSON.parse(this.#wasm.searchPaths(JSON.stringify(options))) as PathSearchResult
  }

  searchPattern(options: SearchPatternOptions): PatternSearchResult {
    return JSON.parse(this.#wasm.searchPattern(JSON.stringify(options))) as PatternSearchResult
  }

  searchPatternPaths(options: SearchPatternOptions): PathPatternSearchResult {
    return JSON.parse(
      this.#wasm.searchPatternPaths(JSON.stringify(options)),
    ) as PathPatternSearchResult
  }

  searchObserved(
    options: SearchOptions,
    observation: ObservationOptions = {},
  ): SearchResult {
    return JSON.parse(
      this.#wasm.searchObserved(JSON.stringify({ request: options, rules: observation.rules })),
    ) as SearchResult
  }

  searchPathsObserved(
    options: SearchOptions,
    observation: ObservationOptions = {},
  ): PathSearchResult {
    return JSON.parse(
      this.#wasm.searchPathsObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PathSearchResult
  }

  searchPatternObserved(
    options: SearchPatternOptions,
    observation: ObservationOptions = {},
  ): PatternSearchResult {
    return JSON.parse(
      this.#wasm.searchPatternObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PatternSearchResult
  }

  searchPatternPathsObserved(
    options: SearchPatternOptions,
    observation: ObservationOptions = {},
  ): PathPatternSearchResult {
    return JSON.parse(
      this.#wasm.searchPatternPathsObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PathPatternSearchResult
  }

  simplify(options: SimplifyOptions): SimplifyResult {
    return JSON.parse(this.#wasm.simplify(JSON.stringify(options))) as SimplifyResult
  }

  implies(options: ImplicationOptions): ImplicationResult {
    return JSON.parse(this.#wasm.implies(JSON.stringify(options))) as ImplicationResult
  }

  getModel(options: PatternOptions): ModelResult {
    return JSON.parse(this.#wasm.getModel(JSON.stringify(options))) as ModelResult
  }

  prove(options: ProveOptions = {}): ProofResult {
    return JSON.parse(this.#wasm.prove(JSON.stringify(options))) as ProofResult
  }

  addModule(module: string, options: { nameAsId?: boolean } = {}): string {
    return this.#wasm.addModule(module, options.nameAsId)
  }

  free(): void {
    this.#wasm.free()
  }
}

/**
 * A persistent portable frontend holding a compiled/loaded `ProgramGrammar`, cached program
 * parsers, and configuration variable metadata for repeated parsing and configuration assembly
 * (including typed KAST term inputs matching `ConfigurationAssembler::program_term` / `bind_term`).
 */
export class Frontend {
  readonly #wasm: WasmFrontendBinding

  constructor(wasm: WasmFrontendBinding) {
    this.#wasm = wasm
  }

  get mainModule(): string {
    return this.#wasm.mainModule
  }

  get syntaxModule(): string {
    return this.#wasm.syntaxModule
  }

  get configurationVariables(): Record<string, string> {
    return JSON.parse(this.#wasm.configurationVariables) as Record<string, string>
  }

  compiledDefinition(): CompiledDefinition | null {
    return JSON.parse(this.#wasm.compiledDefinition()) as CompiledDefinition | null
  }

  createBackend(options?: FrontendBackendOptions): Backend {
    return new Backend(
      this.#wasm.createBackend(options === undefined ? undefined : JSON.stringify(options)),
    )
  }

  parseProgram(options: FrontendParseProgramOptions): ParsedProgram {
    return JSON.parse(this.#wasm.parseProgram(JSON.stringify(options))) as ParsedProgram
  }

  assembleConfiguration(options: AssembleConfigurationOptions): AssembledConfiguration {
    return JSON.parse(
      this.#wasm.assembleConfiguration(JSON.stringify(options)),
    ) as AssembledConfiguration
  }

  unparse(options: FrontendUnparseOptions): UnparsedTerm {
    return JSON.parse(this.#wasm.unparse(JSON.stringify(options))) as UnparsedTerm
  }

  free(): void {
    this.#wasm.free()
  }
}

export type WasmInitInput = RequestInfo | URL | Response | BufferSource | WebAssembly.Module

let initialized = false

/** Initialize the WebAssembly module, fetching its packaged binary by default. */
export async function init(input?: WasmInitInput | Promise<WasmInitInput>): Promise<void> {
  if (input === undefined) {
    await initBindings()
  } else {
    await initBindings({ module_or_path: input })
  }
  initialized = true
}

export default init

/** Initialize from bytes or a compiled module in runtimes that load the binary themselves. */
export function initSync(module: BufferSource | WebAssembly.Module): void {
  initBindingsSync({ module })
  initialized = true
}

/** Create a persistent portable backend from compiled textual KORE. */
export function createBackend(options: CreateBackendOptions): Backend {
  assertInitialized()
  return new Backend(createBackendWasm(JSON.stringify(options)))
}

/** Compile an in-memory K definition and immediately create its persistent backend. */
export function compileBackend(options: CompileDefinitionOptions): Backend {
  assertInitialized()
  return new Backend(
    compileBackendWasm(
      JSON.stringify({
        ...options,
        sources: normalizeSources(options.sources),
      }),
    ),
  )
}

/** Compile an in-memory K definition once and return a persistent frontend handle. */
export function compileFrontend(options: CompileFrontendOptions): Frontend {
  assertInitialized()
  return new Frontend(
    compileFrontendWasm(
      JSON.stringify({
        ...options,
        sources: normalizeSources(options.sources),
      }),
    ),
  )
}

/** Construct a persistent frontend handle from precompiled frontend JSON without recompiling. */
export function createFrontendFromJson(options: CreateFrontendFromJsonOptions): Frontend {
  assertInitialized()
  return new Frontend(createFrontendFromJsonWasm(JSON.stringify(options)))
}

/** Parse a concrete K program with an in-memory definition and virtual source graph. */
export function parseProgram(options: ParseProgramOptions): ParsedProgram {
  assertInitialized()
  return JSON.parse(
    parseProgramWasm(
      JSON.stringify({
        ...options,
        sources: normalizeSources(options.sources),
      }),
    ),
  ) as ParsedProgram
}

/** Compile an in-memory K definition into backend-facing KORE artifacts. */
export function compileDefinition(options: CompileDefinitionOptions): CompiledDefinition {
  assertInitialized()
  return JSON.parse(
    compileDefinitionWasm(
      JSON.stringify({
        ...options,
        sources: normalizeSources(options.sources),
      }),
    ),
  ) as CompiledDefinition
}

/** Parse textual KAST and return both canonical text and typed KAST JSON v4. */
export function parseKast(source: string): SerializedKast {
  assertInitialized()
  return JSON.parse(parseKastWasm(source)) as SerializedKast
}

/**
 * Print typed KAST JSON v4 using k-rust's canonical textual printer.
 *
 * The text reads back through `parseKast` as the same term, up to sequence flattening and the
 * identification of a one-item sequence with its item.
 * Throws for a term textual KAST cannot spell: a variable with a sort, a variable name outside
 * `[_A-Z][A-Za-z0-9'_]*` (such as a set variable's `@X`), or an application of the empty label.
 */
export function printKast(kast: Kast): string {
  assertInitialized()
  return printKastWasm(JSON.stringify(kast))
}

/** Parse textual KORE and return both canonical text and typed KORE JSON v1. */
export function parseKore(source: string, width?: number): SerializedKore {
  assertInitialized()
  return JSON.parse(parseKoreWasm(source, width)) as SerializedKore
}

/** Print typed KORE JSON v1 using k-rust's width-aware printer. */
export function printKore(kore: Kore, width?: number): string {
  assertInitialized()
  return printKoreWasm(JSON.stringify(kore), width)
}

/** Parse and consistently pretty-print a complete textual KORE definition. */
export function formatKoreDefinition(source: string, width?: number): string {
  assertInitialized()
  return formatKoreDefinitionWasm(source, width)
}

/**
 * Run one `krust fuzz` campaign to its end: compile the definition (and a differential target's
 * mutant), craft hole values until the budget is spent or a witness is confirmed, and return the
 * report. The call is synchronous and holds the calling thread for the whole campaign; bound it
 * with `campaign.budget` and the case options, and run it in a worker when the main thread must
 * stay responsive. Every proposer runs except `solve`, on one thread and without a per-case
 * safety limit: a positive `solve` weight or a `safety-limit-ms` throws before anything is
 * compiled. A campaign that runs returns its report whatever its outcome; a malformed
 * specification, a definition that does not compile, and a campaign the library refuses throw.
 */
export function runFuzzCampaign(options: FuzzCampaignOptions): FuzzCampaignResult {
  assertInitialized()
  const { mutant, ...baseline } = options
  const json = runFuzzCampaignWasm(
    JSON.stringify({
      ...baseline,
      sources: normalizeSources(baseline.sources),
      mutant:
        mutant === undefined
          ? undefined
          : { ...mutant, sources: normalizeSources(mutant.sources) },
    }),
  )
  return { json, report: JSON.parse(json) as FuzzReport }
}

function assertInitialized(): void {
  if (!initialized) {
    throw new Error('k-rust WASM is not initialized; call init() or initSync() first')
  }
}

function normalizeSources(
  sources:
    | ParseProgramOptions['sources']
    | CompileDefinitionOptions['sources']
    | FuzzDefinitionOptions['sources'],
): readonly Source[] | undefined {
  if (sources === undefined || Array.isArray(sources)) return sources
  return Object.entries(sources).map(([name, text]) => ({ name, text }))
}
