import {
  appliedSymbolsNative,
  freeVariablesNative,
  kompileBoundaryNative,
  searchSolutionsNative,
  collectionHooksNative,
  compileBackendNative,
  compileDefinitionNative,
  controlExpectedEndNative,
  controlExpectedEndsNative,
  createBackendNative,
  decodeKoreLabelNative,
  endShapeViolationNative,
  entryExpectedEndsNative,
  entryRulingStatusNative,
  erratumSentencesNative,
  formatKoreDefinitionNative,
  hookPartsNative,
  kastApplyNative,
  kastFirstDifferenceNative,
  kastSequenceItemsNative,
  kastStringValueNative,
  kastTokenNative,
  kastTokensNative,
  koreDefinitionFromJsonNative,
  koreLexicalCensusNative,
  koreSectionsNative,
  koreSectionsOfTextNative,
  koreSentenceAttributeStringNative,
  koreSentenceLocationNative,
  koreSentencesEqualNative,
  krustNomodelTermNative,
  openRunnableDefinitionNative,
  orderConnectiveOperandsNative,
  parseKoreDefinitionNative,
  parseKastNative,
  parseKoreNative,
  parseKoreSentencesNative,
  parseProgramNative,
  printKastNative,
  printKoreNative,
  printKoreSentenceNative,
  renumberGeneratedVariablesNative,
  replaceKoreAttributesNative,
  runFuzzCampaignNative,
  wrapRewriteSidesNative,
  nameLeftSideTopsNative,
  terminateEquationArgumentsNative,
  bindMembershipVariablesNative,
  dropUnappliedAliasesNative,
  addHasDomainValuesNative,
  addKPreludeNative,
  markFreeConstructorsNative,
  kompileShapeNative,
  statedFactAxiomsNative,
  normalizeLlvmEndNative,
  normalizeLlvmEndKoreSpellingNative,
  koreKFloatTextNative,
  buildIdentityNative,
  sourceDigestOfNative,
  type NativeBackend,
  type NativeDiagnostic,
  type NativeCompileDefinitionOptions,
  type NativeFuzzDefinition,
  type NativeKoreDefinition,
  type NativeRunnableDefinition,
  type NativeParseProgramOptions,
} from '../native.js'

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
  /** Load k-rust's embedded standard prelude. Defaults to true. */
  includePrelude?: boolean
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
  /** Load k-rust's embedded standard prelude. Defaults to true. */
  includePrelude?: boolean
  /** Pretty-printer line width. Defaults to 100. */
  koreWidth?: number
}

export interface Diagnostic extends NativeDiagnostic {
  severity: 'error' | 'warning'
  inputAddresses: InputAddress[]
}

export interface InputAddress {
  input: 'structured' | 'compile'
  module: string
  index: number
}

export interface ParsedProgram {
  text: string
  kast: Kast
  diagnostics: Diagnostic[]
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

/**
 * A KORE definition as KORE definition JSON v1, which is lossless: written from a definition and
 * read back, it is that definition. Every pattern and sort in it is KORE JSON v1, and an attribute
 * is the pattern KORE writes for it (`hook{}("INT.add")` is an `App` named `hook`).
 */
export interface KoreDefinitionDocument {
  format: 'KORE-DEFINITION'
  version: 1
  definition: KoreDefinitionJson
}

export interface KoreDefinitionJson {
  attributes: KorePattern[]
  modules: KoreModuleJson[]
}

export interface KoreModuleJson {
  name: string
  attributes: KorePattern[]
  sentences: KoreSentence[]
}

export type KoreSentence =
  | { tag: 'Import'; module: string; attributes: KorePattern[] }
  | { tag: 'Sort'; hooked: boolean; name: string; parameters: string[]; attributes: KorePattern[] }
  | {
      tag: 'Symbol'
      hooked: boolean
      name: string
      sortParameters: KoreSort[]
      argumentSorts: KoreSort[]
      resultSort: KoreSort
      attributes: KorePattern[]
    }
  | {
      tag: 'Alias'
      name: string
      sortParameters: KoreSort[]
      argumentSorts: KoreSort[]
      resultSort: KoreSort
      left: KorePattern
      right: KorePattern
      attributes: KorePattern[]
    }
  | { tag: 'Axiom' | 'Claim'; parameters: string[]; pattern: KorePattern; attributes: KorePattern[] }

export type KoreSentenceKind = KoreSentence['tag']

/** The sentences `KoreDefinition.sentences` selects: each given condition must hold. */
export interface KoreSentenceFilter {
  kind?: KoreSentenceKind
  module?: string
  /** The sentence has an attribute of this KORE name (`hook`, `label`, `cell`, ...). */
  attribute?: string
  /** The sentence's `hook` attribute is this string. */
  hook?: string
  /** The sentence's `label` attribute is this string. */
  label?: string
  /**
   * The sentence's `label` attribute is this string qualified by the name of one of the
   * definition's modules, `<M>.<labelUnqualified>`, as kompile writes a rule's label. The part
   * after `<M>.` must be exactly this string: `t13` selects no `M.t13-rest`, and `b` no `M.a.b`
   * (unless `M.a` is a module's name). A label written with no module qualifier is `label`'s,
   * not this condition's, so the two select disjoint sentences.
   */
  labelUnqualified?: string
  /**
   * A symbol declaration (no sentence of another kind) this name names: its KORE symbol name
   * (`LblticketClaim`), its `symbol'Kywd'` attribute's string (K's `symbol` attribute, the K
   * label kompile writes there), or the K label its KORE name decodes to (`decodeKoreLabel`).
   */
  name?: string
}

/** A sentence a query answers, with the module that holds it and its index there. */
export interface LocatedKoreSentence {
  module: string
  index: number
  sentence: KoreSentence
  /** The `hook` attribute's string, where written. */
  hook?: string
  /** The `label` attribute's string, where written. */
  label?: string
  /**
   * Where the sentence was written in the K source it was compiled from, from its `Source` and
   * `Location` attributes (`koreSentenceLocation`); absent where the `Location` attribute is
   * absent or written otherwise than kompile writes it. Not to be confused with `span`, the lines
   * of the KORE text.
   */
  location?: KoreSourceLocation
  /**
   * The lines the sentence is written on, numbered from 1, from its first token to its last
   * (comments and blank lines around it excluded). Lines of the exact text given to
   * `KoreDefinition.parse`, not of `print()`'s output; absent for a definition read by `fromJson`.
   */
  span?: KoreSentenceSpan
}

/**
 * A K source span, as a sentence's `Location(<startLine>,<startColumn>,<endLine>,<endColumn>)`
 * attribute writes it (its four numbers exactly as written, lines and columns numbered from 1), with the
 * file its `Source(<path>)` attribute names, or `null` where that attribute is absent or written
 * otherwise.
 */
export interface KoreSourceLocation {
  source: string | null
  startLine: number
  startColumn: number
  endLine: number
  endColumn: number
}

/** The first and last line, numbered from 1, a sentence is written on; a line ends after each `\n`. */
export interface KoreSentenceSpan {
  startLine: number
  endLine: number
}

/**
 * Where a KORE text breaks a condition of kore-syntax.md's validity (`KoreDefinition.validity`).
 * `entry` is the full id of the catalogue entry that rules such a text (kk:t412 and kk:t414 to
 * kk:t419; kk:t492 and kk:t807 for a string literal that writes a character at or above U+0080,
 * or a C0 control character or DEL, as itself); `sentence` is absent for a module declared twice;
 * `span` is present for a definition
 * read from text. The first violation is chosen by entry rank, then no-meaning before definite,
 * then text order.
 */
export interface KoreViolation {
  condition: string
  citation: string
  entry: string
  /** Whether a text breaking only this condition has a definite theory (else no meaning). */
  definite: boolean
  module: string
  modulePosition: number
  sentence?: number
  message: string
  span?: KoreSentenceSpan
}

/** A symbol declared with the `cell` attribute; `cellName` and `topcell` only where written. */
export interface KoreCell {
  module: string
  index: number
  sentence: KoreSentence
  topcell: boolean
  cellName?: string
}

/** A symbol a query names, with its signature. */
export interface KoreSymbolSignature {
  module: string
  index: number
  name: string
  argumentSorts: KoreSort[]
  resultSort: KoreSort
  /** For a cell symbol, its `cellName` attribute's string, where written. */
  cellName?: string
}

/**
 * A sort declared with a collection hook (`LIST.List`, `MAP.Map`, `RANGEMAP.RangeMap`,
 * `SET.Set`). Each role's symbols are those the sort's `concat`, `unit` and `element` attributes
 * name and those of the sort whose `hook` is the role's; `cellSymbols` are the `cell` symbols
 * whose sort an element symbol takes. Lists are empty where the text writes no such fact.
 */
export interface KoreCollection {
  module: string
  index: number
  sentence: KoreSentence
  sort: string
  hook: string
  concat: KoreSymbolSignature[]
  unit: KoreSymbolSignature[]
  element: KoreSymbolSignature[]
  cellSymbols: KoreSymbolSignature[]
  /** At a sort hooked `SET.Set` or `MAP.Map`, the parts of kk:t405-hook-attribute's reader test of a cell collection's sort; `null` at the others. */
  cellCollection: KoreCellCollection | null
}

/**
 * The parts of kk:t405-hook-attribute [ruling.kore] (5)'s reader test, as the written text holds
 * them: (a) the `cell` symbols whose one argument sort is the sort, the symbol the sort's `element`
 * attribute names, and (b) the `cell` symbols at whose result sort `C` the element is declared,
 * at `(C)` for a Set and at `(K, C)` for a Map. `passes` is the test's answer.
 */
export interface KoreCellCollection {
  passes: boolean
  collectionCells: KoreSymbolSignature[]
  element: KoreSymbolSignature | null
  /** For a Map, `keyCell` says whether the instance cell's first argument sort is the element's key sort `K`. */
  instances: (KoreSymbolSignature & { keyCell?: boolean })[]
}

/** A collection sort's hook and its roles' hooks (`domains.md`). */
export interface CollectionHooks {
  sort: string
  concat: string
  unit: string
  element: string
}

/** A place in a KAST term: one child step per level, as `Term::children` steps them (annotations are not nodes). */
export type KastPath = number[]

/** A subterm of a KAST term and the path that leads to it. */
export interface LocatedKast {
  path: KastPath
  term: Kast
}

/** A token of a KAST term, with its path and its sort as KAST text. */
export interface KastToken {
  path: KastPath
  token: string
  sort: string
}

/** A cell of a KAST term: its name, as its declaration's syntax `<name> ... </name>` gives it. */
export interface KastCell extends LocatedKast {
  name: string
}

/** A KAST term converted from KORE, with its text where textual KAST can spell it. */
export interface ConvertedKast {
  text: string | null
  kast: Kast
}

/** Options of a program read against a runnable definition. */
export interface RunnableProgramOptions {
  /** The sort to parse at, as KAST text. */
  sort: string
  /** The source name diagnostics and locations use; `<program>` by default. */
  sourceName?: string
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

export interface CreateBackendOptions {
  definitionKore: string
  moduleName: string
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

export type ExecutionStrategy = 'all' | 'any'

/**
 * How a run, search or proof reads the parameters of KCore's registry:
 * 'default' (when absent) steps on a decided parameter's default or policy pick and lists it in
 * the `readings` of every state or leaf whose path took it; 'strict' stops at such a step,
 * taking no reading of it (an 'open-point' cause). A run stops so at an undecided parameter in
 * both modes. Conformance gates and reference differentials ask for 'strict'.
 */
export type ReadingMode = 'default' | 'strict'

/** A reading of an open parameter a step of a path took in default mode: the parameter's registry name and one of its catalogue entry's readings. */
export interface ParameterReading {
  parameter: string
  reading: string
}

/**
 * A value krust picks for itself at a registry row whose choice gives `rest` (`unspecified`
 * included): `row` the row's registry name, `pick` the pick's name. A result's `readings` list
 * a pick as any other reading; its `picks` tell it from a decided reading of the same name at
 * another row (`unspecified` at float-to-int-non-finite is a pick; a reading of that name at a
 * row whose choice admits it would be a decided reading).
 */
export interface KrustPick {
  row: string
  pick: string
}

export interface ExecuteOptions {
  state: Kore
  moduleName?: string
  maxDepth?: number
  maxBreadth?: number
  maxSimplificationIterations?: number
  strategy?: ExecutionStrategy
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
   * from `KoreDefinition.kompiledStart` carries krust's choice, so a run of it passes that
   * start's `readings` here unchanged; a state the caller wrote whole is the caller's choice,
   * and krust takes no reading of it, so absent means krust took none. A default-mode run
   * records each on every path; a strict run stops at the start, at `open(<parameter>)`. A pair
   * naming no reading of a registry parameter is refused before the run.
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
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
   * states them: a state from `KoreDefinition.kompiledStart` passes that start's `readings`.
   * Every search reads it, a pattern search included.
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
}

/** The answer of `simplify`: the simplified pattern, and the readings of open parameters the simplification took (outside every reading scope, or in the request's `readingMode`), the conditions the pattern rests on. */
export interface SimplifyResult {
  state: Kore
  /** Every reading of an open parameter the simplification took; absent when none. */
  readings?: ParameterReading[]
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
}

export interface PathSearchResult {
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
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

/** A sentence of the text's own that krust decides false of every model. */
export interface TextFalseSentence {
  /** The form the sentence was found in (`existence-no-value`, `hook-not-joined`, ...). */
  form: string
  /** The catalogue entry whose ruling leaves the text no model by it (`kk:...`). */
  entry: string
  /** The sentence, as krust renders it in its message (for display, not to be parsed). */
  sentence: string
  /** The valuation at which it is false, as rendered in the message. */
  witness: string
}

/** A sentence of the text's own that krust does not decide and whose form refuses. */
export interface TextUndecidedSentence {
  form: string
  /** As rendered in the message (for display, not to be parsed). */
  sentence: string
}

/**
 * The whole text's answer to a request whose answer presumes a model (a final state, a
 * countermodel, a model of a predicate), as `krun`, `kprove` and the RPC server apply it
 * (`k_rust::backend::execution::TextAnswer`), in the request's reading mode. `noModel`: a
 * sentence of the text's own is decided false of every model, so the text has no model under
 * every reading and no such answer stands; or, where none is, the theory has no model under the
 * readings `readings` names (`k_rust::direct_answer::theory_no_model`), which a default request
 * takes. `stopped`: a strict request stops at a reading the theory's no model rests on (or the
 * theory refuses the request before any run), and the text has no refusal of its own to stand
 * over it. `refused`: no sentence is decided false, but one not decided may deny every model, so
 * every such answer is refused, unless the run itself decides that the text has no model (a
 * ground `total` or equation-tie contradicted claim), which stands before the refusal. `none`:
 * the text answers nothing, and the request's own answer stands. An answer that holds in every
 * model (a valid implication, a proved claim, a simplification) holds vacuously where there is
 * none and is not withheld. `message` is the error `krun` prints after `error: `, `exit` its
 * process status (3 for no model, 6 for the refusal, 1 for a stop), `ticket` the ticket the
 * message names. `readings` (every kind): the readings the answer took, as full reading ids (as
 * the CLI's direct record prints them), sorted. A theory's `noModel` lists those it rests on; a
 * decided `noModel` none, since it holds under every reading; every other kind those the text's
 * answer took in the request's mode, naming no readings and no start, so a default `none`
 * resting on t396's no confusion lists `constructors-unless-equated`, and a strict answer none.
 */
export type TextAnswer =
  | { kind: 'none'; readings: string[] }
  | {
      kind: 'noModel'
      ticket: string
      exit: number
      message: string
      /**
       * The sentences decided false, in form order; empty where the no model is the theory's,
       * resting on `readings`.
       */
      sentences: TextFalseSentence[]
      /** The catalogue entries (`kk:...`) the no model is by, sorted. */
      entries: string[]
      /**
       * The ids (`kk:<entry>#<reading>`) of the readings the no model rests on; empty for a
       * sentence decided false, which rests on none.
       */
      readings: string[]
    }
  | {
      kind: 'stopped'
      /** The strict stop's ticket, or the entry or ticket the theory's refusal names. */
      ticket?: string
      exit: number
      message: string
      /** The readings the text's answer took in the request's mode; none in strict mode. */
      readings: string[]
    }
  | {
      kind: 'refused'
      ticket: string
      exit: number
      message: string
      /** The first sentence not decided whose form refuses, in form order. */
      sentence: TextUndecidedSentence
      readings: string[]
    }

export interface ProveOptions {
  moduleName?: string
  /** Claim label, unique id, or zero-based `#index`. Optional when there is exactly one claim. */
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
  /** The distinct values among `readings` krust picks for itself at a row whose choice gives `rest`; absent when none. */
  picks?: KrustPick[]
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
  /** Load k-rust's embedded standard prelude. Defaults to true. */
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
   * identity of the k-rust this package links (`<version>+src.<digest>`). Leave
   * `thread-stack-size` out: the campaign runs on a thread of the binding with a 256 MiB stack,
   * as `krust fuzz` does, and the report records that size.
   */
  identity?: { 'k-rust-revision': string }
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
   * Per-case wall-clock limit; a case it stops is `timeout`, outside the determinism contract.
   * `null`, the default, sets none.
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
   * throws.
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

/** A persistent native backend with cached parsed modules and Z3 preludes. */
export class Backend {
  readonly #native: NativeBackend

  constructor(native: NativeBackend) {
    this.#native = native
  }

  get capabilities(): BackendCapabilities {
    return JSON.parse(this.#native.capabilities) as BackendCapabilities
  }

  ruleCatalog(moduleName?: string): CompiledRule[] {
    return JSON.parse(this.#native.ruleCatalog(moduleName)) as CompiledRule[]
  }

  execute(options: ExecuteOptions): ExecutionResult {
    return JSON.parse(this.#native.execute(JSON.stringify(options))) as ExecutionResult
  }

  executeObserved(
    options: ExecuteOptions,
    observation: ObservationOptions = {},
  ): ExecutionResult {
    return JSON.parse(
      this.#native.executeObserved(JSON.stringify({ request: options, rules: observation.rules })),
    ) as ExecutionResult
  }

  search(options: SearchOptions): SearchResult {
    return JSON.parse(this.#native.search(JSON.stringify(options))) as SearchResult
  }

  searchPaths(options: SearchOptions): PathSearchResult {
    return JSON.parse(this.#native.searchPaths(JSON.stringify(options))) as PathSearchResult
  }

  searchPattern(options: SearchPatternOptions): PatternSearchResult {
    return JSON.parse(this.#native.searchPattern(JSON.stringify(options))) as PatternSearchResult
  }

  searchPatternPaths(options: SearchPatternOptions): PathPatternSearchResult {
    return JSON.parse(
      this.#native.searchPatternPaths(JSON.stringify(options)),
    ) as PathPatternSearchResult
  }

  searchObserved(
    options: SearchOptions,
    observation: ObservationOptions = {},
  ): SearchResult {
    return JSON.parse(
      this.#native.searchObserved(JSON.stringify({ request: options, rules: observation.rules })),
    ) as SearchResult
  }

  searchPathsObserved(
    options: SearchOptions,
    observation: ObservationOptions = {},
  ): PathSearchResult {
    return JSON.parse(
      this.#native.searchPathsObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PathSearchResult
  }

  searchPatternObserved(
    options: SearchPatternOptions,
    observation: ObservationOptions = {},
  ): PatternSearchResult {
    return JSON.parse(
      this.#native.searchPatternObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PatternSearchResult
  }

  searchPatternPathsObserved(
    options: SearchPatternOptions,
    observation: ObservationOptions = {},
  ): PathPatternSearchResult {
    return JSON.parse(
      this.#native.searchPatternPathsObserved(
        JSON.stringify({ request: options, rules: observation.rules }),
      ),
    ) as PathPatternSearchResult
  }

  simplify(options: SimplifyOptions): SimplifyResult {
    return JSON.parse(this.#native.simplify(JSON.stringify(options))) as SimplifyResult
  }

  implies(options: ImplicationOptions): ImplicationResult {
    return JSON.parse(this.#native.implies(JSON.stringify(options))) as ImplicationResult
  }

  getModel(options: PatternOptions): ModelResult {
    return JSON.parse(this.#native.getModel(JSON.stringify(options))) as ModelResult
  }

  prove(options: ProveOptions = {}): ProofResult {
    return JSON.parse(this.#native.prove(JSON.stringify(options))) as ProofResult
  }

  /**
   * The whole text's answer of `moduleName` (the main module when absent) to a request whose
   * answer presumes a model, as `krun`, `kprove` and the RPC server apply it, in `readingMode`
   * (`'default'` when absent); see `TextAnswer`. Read once per module definition and mode. Throws
   * where the backend holds no text of the module: its sentences are not read, which is not that
   * none stands.
   */
  textAnswer(moduleName?: string, options: { readingMode?: ReadingMode } = {}): TextAnswer {
    return JSON.parse(this.#native.textAnswer(moduleName, options.readingMode)) as TextAnswer
  }

  addModule(module: string, options: { nameAsId?: boolean } = {}): string {
    return this.#native.addModule(module, options.nameAsId)
  }
}

/** Create a persistent native backend from compiled textual KORE. */
export function createBackend(options: CreateBackendOptions): Backend {
  return new Backend(createBackendNative(options))
}

/** Compile an in-memory K definition and immediately create a persistent native backend. */
export function compileBackend(options: CompileDefinitionOptions): Backend {
  const nativeOptions: NativeCompileDefinitionOptions = {
    ...options,
    sources: normalizeSources(options.sources),
  }
  return new Backend(compileBackendNative(nativeOptions))
}

/** Parse a concrete K program with an in-memory definition and virtual source graph. */
export function parseProgram(options: ParseProgramOptions): ParsedProgram {
  const nativeOptions: NativeParseProgramOptions = {
    ...options,
    sources: normalizeSources(options.sources),
  }
  const parsed = parseProgramNative(nativeOptions)
  return {
    text: parsed.text,
    kast: JSON.parse(parsed.json) as Kast,
    diagnostics: parsed.diagnostics as Diagnostic[],
  }
}

/** Compile an in-memory K definition into backend-facing textual KORE artifacts. */
export function compileDefinition(options: CompileDefinitionOptions): CompiledDefinition {
  const nativeOptions: NativeCompileDefinitionOptions = {
    ...options,
    sources: normalizeSources(options.sources),
  }
  const compiled = compileDefinitionNative(nativeOptions)
  return {
    ...compiled,
    diagnostics: compiled.diagnostics as Diagnostic[],
  }
}

/** Parse textual KAST and return both canonical text and typed KAST JSON v4. */
export function parseKast(source: string): SerializedKast {
  const parsed = parseKastNative(source)
  return { text: parsed.text, kast: JSON.parse(parsed.json) as Kast }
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
  return printKastNative(JSON.stringify(kast))
}

/**
 * The application of the K label `label` to `args`, built by the binding: a K term is built from
 * its parts here, never as text. Print it with `printKast`.
 */
export function kastApply(label: string, args: Kast[]): Kast {
  return JSON.parse(kastApplyNative(label, args.map((arg) => JSON.stringify(arg)))) as Kast
}

/** The token `text` of the K sort `sort` (`KoreId`, `Map`), built by the binding. */
export function kastToken(text: string, sort: string): Kast {
  return JSON.parse(kastTokenNative(text, sort)) as Kast
}

/**
 * kore.k's answer `nomodel(S)` of a theory with no model, `S` the K `Set` of the catalogue entries'
 * full ids `entries` (a nomodel record's `reasons`, by their `value`s), built by k-rust's one
 * builder (`k_rust::direct_answer::nomodel_term`): a function of the set, so the ids' order and
 * repetitions do not change it. Print it with `printKast`. Throws for an empty `entries`: a theory
 * has no model by at least one ruling.
 */
export function nomodelTerm(entries: string[]): Kast {
  return JSON.parse(krustNomodelTermNative(entries)) as Kast
}

/**
 * The value a K `String` token denotes: its text's quotes removed and each escape decoded by
 * k-rust's decoder of K's `String` literals (`\"`, `\\`, `\n`, `\x41`, `é`, an octal `\101`,
 * ...), so a caller never unquotes a token itself. The token's sort must be K's `String`; a term
 * that is no token, a token of another sort (`not a String token`), and a literal with an escape
 * K does not define throw, naming the cause.
 */
export function kastStringValue(token: Kast): string {
  return kastStringValueNative(JSON.stringify(token))
}

/** Parse textual KORE and return both canonical text and typed KORE JSON v1. */
export function parseKore(source: string, width?: number): SerializedKore {
  const parsed = parseKoreNative(source, width)
  return { text: parsed.text, kore: JSON.parse(parsed.json) as Kore }
}

/** Print typed KORE JSON v1 using k-rust's width-aware printer. */
export function printKore(kore: Kore, width?: number): string {
  return printKoreNative(JSON.stringify(kore), width)
}

/** Parse and consistently pretty-print a complete textual KORE definition. */
export function formatKoreDefinition(source: string, width?: number): string {
  return formatKoreDefinitionNative(source, width)
}

/**
 * A KORE definition held by the native library, read once. Its questions are answered there,
 * from the definition's written text, so a script selects and routes the answers and never
 * interprets KORE itself.
 */
export class KoreDefinition {
  private constructor(private readonly native: NativeKoreDefinition) {}

  /** Read a textual KORE definition. */
  static parse(source: string): KoreDefinition {
    return new KoreDefinition(parseKoreDefinitionNative(source))
  }

  /** Read KORE definition JSON v1. */
  static fromJson(document: KoreDefinitionDocument): KoreDefinition {
    return new KoreDefinition(koreDefinitionFromJsonNative(JSON.stringify(document)))
  }

  /** The definition as KORE definition JSON v1. */
  toJson(): KoreDefinitionDocument {
    return JSON.parse(this.native.toJson()) as KoreDefinitionDocument
  }

  /** The definition as KORE text, printed at `width` (100 by default). */
  print(width?: number): string {
    return this.native.print(width)
  }

  /** The names of its modules, in order. */
  moduleNames(): string[] {
    return this.native.moduleNames()
  }

  /** The sentences `filter` selects, in module and sentence order. */
  sentences(filter: KoreSentenceFilter = {}): LocatedKoreSentence[] {
    refuseUnknownFields(filter, ['kind', 'module', 'attribute', 'hook', 'label', 'labelUnqualified', 'name'], 'filter')
    return JSON.parse(this.native.sentences(JSON.stringify(filter))) as LocatedKoreSentence[]
  }

  /**
   * The first place the text breaks a condition of kore-syntax.md's validity, or `null` for a
   * valid text. Every module is checked in its own import scope.
   */
  validity(): KoreViolation | null {
    const json = this.native.validity()
    return json == null ? null : (JSON.parse(json) as KoreViolation)
  }

  /** The cell symbols the text declares; none where no symbol has the `cell` attribute. */
  cells(): KoreCell[] {
    return JSON.parse(this.native.cells()) as KoreCell[]
  }

  /** The collection sorts the text declares. */
  collections(): KoreCollection[] {
    return JSON.parse(this.native.collections()) as KoreCollection[]
  }

  /**
   * Where the sort declared as `sort` passes kk:t405-hook-attribute [ruling.kore] (2)'s test of a
   * library collection sort: its hook, the symbol its `element{}()` attribute names, and that
   * symbol's own hook (`null` where it writes none). `null` where the sort fails the test.
   */
  libraryCollectionSort(sort: string): { hook: string; element: string; elementHook: string | null } | null {
    const json = this.native.libraryCollectionSort(sort)
    return json == null ? null : JSON.parse(json)
  }

  /** Whether the sort declared as `sort` is a cell collection's sort by kk:t405-hook-attribute's reader test. */
  cellCollectionSort(sort: string): boolean {
    return this.native.cellCollectionSort(sort)
  }

  /**
   * The KORE pattern `pattern`, printed at `width` (100 by default), with every collection of this
   * definition's LIST, SET and MAP sorts written in one form: a concatenation's nest flattened,
   * its units dropped, its operands ordered for SET and MAP (never merged), and rebuilt
   * right-nested. The laws are keyed on the definition's hook attributes; two prints of one end in
   * different element orders print alike.
   */
  orderCollections(pattern: string, width?: number): string {
    return this.native.orderCollections(pattern, width)
  }

  /**
   * `pattern` read against the declarations the module `module` sees (its own and those of the
   * earlier modules it imports): kore-syntax.md's pattern conditions, read as a pattern with no
   * sort variables. Given `expectedSort`, the binding also compares the pattern's sort with it
   * (`sortMatches`). See `KorePatternReading`. Throws where the definition declares no module
   * `module`, or several, or where `expectedSort` is no sort. Only the pattern is checked; ask
   * `validity()` of the definition first.
   */
  patternViolation(module: string, pattern: Kore, expectedSort?: KoreSort): KorePatternReading {
    return JSON.parse(
      this.native.patternViolation(
        module,
        JSON.stringify(pattern),
        expectedSort === undefined ? undefined : JSON.stringify(expectedSort),
      ),
    ) as KorePatternReading
  }

  /**
   * The normal form of the end `finals` of the start `start` at the end's sort `sort` (SCHEMA.md
   * 2.3, "The normal form of a conditioned end", CONDNF, and the finals row: an end is read at
   * each valuation of the start's free variables), under this definition's collection laws: each
   * final in its normal form (the collection laws, then A1 to A6, N1, E1 and absorption,
   * bottom-up), then the list stage, which splits an `\or` at `sort` into finals, drops `\bottom`
   * at `sort`, renames each final's bound variables (`VarAlpha0`, ..., one per name and sort in
   * order of first binder, after adjacent `\exists` binders are ordered, a number passed over
   * where its name is a start variable's) and keeps the start's free variables as written in
   * every final, merges finals that are one pattern and puts the list in one order. Two ends of
   * one start agree where their normal forms are equal lists. A written end must be in normal
   * form up to the names of its bound variables, which `isNormalEnd` tests. Run
   * `patternViolation` on each final first: the form reads no signature. Throws where a final is
   * no pattern, `sort` no sort, or a final has a free variable that is not the start's (an
   * unbound name).
   */
  normalizeEnd(sort: KoreSort, finals: Kore[], start: Kore): Kore[] {
    return this.native
      .normalizeEnd(
        JSON.stringify(sort),
        finals.map((pattern) => JSON.stringify(pattern)),
        JSON.stringify(start),
      )
      .map((json) => JSON.parse(json) as Kore)
  }

  /**
   * `normalizeEnd(sort, finals, start)` after each Float `\dv` is written in kore.k's spelling of its
   * value (`koreKFloatText`, `1500.0p53x11`), as `normalizeLlvmEndKoreSpelling` writes the LLVM
   * leg's finals, so both legs' finals are read alike. Only a `\dv` at a sort this definition
   * declares with `hook{}("FLOAT.Float")` changes; every other `\dv` is kept as written, and so is
   * a NaN or an infinity (one NaN text would erase a computed NaN's sign, the open point
   * float-nan-sign-after-negation, decided rest). The respelling comes first, so finals told apart
   * only by two spellings of one Float value are merged by the normal form. `floats` lists each
   * value respelled, `{sort, written, canonical}` with `canonical` kore.k's spelling, once per sort
   * and text, as `LlvmEnd.floats` does. Throws, naming why, where a final is no pattern or `sort`
   * no sort, a `\dv` is at a sort the definition does not declare or at a sort variable, or a Float
   * `\dv` is unreadable (naming the literal); an above-range Float is written as its own rational's
   * exact decimal and `pNxM`.
   */
  normalizeEndKoreSpelling(
    sort: KoreSort,
    finals: Kore[],
    start: Kore,
  ): { finals: Kore[]; floats: LlvmEnd['floats'] } {
    const end = JSON.parse(
      this.native.normalizeEndKoreSpelling(
        JSON.stringify(sort),
        finals.map((pattern) => JSON.stringify(pattern)),
        JSON.stringify(start),
      ),
    ) as { finals: string[]; floats: LlvmEnd['floats'] }
    return { finals: end.finals.map((json) => JSON.parse(json) as Kore), floats: end.floats }
  }

  /**
   * Whether the written end `finals` of the start `start` at the end's sort `sort` is in normal
   * form up to the names of its bound variables (a8, 2026-11-28 and 2026-11-30):
   * `normalizeEnd(sort, finals, start)` is the written finals each with its bound variables
   * renamed and the start's free variables kept (no law), the list's order not counted. An `\or`
   * or `\bottom` final at `sort`, a final written twice, or a law left unapplied makes it false; a
   * final whose binder is written `X` for `VarAlpha0` does not. Throws where a final is no
   * pattern, `sort` no sort, or a final has a free variable that is not the start's.
   */
  isNormalEnd(sort: KoreSort, finals: Kore[], start: Kore): boolean {
    return this.native.isNormalEnd(
      JSON.stringify(sort),
      finals.map((pattern) => JSON.stringify(pattern)),
      JSON.stringify(start),
    )
  }

  /**
   * The start of a run of this kompiled text (a `definition.kore` a kompile writes for the haskell
   * or llvm backend), loaded at the module `module`, at the program `pgmKore`, a KORE pattern text
   * `P` of the sort `S` of `$PGM`'s cast (kk:t439-kompiled-start). The text is read as written:
   * where a module holds an import after another of its sentences, it throws with cause
   * `import-order` (kk:t415-import-order, which `validity()` reports on the same text), naming the
   * module, before anything is built; the imports are never moved first. The start is the
   * constructor pattern the initializers' equations give at the map binding `$PGM` to
   * `inj{S,KItem}(P)`, admitted in strict mode (never the initializer application in its place).
   * One equation more is applied, only on the path from the root of the right side of the
   * initializer equation that looks `$PGM` up (the `<k>` cell's) down to `P`, and only for a
   * symbol the definition states as a projection: kompiled texts carry no `projection` attribute,
   * so that is a function symbol with no hook, no sort parameter and one argument whose one
   * equation is `f(X0) = V` under `\in(X0, L)`, `V` a variable of `L` (as `project:S`'s is). Such
   * an application is replaced by what `V` matches in its argument, so `<k>` holds
   * `kseq(inj{S,KItem}(P), dotk)`; an application of the same form inside `P` or in a cell
   * written without `$PGM` stays as written, and one on that path whose argument is no instance
   * of `L` throws with cause `unreduced`, naming the symbol. `<generatedCounter>` holds the
   * content the text's `initGeneratedCounterCell` equation states. `start` is its KORE text as
   * `printKore` prints it
   * at its default width; `readings` are the registry readings the start takes, each named exactly
   * as the registry names it (`{ parameter: 'start-counter', reading: 'initializer-value' }`).
   * Throws a `KompiledStartError` naming the cause where no start is built.
   */
  kompiledStart(module: string, pgmKore: string): KompiledStart {
    const answer = JSON.parse(this.native.kompiledStart(module, pgmKore)) as
      | KompiledStart
      | { error: KompiledStartRefusal }
    if ('error' in answer) {
      throw new KompiledStartError(answer.error)
    }
    return answer
  }
}

/**
 * How a final of an end fails the shape of SCHEMA.md 2.3 ("The shape (checked)",
 * `endShapeViolation`). `index` is the final's position in the end, from 0. `kind` is one of
 * `bottom` (`\bottom` at the end's sort), `disjunction` (an `\or` at the end's sort),
 * `notTermOrConjunction`, `conjunctionSort` (an `\and` at another sort, given as `found`),
 * `noState`, `severalStates` (term operands at `first` and `operand`), `notCondition` (an
 * operand neither a term nor a condition), `conditionSort` (a condition at another sort),
 * `binderSort` (a binder of the final's `\exists` prefix at another sort, given as `found`),
 * `vacuousBinder` (a prefix binder whose variable does not occur under it) and `innerBinder`
 * (under a prefix, an operand that is `\ceil` of an `\exists`, whose binder is written in the
 * prefix). `operand` is the operand's position in the final's `\and` (under its prefix), from 0,
 * where the kind names one.
 */
export interface KoreEndShapeViolation {
  index: number
  kind:
    | 'bottom'
    | 'disjunction'
    | 'notTermOrConjunction'
    | 'conjunctionSort'
    | 'noState'
    | 'severalStates'
    | 'notCondition'
    | 'conditionSort'
    | 'binderSort'
    | 'vacuousBinder'
    | 'innerBinder'
  operand: number | null
  first: number | null
  found: KoreSort | null
  message: string
}

/**
 * The first final of the end `finals` at the end's sort `sort` that fails the shape of a final,
 * or `null` where every final has it: a term, or `\and{sort}` of exactly one term (the state) and
 * conditions, each a predicate at `sort` or `\not{sort}` of a term or of `\exists{sort}` binders
 * over a term, classified by kind, never by position; or either of those under `\exists{sort}`
 * binders, each binding a variable that occurs under it, where under the binders no operand is
 * `\ceil` of an `\exists` (a8, 2026-12-12, ENDFIX: the union over the binders' valuations). Only the sorts a connective or predicate writes are compared; whether the end is
 * well-sorted throughout is `KoreDefinition.patternViolation`'s question. Nothing is repaired.
 * Throws where a final is no pattern or `sort` no sort.
 */
export function endShapeViolation(sort: KoreSort, finals: Kore[]): KoreEndShapeViolation | null {
  const json = endShapeViolationNative(
    JSON.stringify(sort),
    finals.map((pattern) => JSON.stringify(pattern)),
  )
  return json == null ? null : (JSON.parse(json) as KoreEndShapeViolation)
}

/** A start of a run of a kompiled text at a program (`KoreDefinition.kompiledStart`). */
export interface KompiledStart {
  /** The start pattern's KORE text, as `printKore` prints it at its default width. */
  start: string
  /**
   * The registry readings the start takes, in the order of their positions. A run of `start`
   * passes them as its `startReadings` (`ExecuteOptions`, `SearchOptions`,
   * `SearchPatternOptions`) unchanged.
   */
  readings: KompiledStartReading[]
}

/**
 * A registry reading a start takes: the parameter's and the reading's registry names, as written;
 * the element of a request's `startReadings`.
 */
export type KompiledStartReading = ParameterReading

/**
 * Why `KoreDefinition.kompiledStart` built no start, by `cause`: the program text is no pattern
 * (`program-text`); a module of the text imports `import` after another of its sentences
 * (`import-order`, `entry` the registry entry `kk:t415-import-order`); the definition does not
 * load at the module (`definition`); the program is no pattern of its signature (`program`) or is
 * of sort `K` (`program-sort`); an initializer looks up variables the program alone does not bind
 * (`missing`, each name with its `$`); a projection the `$PGM` initializer's equation applies
 * above the program stays applied at an argument outside its equation's form (`unreduced`); or
 * the constructor start cannot be built from the initializers, one cause per refusal.
 */
export type KompiledStartRefusal = { message: string } & (
  | { cause: 'program-text' | 'definition' | 'program' }
  | { cause: 'import-order'; entry: string; module: string; import: string }
  | { cause: 'program-sort'; sort: string }
  | { cause: 'missing'; names: string[] }
  | { cause: 'unreduced'; symbol: string }
  | { cause: 'no-top-cell-initializer' | 'not-an-initializer-application' }
  | { cause: 'other-top-cell-initializer'; named: string; applied: string }
  | { cause: 'initializer-equations'; symbol: string; equations: number }
  | {
      cause:
        | 'initializer-condition'
        | 'recursive-initializer'
        | 'map-passed-whole'
        | 'lookup-key'
        | 'map-under-connective'
        | 'sort-parameters'
        | 'initializer-reading'
      symbol: string
    }
)

/** The error `KoreDefinition.kompiledStart` throws: `refusal` names the cause; branch on `refusal.cause`. */
export class KompiledStartError extends Error {
  constructor(readonly refusal: KompiledStartRefusal) {
    super(refusal.message)
    this.name = 'KompiledStartError'
  }
}

// Reading a reference start and a reference search result.

/**
 * One pattern read against a module's declarations (`KoreDefinition.patternViolation`). `sort` is
 * the pattern's sort, or `null` where it cannot be known (an undeclared head at the root, an
 * ill-formed sort). `violation` is the first violation of kore-syntax.md's pattern conditions,
 * chosen as `validity()` chooses one, or `null` where the pattern reads. `sortMatches` is whether
 * `sort` is known and is the expected sort, compared structurally by the binding: `null` where no
 * expected sort was given, `false` where the sort is unknown or differs. A sort is reported beside
 * a violation below the root as well, and a sort mismatch is no violation, so a caller that needs
 * a pattern of one sort requires `violation === null && sortMatches === true`, comparing no sort
 * itself.
 */
export interface KorePatternReading {
  sort: KoreSort | null
  violation: KorePatternViolation | null
  sortMatches: boolean | null
}

/** A violation of a pattern read alone: `KoreViolation`'s fields, with no `sentence` and no `span`. */
export type KorePatternViolation = Omit<KoreViolation, 'sentence' | 'span'>

/** One solution of a search result: the configuration its variable is bound to, under `predicate` where one is written. */
export interface KoreSearchSolution {
  configuration: Kore
  /** The solution's predicate conjuncts conjoined (one alone is itself); `null` for a bare binding. */
  predicate: Kore | null
}

/**
 * The solutions of the search result `result` for the element variable named `variable`, in the
 * order the result writes them, with their multiplicity. `\bottom` has none. Otherwise the result
 * is a solution or an `\or` nest of solutions, each the binding `\equals(variable, C)` (the
 * variable on the left) or an `\and` (nested `\and`s of its sort flattened) of exactly one such
 * binding and predicates. A predicate is recognized from its constructors: `\top`, `\bottom`,
 * `\ceil`, `\floor`, `\equals`, `\in`, or `\not`, `\and`, `\or`, `\implies`, `\iff`, `\exists`,
 * `\forall` over predicates. Throws, naming the form and the disjunct (from 1), for any other form:
 * the variable on the right of `\equals`, a `\bottom` inside the nest, a quantified solution, a
 * conjunct that is no predicate, no binding or two, or the variable free in the configuration or a
 * predicate.
 */
export function searchSolutions(result: Kore, variable: string): KoreSearchSolution[] {
  return JSON.parse(searchSolutionsNative(JSON.stringify(result), variable)) as KoreSearchSolution[]
}

/**
 * The distinct names of the heads `pattern` applies anywhere in it (under binders, in every
 * connective's operands, associative applications included), sorted. A name may be a symbol's or
 * an alias's; a domain value's text applies nothing.
 */
export function appliedSymbols(pattern: Kore): string[] {
  return appliedSymbolsNative(JSON.stringify(pattern))
}

/**
 * The free variables of `pattern`: each element or set variable with an occurrence that no binder
 * of that variable encloses, once, as a KORE variable pattern, ordered by kind, name and sort. The
 * pattern is ground exactly where the list is empty.
 */
export function freeVariables(pattern: Kore): Kore[] {
  return JSON.parse(freeVariablesNative(JSON.stringify(pattern))) as Kore[]
}

/** The collection sorts' hooks, `LIST.List`, `MAP.Map`, `RANGEMAP.RangeMap` and `SET.Set`, each with its roles' hooks. */
export function collectionHooks(): CollectionHooks[] {
  return JSON.parse(collectionHooksNative()) as CollectionHooks[]
}

/** A sentence of a bare sentence sequence, with the lines it is written on. */
export interface KoreSequenceSentence {
  sentence: KoreSentence
  span: KoreSentenceSpan
}

/** A comment of a KORE text: its exact text, delimiters included, and its first and last line. */
export interface KoreComment {
  text: string
  startLine: number
  endLine: number
}

/** A bare sequence of sentences, with no module around them, and the text's comments, in order. */
export interface KoreSentenceSequence {
  sentences: KoreSequenceSentence[]
  comments: KoreComment[]
}

/**
 * Read a bare sequence of KORE sentences, as a `kore.txt` excerpt writes them. A comment after a
 * sentence on its line is a comment of its own, on that line. Lines are numbered from 1.
 */
export function parseKoreSentences(source: string): KoreSentenceSequence {
  return JSON.parse(parseKoreSentencesNative(source)) as KoreSentenceSequence
}

/**
 * One expected end of a catalogue entry (`krs/semantics/kore/SCHEMA.md` 2.3), under one
 * assignment of readings: `null` for the strict end, `[ruling.kore.end]`; the parameters and
 * readings of `[ruling.kore.default_end]` for the default-mode end.
 */
export interface ExpectedEnd {
  assignment: Record<string, string> | null
  kind: 'finals' | 'nomodel' | 'open' | 'refused' | 'unsupported' | 'unwritable' | 'undetermined'
  /**
   * An open end's ids in written order (a single string is one id); the ids of `nomodel`, a set
   * of entry ids (a singleton included), sorted by code point, each once; the one id of
   * `refused`; the ticket of `unsupported`; the `entry` of `unwritable` and of `undetermined`;
   * none for `finals`.
   */
  ids: string[]
  /**
   * The `sort` of an `unwritable` end exactly as written (KORE text, checked as a string only;
   * compare it through the binding, never as text); absent on every other end.
   */
  sort?: string
  /** The number of patterns of a `finals` end, each parsed as a KORE pattern; 0 otherwise. */
  finals: number
  /**
   * The patterns of a `finals` end in written order, each as k-rust's KORE parser reads it, in
   * `parseKore`'s form: its canonical text and its KORE JSON v1 document. Empty otherwise; its
   * length is `finals`.
   */
  patterns: SerializedKore[]
}

/**
 * The expected ends the `entry.toml` of the catalogue entry directory `entryDir` states: the
 * strict end, then the default-mode end where one stands beside an open end; `null` where the
 * entry states no `[ruling.kore.end]`. No end stated is never a list: a stated empty end
 * (`finals = []`) is one record with `finals` 0. Throws where the file is missing or the end is
 * malformed; a final that is no KORE pattern throws `… finals[i] is not a KORE pattern`.
 */
export function entryExpectedEnds(entryDir: string): ExpectedEnd[] | null {
  return JSON.parse(entryExpectedEndsNative(entryDir)) as ExpectedEnd[] | null
}

/**
 * The `status` of the `[ruling]` table of the `entry.toml` of the catalogue entry or case
 * directory `entryDir`, as written (the schema's values are `settled` and `unsettled`); `null`
 * where there is no `[ruling]` table or it has no `status`. Throws where the file is missing or
 * is no valid TOML, where `[ruling]` is no table, and where `status` is no string
 * (`[ruling] status is a <type>, not a string`).
 */
export function entryRulingStatus(entryDir: string): string | null {
  return entryRulingStatusNative(entryDir) ?? null
}

/**
 * The build identity of the k-rust this binding links: `<version>+src.<digest>`, the digest of
 * the k-rust sources and of the registry table the backend generates from `kcore/open-points.toml`
 * and the entries its rows name; `<version>+unverified` outside the workspace layout. Two
 * bindings with the same identity read the corpus against the same registry parameters, so it
 * keys the reuse of a built binding. Never throws.
 */
export function buildIdentity(): string {
  return buildIdentityNative()
}

/**
 * The source digest of the k-rust in the checkout whose root is `checkoutRoot` (the directory
 * holding `crates/k-rust`), computed by k-rust's own build-script code: equal to the suffix of
 * `buildIdentity()` after `+src.` exactly when a k-rust built from that checkout would have this
 * binding's identity. `null` when the checkout has no workspace layout or its registry cannot be
 * read (an unverified build). Never throws.
 */
export function sourceDigestOf(checkoutRoot: string): string | null {
  return sourceDigestOfNative(checkoutRoot) ?? null
}

/**
 * One `[[end]]` block of a native control's `end.toml` (`krs/semantics/kore/native/README.md`,
 * "Controls"): an end, of the forms of an entry's `[ruling.kore.end]`, under the hypotheses of the
 * block's optional `readings` key. A block whose readings are inadmissible states
 * `unsupported = "KK-…"`: `kind` `unsupported`, its ticket the one id.
 */
export interface ControlEnd {
  /**
   * The block's `readings`, each id whole (`kk:<entry>#<reading>` or a later form; never taken
   * apart), in written order; `null` where the key is absent. An absent key and `[]` both name
   * the strict run and are kept apart as written.
   */
  hypotheses: string[] | null
  kind: ExpectedEnd['kind']
  ids: string[]
  /** As `ExpectedEnd.sort`: on an `unwritable` end only. */
  sort?: string
  finals: number
}

/**
 * The end the `end.toml` of the native control directory `controlDir` states under the set of
 * hypotheses `readings` (default none, the strict run): the one `[[end]]` block whose `readings`
 * are that set, compared as sets, read by the reader of `entryExpectedEnds`. Throws, naming the
 * control, where the file is missing; where `end` is a plain `[end]` table or no block; where no
 * block or two are strict, or two blocks name one set; where a key other than `module`,
 * `argument`, `end`, `default_end` and `module_absent` stands; where an end, readings or a
 * `[default_end]` are malformed; where `readings` names an id twice; and where no block names the
 * set (`… has no [[end]] block under the readings [...]`). The strict run is the strict block,
 * the text's end, whether or not the control states a `[default_end]`.
 */
export function controlExpectedEnd(controlDir: string, readings: readonly string[] = []): ControlEnd {
  return JSON.parse(controlExpectedEndNative(controlDir, [...readings])) as ControlEnd
}

/**
 * The ends of the native control directory `controlDir` in the shape of an entry's
 * (`entryExpectedEnds`): the strict `[[end]]` block's end, `assignment` `null`, then, where its
 * `end.toml` states a top-level `[default_end]` (`krs/semantics/kore/native/README.md`, "A
 * control's default-mode end"), the end of its strict document in default mode, `assignment` the
 * registry readings its `defaults` names. Throws where `controlExpectedEnd` throws, and where
 * `[default_end]` has no `defaults`, stands beside `module_absent` or beside the strict block's
 * own `defaults`.
 */
export function controlExpectedEnds(controlDir: string): ExpectedEnd[] {
  return JSON.parse(controlExpectedEndsNative(controlDir)) as ExpectedEnd[]
}

/**
 * The string a sentence's attribute `key` holds, where it is written with one string argument
 * (a `Source` attribute's path, a `label`'s name); `null` otherwise. `key` is the attribute
 * symbol's name as the KORE text writes it.
 */
export function koreSentenceAttributeString(sentence: KoreSentence, key: string): string | null {
  return koreSentenceAttributeStringNative(JSON.stringify(sentence), key) ?? null
}

/**
 * Where a sentence was written in the K source it was compiled from, from its `Source` and
 * `Location` attributes as kompile writes them (`KoreSourceLocation`); `null` where the
 * `Location` attribute is absent or written otherwise.
 */
export function koreSentenceLocation(sentence: KoreSentence): KoreSourceLocation | null {
  const json = koreSentenceLocationNative(JSON.stringify(sentence))
  return json == null ? null : (JSON.parse(json) as KoreSourceLocation)
}

/** How `printKoreSentence` prints a sentence. */
export interface KoreSentencePrintOptions {
  /** Attribute keys left out; an attribute's key is the name of the symbol it applies (`label`). */
  dropAttributes?: string[]
  /** Whether the sentence's generated variables are renumbered by first occurrence first. */
  renumberGenerated?: boolean
  /** The pretty print's width, 100 by default; ignored by the compact print. */
  width?: number
  /** Whether the sentence is printed on one line. */
  compact?: boolean
}

/**
 * Print one sentence, leaving out the attribute keys `options.dropAttributes` names, after
 * renumbering its generated variables where `options.renumberGenerated` holds.
 */
export function printKoreSentence(sentence: KoreSentence, options: KoreSentencePrintOptions = {}): string {
  refuseUnknownFields(options, ['dropAttributes', 'renumberGenerated', 'width', 'compact'], 'options')
  return printKoreSentenceNative(JSON.stringify(sentence), options)
}

/**
 * The sentence with its generated variables renumbered by first occurrence. The renaming is
 * injective: every generated variable is renamed, each to one new generated name per kind, name
 * and sort, and every other variable keeps its name.
 */
export function renumberGeneratedVariables(sentence: KoreSentence): KoreSentence {
  return JSON.parse(renumberGeneratedVariablesNative(JSON.stringify(sentence))) as KoreSentence
}

/**
 * The sentence with the operands of each conjunction and disjunction of its pattern flattened and
 * ordered. Both connectives are associative and commutative, so the sentence keeps its theory; its
 * attributes and variable names are left as they are. `koreSentencesEqual` does not take this
 * step; compare `orderConnectiveOperands` of each side where operand order should not count.
 */
export function orderConnectiveOperands(sentence: KoreSentence): KoreSentence {
  return JSON.parse(orderConnectiveOperandsNative(JSON.stringify(sentence))) as KoreSentence
}

/**
 * Whether two sentences are equal once each leaves out the attribute keys `dropAttributes`
 * names and has its generated variables renumbered; nothing else is identified (binder,
 * operand and attribute order, and other variables' names, must agree).
 */
export function koreSentencesEqual(left: KoreSentence, right: KoreSentence, dropAttributes: string[] = []): boolean {
  return koreSentencesEqualNative(JSON.stringify(left), JSON.stringify(right), dropAttributes)
}

/** The K label a KORE symbol name encodes (`Lbl'-LT-'k'-GT-'` is `<k>`). */
export function decodeKoreLabel(symbol: string): string {
  return decodeKoreLabelNative(symbol)
}

/**
 * A runnable compiled definition, the directory `krust kcompile` writes, opened once. Programs and
 * patterns are read against it as `krust kast --definition DIR` and `krun --definition DIR` read
 * them, and KORE results are read back as KAST as krun reads them.
 */
export class RunnableDefinition {
  private constructor(private readonly native: NativeRunnableDefinition) {}

  /** Open the runnable directory `directory`. */
  static open(directory: string): RunnableDefinition {
    return new RunnableDefinition(openRunnableDefinitionNative(directory))
  }

  get mainModule(): string {
    return this.native.mainModule
  }

  get syntaxModule(): string {
    return this.native.syntaxModule
  }

  /** A program text parsed with the syntax module at `options.sort`, as KAST. */
  parseProgram(text: string, options: RunnableProgramOptions): SerializedKast {
    refuseUnknownFields(options, ['sort', 'sourceName'], 'options')
    const parsed = this.native.parseProgram(text, options.sort, options.sourceName)
    return { text: parsed.text, kast: JSON.parse(parsed.json) as Kast }
  }

  /** The KORE pattern a program text at `options.sort` denotes, typed as krun types `$PGM`. */
  programKore(text: string, options: RunnableProgramOptions, width?: number): SerializedKore {
    refuseUnknownFields(options, ['sort', 'sourceName'], 'options')
    const parsed = this.native.programKore(text, options.sort, options.sourceName, width)
    return { text: parsed.text, kore: JSON.parse(parsed.json) as Kore }
  }

  /** The KORE target of a pattern text, compiled as `krun --pattern` compiles one. */
  patternKore(text: string, sourceName?: string, width?: number): SerializedKore {
    const parsed = this.native.patternKore(text, sourceName, width)
    return { text: parsed.text, kore: JSON.parse(parsed.json) as Kore }
  }

  /**
   * A KORE pattern over this definition, such as a krun or kprove result, as KAST. `text` is
   * `null` where textual KAST cannot spell the term, as for a variable with a sort.
   */
  koreToKast(kore: Kore): ConvertedKast {
    const converted = this.native.koreToKast(JSON.stringify(kore))
    return { text: converted.text ?? null, kast: JSON.parse(converted.json) as Kast }
  }

  /**
   * The KORE pattern `kast`, a term at `sort`, spells as text of the syntax module's grammar:
   * the term written back through that grammar's own productions (terminals in order, injections
   * as nothing, a user list as its elements and separators, the empty list as no text), read back
   * by the program parser as the same term, and parsed as KORE. With the native kore.k's grammar
   * at `KorePattern` this is the KORE pattern an element of a `done(S)` answer encodes. Not
   * `programKore`, which is the term's own KORE. Throws, naming the cause, where the grammar
   * cannot write the term (a variable, a label of no syntax-module production such as a main
   * module function, a term not at `sort`, a text that reads back otherwise) or where the text is
   * not a KORE pattern. `text` is printed at `width` (100 by default).
   */
  korePatternOf(kast: Kast, sort: string, width?: number): SerializedKore {
    const pattern = this.native.korePatternOf(JSON.stringify(kast), sort, width)
    return { text: pattern.text, kore: JSON.parse(pattern.json) as Kore }
  }

  /**
   * `kast`, a term of this definition, in the one form k-rust compares terms in: read into the
   * KORE pattern it denotes in the main module, its collections put in the canonical form of
   * `KoreDefinition.orderCollections` under the laws this definition's `definition.kore` declares
   * by hook attribute (a Set's or Map's operands ordered, a List's kept, units dropped, nothing
   * merged), and read back as KAST. Two terms are equal by those laws exactly where their
   * canonical `text`s are equal: two `done(Set)` answers with the same ends in another order
   * compare equal. `kore` is the canonical KORE pattern, printed at `width` (100 by default).
   * Throws where the term denotes no pattern of the definition (a label it does not declare), or
   * where textual KAST cannot spell the canonical term (a variable with a sort): an answer is ground.
   */
  canonicalTerm(kast: Kast, width?: number): CanonicalTerm {
    const canonical = this.native.canonicalTerm(JSON.stringify(kast), width)
    return { text: canonical.text, kast: JSON.parse(canonical.json) as Kast, kore: canonical.kore }
  }

  /** The cells of `kast` in pre-order, nested ones included; with `name`, only that cell's. */
  cells(kast: Kast, name?: string): KastCell[] {
    return JSON.parse(this.native.cells(JSON.stringify(kast), name)) as KastCell[]
  }
}

/** The path of the first place, in pre-order, where two KAST terms differ; `null` when they are equal (annotations aside). */
export function kastFirstDifference(left: Kast, right: Kast): KastPath | null {
  return kastFirstDifferenceNative(JSON.stringify(left), JSON.stringify(right)) ?? null
}

/** The items of `kast` read as a computation: `~>` flattened, `.K` none, any other term itself. */
export function kastSequenceItems(kast: Kast): LocatedKast[] {
  return JSON.parse(kastSequenceItemsNative(JSON.stringify(kast))) as LocatedKast[]
}

/** The tokens of `kast` in pre-order; with `sort` (KAST text), only that sort's. */
export function kastTokens(kast: Kast, sort?: string): KastToken[] {
  return JSON.parse(kastTokensNative(JSON.stringify(kast), sort)) as KastToken[]
}

/**
 * Run one `krust fuzz` campaign to its end: compile the definition (and a differential target's
 * mutant), craft hole values until the budget is spent or a witness is confirmed, and return the
 * report. The call is synchronous and holds the calling thread for the whole campaign; bound it
 * with `campaign.budget` and the case options, and call it from a worker thread in
 * latency-sensitive applications. A campaign that runs returns its report whatever its outcome;
 * a malformed specification, a definition that does not compile, and a campaign the library
 * refuses throw.
 */
export function runFuzzCampaign(options: FuzzCampaignOptions): FuzzCampaignResult {
  refuseUnknownFields(options, [...FUZZ_DEFINITION_FIELDS, 'mutant', 'campaign'], 'options')
  const { mutant, campaign, ...baseline } = options
  if (mutant !== undefined) refuseUnknownFields(mutant, FUZZ_DEFINITION_FIELDS, 'options.mutant')
  const json = runFuzzCampaignNative({
    ...nativeFuzzDefinition(baseline),
    mutant: mutant === undefined ? undefined : nativeFuzzDefinition(mutant),
    campaign: JSON.stringify(campaign),
  })
  return { json, report: JSON.parse(json) as FuzzReport }
}

/** The fields of `FuzzDefinitionOptions`, which a call's options and its mutant may hold. */
const FUZZ_DEFINITION_FIELDS: readonly string[] = [
  'definition',
  'moduleName',
  'syntaxModule',
  'sourceName',
  'sources',
  'markdownSelector',
  'includePrelude',
]

/**
 * Throws for a field of `value` outside `allowed`. The native conversion drops fields it does
 * not know, so a misspelt option (`syntaxModul`) would otherwise take its default silently; the
 * campaign itself is read by the fuzz library, which refuses unknown fields at any depth.
 */
function refuseUnknownFields(value: object, allowed: readonly string[], where: string): void {
  for (const field of Object.keys(value)) {
    if (!allowed.includes(field)) {
      throw new Error(
        `${where}: unknown field \`${field}\`, expected one of ${allowed.map((name) => `\`${name}\``).join(', ')}`,
      )
    }
  }
}

function nativeFuzzDefinition(options: FuzzDefinitionOptions): NativeFuzzDefinition {
  return { ...options, sources: normalizeSources(options.sources) }
}

function normalizeSources(
  sources: ParseProgramOptions['sources'],
): NativeParseProgramOptions['sources'] {
  if (sources === undefined || Array.isArray(sources)) return sources
  return Object.entries(sources).map(([name, text]) => ({ name, text }))
}

/** A hook string's namespace and name, as krust's dispatch splits it. */
export interface HookParts {
  namespace: string
  name: string
  /**
   * Whether krust's dispatch evaluates the hook under the default hook table: false for a sort's
   * hook (`INT.Int`) and for a name the dispatch refuses by name (`IO.system`).
   */
  dispatched: boolean
}

/**
 * The namespace and name of `hook`, a hook attribute's whole value (`INT.add`), split where
 * krust's dispatch splits it (at the first `.`), and whether the dispatch evaluates it; `null`
 * where krust's code names no namespace for it: no `.`, an empty name, or a namespace neither the
 * backend's dispatch nor the frontend's list of K's builtin hook namespaces names.
 */
export function hookParts(hook: string): HookParts | null {
  return hookPartsNative(hook) ?? null
}

/** `hookParts` of each of `hooks`, in order, each with its hook; `unknown` where it is `null`. */
export function hookPartsAll(
  hooks: string[],
): Array<({ hook: string } & HookParts) | { hook: string; unknown: true }> {
  return hooks.map((hook) => {
    const parts = hookParts(hook)
    return parts === null ? { hook, unknown: true as const } : { hook, ...parts }
  })
}

/** The lexical census of a KORE text, counted by k-rust-kore's own lexer. */
export interface KoreLexicalCensus {
  /**
   * Every escape sequence of KORE (`\"`, `\\`, `\n`, `\r`, `\t`, `\f`, `\x`, `\u`, `\U`), each with
   * the number of times the text's string literals write it; zero included.
   */
  escapes: Record<string, number>
  /** The number of `//` comments. */
  lineComments: number
  /** The number of `/* *\/` comments. */
  blockComments: number
}

/**
 * The escape sequences and comments of the KORE text `text` as written: what parsing decodes
 * (escapes) or drops (comments). Any KORE text the lexer reads is counted, a definition or a
 * pattern; throws where the lexer refuses it or a string literal does not unquote.
 */
export function koreLexicalCensus(text: string): KoreLexicalCensus {
  return JSON.parse(koreLexicalCensusNative(text)) as KoreLexicalCensus
}

/** One section header of a K text (`koreSections`). */
export interface KoreSection {
  /** The header's name: its comment after the rule of dashes, trailing dashes trimmed. */
  name: string
  /** The 1-based line the header's comment starts on. */
  firstLine: number
  /** The number of dashes of the header's rule. */
  ruleDashes: number
}

/** The section headers of a K file, with the identity of what was read. */
export interface KoreSections {
  /** The path as given. */
  path: string
  /** The git blob id of the content read (SHA-1 of `blob <len>\0<content>`). */
  blob: string
  sections: KoreSection[]
}

/**
 * The section headers of the K file at `path` (kore.k, for one), as k-rust's outer parser reads
 * its layout comments: each `//` comment that begins its line and whose body is whitespace, a rule
 * of at least 32 dashes, whitespace and a name (a shorter rule is a sub-heading). A `//` inside a string or a rule's bubble is no
 * comment of that reading. Throws where the file is unreadable or the outer parser refuses it.
 */
export function koreSections(path: string): KoreSections {
  return JSON.parse(koreSectionsNative(path)) as KoreSections
}

/** `koreSections` for the K text `text`, named `path` in the result and in a parse error. */
export function koreSectionsOfText(path: string, text: string): KoreSections {
  return JSON.parse(koreSectionsOfTextNative(path, text)) as KoreSections
}

/** A sentence k-rust-kore's errata matcher names (`erratumSentences`). */
export interface ErratumSentence {
  /** The id of the catalogue entry that rules the erratum. */
  entry: string
  /** The module that writes the sentence. */
  module: string
  /** The sentence's position among its module's sentences, from 0, every kind counted. */
  sentenceIndex: number
  /** The sentence as `printKore`'s printer prints it. */
  text: string
}

/**
 * The sentences of the module `moduleName` of the KORE definition `definitionText`, and of every
 * module it imports, transitively, that k-rust-kore's errata matcher names: the sentences krust's
 * emission leaves out. Modules come in the text's order, and sentences in their module's. Throws
 * where the text does not parse, does not declare `moduleName`, or imports a module it does not
 * declare.
 */
export function erratumSentences(definitionText: string, moduleName: string): ErratumSentence[] {
  return erratumSentencesNative(definitionText, moduleName)
}

/**
 * One replacement of `replaceKoreAttributes`. The list it names is the definition's own (no
 * `module`), a module's (`module` alone), or a sentence's of that module, by its `index` among
 * the module's sentences (from 0, every kind counted, as `KoreDefinition.sentences` counts), or by
 * the `name` it declares (a sort, a symbol, an alias, or an import's module) and, optionally, its
 * `kind`. An axiom or a claim declares no name, so it is named by index.
 */
export interface KoreAttributeEdit {
  module?: string
  index?: number
  kind?: KoreSentenceKind
  name?: string
  /** The new attributes, as `KoreDefinition.toJson()` and `sentences()` give a list's `attributes`. */
  attributes: KorePattern[]
}

/**
 * The KORE definition `definitionText` with the attribute list each edit names replaced by its
 * `attributes`, printed on one line by k-rust-kore's printer, and every byte outside the replaced
 * lists, comments and whitespace included, unchanged. The text is parsed once and the result
 * parsed again, which must read as the definition with exactly those lists replaced. A comment
 * inside a replaced list goes with it. Throws, naming the module or sentence, where the text does
 * not parse, an edit names a module or sentence the text does not have (or a name more than one
 * sentence declares, or a module name declared twice), or two edits name one list.
 */
export function replaceKoreAttributes(definitionText: string, edits: KoreAttributeEdit[]): string {
  return replaceKoreAttributesNative(
    definitionText,
    edits.map(({ attributes, ...target }) => ({ ...target, attributes: JSON.stringify(attributes) })),
  )
}

/**
 * A KORE definition's text after a form rewrite (`wrapRewriteSides`, `addHasDomainValues`), and
 * each place the rewrite reached, in module and sentence order. Every byte of the input outside
 * the change is kept; where nothing changed, `text` is the input.
 */
export interface KoreFormRewrite<Applied> {
  text: string
  applied: Applied[]
}

/**
 * What `wrapRewriteSides` did to one side of a rewrite. `requires-moved-first` and
 * `requires-first` are given to a left side only: one holding a requires clause, whose clause was
 * written first, or was first already.
 */
export type KoreRewriteSideOutcome = 'wrapped' | 'already-wrapped' | 'requires-moved-first' | 'requires-first'

/** One rewrite of an axiom that `wrapRewriteSides` reached. */
export interface KoreRewriteWrap {
  module: string
  /** The axiom's index among the module's sentences, from 0, every kind counted. */
  sentence: number
  /** The rewrite's index among the axiom's rewrites, in written order: 0 for an axiom that is one rewrite. */
  rewrite: number
  /** The rewrite's sort, as KORE writes it (`SortGeneratedTopCell{}`). */
  sort: string
  left: KoreRewriteSideOutcome
  right: KoreRewriteSideOutcome
}

/** One sort declaration `addHasDomainValues` gave the attribute. */
export interface KoreDomainValuesAdded {
  module: string
  /** The declaration's index among the module's sentences, from 0, every kind counted. */
  sentence: number
  /** The sort's name. */
  sort: string
}

/**
 * The KORE definition `definitionText` with each side `φ` of each rewrite axiom written
 * `\and{S}(\top{S}(), φ)`, `S` the rewrite's sort. `\top{S}()` denotes all of `S`, so the new side
 * denotes what `φ` does in every model, and the axiom states what it stated. The rewrites of an
 * axiom are its pattern, the right operand of an `\implies` and each operand of an `\and` on that
 * spine. A left side holding a requires clause, `\and{S}(L, Q)` with `Q` an
 * `\equals{T,S}(c, \dv{T}("true"))`, is not wrapped: it is written `\and{S}(Q, L)`, the two
 * operands' own bytes exchanged (`requires-moved-first`). `\and` denotes intersection, which is
 * commutative, so the side denotes what it did. A left side already `\and{S}(Q, L)` is left as is
 * (`requires-first`). Any other conjunction in a left side is wrapped as a whole. A side already
 * `\and{S}(\top{S}(), φ)` (two operands, `\top` at the rewrite's sort first) is left as is and
 * reported `already-wrapped`, so a second run changes nothing. Claims and axioms with no rewrite
 * are untouched. Only the inserted or exchanged bytes differ from the input.
 * Throws where the text does not parse, and where an axiom holds a `\rewrites` off its spine
 * (which patterns are rule sides is then not determined), naming the module and sentence.
 */
export function wrapRewriteSides(definitionText: string): KoreFormRewrite<KoreRewriteWrap> {
  return JSON.parse(wrapRewriteSidesNative(definitionText)) as KoreFormRewrite<KoreRewriteWrap>
}

/**
 * A named matching-logic identity a form rewrite applied (k-rust-kore's `form_rewrites::Identity`,
 * where each is argued):
 * - `top-argument-fresh-variable`: `c(…, \top{S}(), …)` ≡ `∃V:S. c(…, V, …)`, `V` fresh, written
 *   free on a rule's left side (kk:t124: `\top` at an argument denotes every element);
 * - `and-top-left-unit`: `\and{S}(\top{S}(), φ)` ≡ `φ`; `and-top-right-unit`: `\and{S}(φ, \top{S}())` ≡ `φ`;
 * - `membership-as-pattern`: `\in{S, R}(X, P)` ≡ `\in{S, R}(X, \and{S}(P, X))`, `X` an element variable;
 * - `unapplied-alias-dropped`: an alias that no pattern applies is dropped.
 */
export type KoreIdentity =
  | 'top-argument-fresh-variable'
  | 'and-top-left-unit'
  | 'and-top-right-unit'
  | 'membership-as-pattern'
  | 'unapplied-alias-dropped'

/** One place a form rewrite applied a named identity. */
export interface KoreIdentityApplied {
  module: string
  /** The sentence's index among the module's sentences in the input, from 0, every kind counted. */
  sentence: number
  identity: KoreIdentity
  /** The identity as an equation. */
  statement: string
  /** The sort at which it applied, as KORE writes it. */
  sort: string
  /** The variable written (`V:S`), the alias dropped, or null for a unit law. */
  name: string | null
}

/**
 * The KORE definition `definitionText` with each `\top{S}()` argument of an application on a
 * rule's left side written as a fresh element variable (`top-argument-fresh-variable`), and each
 * two-operand `\and` with a `\top` operand at such an argument written as its other operand
 * (`and-top-left-unit`, `and-top-right-unit`). Right sides, equations, predicates and the sides'
 * own `\and`s are not touched; only the changed bytes are new.
 */
export function nameLeftSideTops(definitionText: string): KoreFormRewrite<KoreIdentityApplied> {
  return JSON.parse(nameLeftSideTopsNative(definitionText)) as KoreFormRewrite<KoreIdentityApplied>
}

/**
 * The KORE definition `definitionText` with the bare `\in{S, R}(…)` that ends a function equation's
 * argument conjunction written `\and{R}(\in{S, R}(…), \top{R}())` (`and-top-right-unit`).
 */
export function terminateEquationArguments(definitionText: string): KoreFormRewrite<KoreIdentityApplied> {
  return JSON.parse(terminateEquationArgumentsNative(definitionText)) as KoreFormRewrite<KoreIdentityApplied>
}

/**
 * The KORE definition `definitionText` with each `\in{S, R}(X, P)` conjunct of a function
 * equation's arguments, `X` an element variable named on the equation's right or in its requires,
 * written `\in{S, R}(X, \and{S}(P, X))` (`membership-as-pattern`).
 */
export function bindMembershipVariables(definitionText: string): KoreFormRewrite<KoreIdentityApplied> {
  return JSON.parse(bindMembershipVariablesNative(definitionText)) as KoreFormRewrite<KoreIdentityApplied>
}

/**
 * The KORE definition `definitionText` without each alias declaration that holds a `\mu`, `\nu`
 * or `\next` and that no pattern of the text or of `also` (pattern texts read with it, such as a
 * start) applies (`unapplied-alias-dropped`). Throws where a pattern of `also` does not parse.
 */
export function dropUnappliedAliases(definitionText: string, also: string[]): KoreFormRewrite<KoreIdentityApplied> {
  return JSON.parse(dropUnappliedAliasesNative(definitionText, also)) as KoreFormRewrite<KoreIdentityApplied>
}

/**
 * The KORE definition `definitionText` with `hasDomainValues{}()` added at the end of the
 * attribute list of each sort declaration that carries a `hook` attribute and no `hasDomainValues`
 * one. A hooked sort's domain values are keyed on its hook (kk:t405-hook-attribute D), so the
 * attribute adds no sentence there. A sort with no `hook` attribute, whatever its keyword, is never
 * touched: there kk:t440-hookless-token-dv leaves open what the attribute states. Only the inserted
 * bytes are new. Throws where the text does not parse.
 */
export function addHasDomainValues(definitionText: string): KoreFormRewrite<KoreDomainValuesAdded> {
  return JSON.parse(addHasDomainValuesNative(definitionText)) as KoreFormRewrite<KoreDomainValuesAdded>
}

/**
 * One sentence `addKPrelude` wrote, or (kind `reused`) one of the case equal to a sentence it
 * would have written, which it did not write.
 */
export interface KoreSentenceAdded {
  module: string
  /** Its index among the module's sentences in the text written, from 0, every kind counted. */
  sentence: number
  kind: 'sort' | 'symbol' | 'axiom' | 'reused'
  /** The name it declares; `null` for the axiom. */
  name: string | null
}

/**
 * The one-module KORE definition `definitionText` with the declarations of `SortK`, `SortKItem`
 * and `inj` (with `sortInjection{}()`) and `inj`'s axiom written at the start of its module, each
 * exactly as the KORE prelude krust emits has it, in that prelude's order. A sentence the case
 * already holds (equal as a KORE sentence, attributes in the same order) is not written again and
 * is reported `reused`; a case's declaration of `inj`, `kseq`, `dotk`, `SortK` or `SortKItem` is
 * accepted only as its one declaration of that name, equal to the prelude's. So each declaration
 * written declares a name the case does not, each name is declared once, and the axiom carries
 * `simplification{}()` (a claim, no sentence of the theory, kk:t217-simp-ens): every model of the
 * case extends to one of the text. The case's sentences move later by the number written: take
 * sentence positions from the text written. Only the inserted bytes are new; when nothing is
 * written the text is unchanged. Throws where the text does not parse, has other than one module,
 * or declares one of those names otherwise (naming each with its sentences).
 */
export function addKPrelude(definitionText: string): KoreFormRewrite<KoreSentenceAdded> {
  return JSON.parse(addKPreludeNative(definitionText)) as KoreFormRewrite<KoreSentenceAdded>
}

/** The name of the hypothesis `markFreeConstructors` takes. */
export const FREE_CONSTRUCTOR_HYPOTHESIS = 'every-non-function-symbol-is-a-free-constructor'

/** One symbol declaration `markFreeConstructors` marked a free constructor. */
export interface KoreConstructorMarked {
  module: string
  /** The declaration's index among the module's sentences, from 0, every kind counted. */
  sentence: number
  /** The symbol's name. */
  symbol: string
  /**
   * The attributes added, in the order written: those of `constructor`, `functional` and
   * `injective` the declaration lacked, `constructor` always first.
   */
  marks: Array<'constructor' | 'functional' | 'injective'>
  /** The hypothesis the marks take. */
  hypothesis: typeof FREE_CONSTRUCTOR_HYPOTHESIS
}

/**
 * One symbol declaration marked neither function nor constructor that `markFreeConstructors`
 * left so: a mark of its own shows its applications are evaluated, or its result sort carries a
 * sort hook, which fixes that sort's elements, whatever other attributes it carries.
 */
export interface KoreSymbolLeft {
  module: string
  /** The declaration's index among the module's sentences, from 0, every kind counted. */
  sentence: number
  /** The symbol's name. */
  symbol: string
  /**
   * What shows it: `hooked-symbol` (the keyword), the name of an attribute of its own (`hook`,
   * `sortInjection`, `anywhere`, `assoc`, `comm`, `idem`, `unit`, `macro`, `macro-rec`, `alias`,
   * `alias-rec`), or `result-sort-hook` (its result sort's `hook` attribute).
   */
  mark: string
  /** Why it is left, in words, naming the symbol (and for `result-sort-hook` the sort and hook). */
  reason: string
}

/**
 * What `markFreeConstructors` wrote. Unlike `KoreFormRewrite`, the text need not mean what the
 * input means: `hypothesis` is `FREE_CONSTRUCTOR_HYPOTHESIS` exactly when `applied` is not empty,
 * and then an answer on `text` holds under that hypothesis; `null` means `text` is the input.
 */
export interface KoreHypothesisRewrite {
  text: string
  hypothesis: typeof FREE_CONSTRUCTOR_HYPOTHESIS | null
  applied: KoreConstructorMarked[]
  /** Declarations still marked neither way; a backend running only marked symbols may refuse there. */
  left: KoreSymbolLeft[]
}

/**
 * The KORE definition `definitionText` with `constructor{}()`, `functional{}()` and
 * `injective{}()`, those of them it lacks and in that order, added at the end of the attribute
 * list of each symbol declaration that carries neither `function{}()` nor `constructor{}()` and
 * whose own marks show no evaluation. This does NOT keep the text's meaning: it takes the named
 * hypothesis "every non-function symbol is a free constructor" (`FREE_CONSTRUCTOR_HYPOTHESIS`),
 * and the result names it. The three marks state that one hypothesis: a free constructor's
 * application denotes exactly one element (`functional`), and distinct argument tuples give
 * distinct elements (`injective`). A declaration with the `hooked-symbol` keyword, or an attribute
 * `hook`, `sortInjection`, `anywhere`, `assoc`, `comm`, `idem`, `unit`, `macro`, `macro-rec`,
 * `alias` or `alias-rec`, is left and listed in `left`; one whose attributes are all `total`,
 * `functional`, `injective`, `cell` (kk:t759-cell-attribute: it states nothing of the symbol) or
 * marks of how it is written is marked. A second run marks nothing
 * and returns `hypothesis: null`. Only the inserted bytes are new. Throws, naming the sentence,
 * where the text does not parse, where an unmarked declaration carries an attribute the
 * classification does not know, and where a symbol to be marked heads an operand of an `\equals`
 * on an axiom's spine (the text equates its applications, so the hypothesis would contradict it);
 * an equation whose other operand is headed by a `function` symbol, or one left, is about that
 * symbol's value and refuses nothing.
 */
export function markFreeConstructors(definitionText: string): KoreHypothesisRewrite {
  return JSON.parse(markFreeConstructorsNative(definitionText)) as KoreHypothesisRewrite
}

/** One mark or axiom `kompileShape` added. */
export interface KoreShapeAdded {
  module: string
  /**
   * The index, among the module's sentences in the text written, of the sentence it is in (a mark
   * or attribute, at a sentence of the input, which keeps its index) or is (a new axiom, after the
   * module's last sentence).
   */
  sentence: number
  /**
   * The constructor or total function it is about, `inj` for the injection composition axiom;
   * `null` for a no-junk axiom, which is about a sort.
   */
  symbol: string | null
  /** The other constructor of a no-confusion axiom; otherwise `null`. */
  other: string | null
  /**
   * The constructor's sort, or the no-junk axiom's, as KORE writes it; `S3`, its result sort, for
   * the injection composition axiom.
   */
  sort: string
  /**
   * `injection-composition-axiom`: kompile's `inj{S2, S3}(inj{S1, S2}(T)) = inj{S1, S3}(T)`
   * `[simplification{}()]`, written where the text declares the sort injection;
   * `simplification-attribute`: that attribute added to the text's own composition axiom.
   * `assoc-axiom`, `idem-axiom`, `unit-axiom`: the law a function's `assoc{}()`, `idem{}()` or
   * `unit{}(u())` mark states (`f(f(K1, K2), K3) = f(K1, f(K2, K3))`, `f(K, K) = K`,
   * `f(K, u()) = K` and `f(u(), K) = K`); `assoc-attribute`, `idem-attribute`, `unit-attribute`:
   * that attribute added to the text's own law axiom.
   */
  added:
    | 'constructor-mark'
    | 'functional-mark'
    | 'injective-mark'
    | 'functional-axiom'
    | 'injectivity-axiom'
    | 'no-confusion-axiom'
    | 'no-junk-axiom'
    | 'functional-attribute'
    | 'constructor-attribute'
    | 'injection-composition-axiom'
    | 'simplification-attribute'
    | 'assoc-axiom'
    | 'idem-axiom'
    | 'unit-axiom'
    | 'assoc-attribute'
    | 'idem-attribute'
    | 'unit-attribute'
}

/** A sort with constructors or subsorts that `kompileShape` gave no no-junk axiom, and why. */
export interface KoreNoJunkSkipped {
  module: string
  sort: string
  /**
   * `domain-values`: a `hooked-sort`, or one carrying `hook`, `hasDomainValues` or `token`;
   * `dv-in-text`: the text writes a domain value of it; `not-declared`: the module does not
   * declare it. Its elements need not all be constructor applications.
   */
  reason: 'domain-values' | 'dv-in-text' | 'not-declared'
}

/**
 * Two axioms of the control `kompileShape` wrote that deny each other wherever the sorts they
 * quantify over are inhabited. `overload-vs-no-confusion`: the text's overload equation
 * `f(K0, inj(K1), …) = g(K0, K1, …)` of an anywhere symbol `f`, where its overload `g` is a
 * constructor of `f`'s sort, so the control also holds their no-confusion axiom, which denies the
 * equation as soon as each of `g`'s argument sorts has an element. Inhabitation is not tested, so
 * the report over-approximates.
 */
export interface KoreShapeContradiction {
  module: string
  /** The overload equation's index among the module's sentences, the same in input and output. */
  sentence: number
  /** `f`, the anywhere symbol. */
  symbol: string
  /** `g`, its overload, a constructor of `f`'s sort. */
  other: string
  /** `f`'s sort as KORE writes it. */
  sort: string
  kind: 'overload-vs-no-confusion'
}

/** What `kompileShape` wrote: a new control, and every mark and axiom it states beyond the input. */
export interface KoreShapeConversion {
  text: string
  applied: KoreShapeAdded[]
  skipped: KoreNoJunkSkipped[]
  /**
   * Each symbol marked neither function nor constructor, or anywhere symbol, whose result sort
   * carries a sort hook, left unmarked (mark `result-sort-hook`), in sentence order. No axiom is
   * written for it but its functional axiom where its declaration carries `functional{}()`.
   */
  left: KoreSymbolLeft[]
  /**
   * The control's contradicting axiom pairs, reported on every run, a run on `kompileShape`'s own
   * output included (where `applied` is empty): a consumer must not take the control as consistent
   * before they are ruled on.
   */
  contradictions: KoreShapeContradiction[]
  /**
   * The readings of the input's attributes taken in what was added, each a catalogue reading id:
   * `['kk:t397-functional-attribute-alone#functional-axiom']` (functional{}() read as its
   * functional axiom (t397 default), the entry's default reading) exactly when `applied` names a
   * symbol of `left` (its functional axiom or that axiom's attribute), else `[]`.
   */
  readings: string[]
}

/**
 * The one-module KORE definition `definitionText` converted into the control kompile writes for
 * the same declarations, as far as their constructors and total functions go. This is a
 * conversion, not a rewrite keeping the input's meaning: the text written is a new control that
 * itself states each constructor's marks (`constructor{}()`, `functional{}()`, `injective{}()`)
 * and kompile's functional, injectivity, no-confusion and no-junk axioms for it, and for each
 * function marked `total{}()` (hooked or not) the `functional{}()` mark and kompile's functional
 * axiom, in declaration order with the constructors' (a function not marked total is left as it
 * is), so no hypothesis is taken beyond the t397 default reading, which `readings` records where
 * a symbol left at a hooked sort gets the functional axiom its own `functional{}()` states;
 * `applied` lists every mark and axiom added. A constructor is a symbol marked `constructor`, or
 * marked neither function nor constructor and carrying only attributes a free constructor is
 * consistent with. Every input byte is kept; new axioms follow the module's last sentence, and an
 * axiom the text already states (same parameters and pattern) is given kompile's attribute rather
 * than written again, so a second run adds nothing. A sort that may hold other elements gets no
 * no-junk axiom and is listed in `skipped`. The sort injection `symbol inj{From, To}(From) : To
 * [sortInjection{}()]` is shaped as kompile shapes it: the subsort relation is the one the text's
 * subsort axioms (`[subsort{A, B}()]`, kompile's form) state, the injection composition axiom is
 * written, and a sort's no-junk axiom also takes `\exists{S}(Val:A, inj{A, S}(Val:A))` for each
 * sort `A` below it in the relation's transitive closure (a sort with subsorts and no constructor
 * gets one too). Throws, naming the sentence, where the text has other than one module, declares
 * a symbol of another class (`hooked-symbol`, `hook`, `anywhere`, `assoc`, `comm`, `idem`,
 * `unit`, `macro`, `alias` ...), a `sortInjection` symbol declared otherwise, an attribute the
 * classification does not know or a constructor with sort parameters, equates a constructor's
 * applications in an axiom's `\equals` (which the added axioms would contradict), writes a
 * `subsort` attribute on another axiom than kompile's subsort axiom, states a subsort cycle,
 * applies `inj` at a pair outside the closure, or names a constructor as the overloading symbol of
 * a `symbol-overload`. Each kept overload equation whose overload is a constructor of the anywhere
 * symbol's sort is listed in `contradictions`. Run it before `addKPrelude`.
 */
export function kompileShape(definitionText: string): KoreShapeConversion {
  return JSON.parse(kompileShapeNative(definitionText)) as KoreShapeConversion
}

/** One reason of `kompileBoundary`'s verdict: the sentence it is at and the clause. */
export interface KoreBoundaryReason {
  module: string
  /**
   * The sentence's index among the module's sentences, from 0, every kind counted (for a fact,
   * the symbol's declaration); `null` only for `main-module-absent`.
   */
  sentence: number | null
  /**
   * Outside clauses: `unstated-fact` (a fact a ground step relies on is neither written nor
   * stated by an attribute under its decided default), `equated-constructor` (an equation
   * equates a symbol whose `constructor{}()` states its no confusion), `overload-vs-no-confusion`,
   * `recursive-alias-applied` (an axiom applies an alias reached again from its own right side,
   * kk:t481-recursive-alias; symbols: the alias).
   * Unjudged clauses (a limit of the checker, never outside): `unread-axiom`,
   * `alias-expansion-unread` (an axiom's alias expansion stops at a construct it does not read;
   * symbols: the alias, then the construct), `fact-in-unread-axiom`, `one-value-at-some-instances`, `law-on-constructor`,
   * `unit-shape-open` (a unit attribute at a declaration of a shape kk:t100-ctor-unit (2) leaves open),
   * `variant-beside-unit-law` (kk:t833's parametric variant beside its symbol's unit law; symbols: the law's symbol),
   * `overload-member-fact` (an overload member's fact no written sentence states; kk:t407 may),
   * `no-junk-unstated` (symbols: the sort, then its symbols without `constructor{}()`),
   * `no-junk-omits-constructor`, `injection-not-unique`, `subsort-axiom-not-injection`,
   * `injection-off-relation` (symbols: the injection and its two sorts), `subsort-cycle`,
   * `injections-meet-unruled` (the sort and its two subsorts), `no-junk-omits-subsort`,
   * `evaluated-fact-unstated` (an anywhere symbol's fact at the arguments its equations leave),
   * `many-valued-right-side` (the head and the connective), `main-module-absent`,
   * `import-absent`.
   */
  clause: string
  /** For `unstated-fact`, `fact-in-unread-axiom` and `evaluated-fact-unstated`: the fact; else `null`. */
  fact: 'one-value' | 'one-way' | 'apart' | null
  /**
   * For `unread-axiom`: its form, `overload`, `unmarked-equation`, or the
   * connective at its top followed by its spine equation's left connective
   * (`implies>equals(ceil)`); else `null`.
   */
  form: string | null
  /**
   * The symbols it is about: the symbol (and, for `apart`, the other); the equated constructor;
   * the overload's two. A `fact-in-unread-axiom` ends with the unread axiom as `module#index`.
   */
  symbols: string[]
}

/** The boundary checker's verdict on a text (`kompileBoundary`). */
export interface KoreBoundary {
  /** Outside where `outside` is not empty, else unjudged where `unjudged` is not empty. */
  verdict: 'inside' | 'outside' | 'unjudged'
  outside: KoreBoundaryReason[]
  /** Listed whatever the verdict, also when it is outside. */
  unjudged: KoreBoundaryReason[]
  /**
   * Each sentence set aside as a repair: a registered erratum (t35, t100, t446), matched as the
   * sentence's aliases expand it, by its catalogue id, or `t493-same-head-anywhere`, an anywhere equation whose sides one anywhere symbol heads.
   */
  repairs: { module: string; sentence: number; entry: string }[]
  /** The modules reached from the main module, in the order the text writes them. */
  scope: string[]
  /**
   * The injection facts the settled conventions alone state: the pairs of the written subsort
   * relation, closed under transitivity (kk:t399-inj-coherence-convention: the injection is
   * one-to-one at each), and the constructor and subsort pairs kk:t401-inj-ctor-distinct states
   * apart, and what kk:t818-kore-anywhere-apart's decided default (congruence-apart) states
   * of evaluated anywhere symbols: the pairs with a constructor or an injected subsort apart
   * by root class, the pairs of one root class the congruence rules, and the symbols whose
   * one way it rules; and the overload members' facts kk:t407-overload-uncovered's decided
   * default states at the families its closure test reads as closed under meets.
   */
  conventions: {
    subsortPairs: number
    apartByT401: number
    t818: { apartByClass: number; apartByCongruence: number; oneWay: number }
    statedByT407: number
  }
}

/**
 * Whether the part of the KORE definition `definitionText` reached from `mainModule` by its
 * imports is inside the boundary where kore.k owes values, as far as k-rust-kore's checker
 * reads it (`kore::boundary`): `inside`, `outside` for a failed clause of the
 * decided boundary, or `unjudged` where the checker does not read the whole scope. The ground
 * start clause is the caller's: a definition carries no start. Throws where the text does not
 * parse.
 */
export function kompileBoundary(definitionText: string, mainModule: string): KoreBoundary {
  return JSON.parse(kompileBoundaryNative(definitionText, mainModule)) as KoreBoundary
}

/** A fact k-rust-kore's stated-fact reader recognises an axiom as (`statedFactAxioms`). */
export interface KoreStatedFact {
  /**
   * `one-value`: the symbol has one value at every argument, at every instance; `one-value-at`:
   * the same at the instances `instance` gives only; `apart`: the two symbols share no element;
   * `one-way`: the symbol is injective ("no confusion, same constructor").
   */
  form: 'one-value' | 'one-value-at' | 'apart' | 'one-way'
  /** The one symbol, or for `apart` the two in the order the axiom writes them. */
  symbols: string[]
  /**
   * For `one-value-at` only: the sort arguments the axiom applies the symbol at, each printed as
   * KORE; the axiom's sort variables in them stand for any sort.
   */
  instance?: string[]
}

/** One axiom of `statedFactAxioms`. */
export interface KoreStatedFactAxiom {
  module: string
  /** Its index among the module's sentences, from 0, every kind counted. */
  sentence: number
  /** What the stated-fact reader recognises it as; `null` where none. */
  fact: KoreStatedFact | null
  /** The catalogue entry ruling it a compiler erratum (no fact then); `null` where none. */
  erratum: string | null
  /** The named silence it stands at (no fact then); `null` where none. */
  silence: { entry: string; point: string } | null
}

/**
 * Each axiom of the KORE definition `definitionText` that holds no `\rewrites` (so not a rule's),
 * in module and sentence order, with what k-rust-kore's stated-fact reader
 * (`kore::stated_facts::stated_fact`, the one the backend's load reads facts with) recognises it
 * as, read in the whole text. An axiom carrying `simplification{}()` states no fact. Throws where
 * the text does not parse.
 */
export function statedFactAxioms(definitionText: string): KoreStatedFactAxiom[] {
  return JSON.parse(statedFactAxiomsNative(definitionText)) as KoreStatedFactAxiom[]
}

/** An end the LLVM backend wrote, read by `normalizeLlvmEnd`. */
export interface LlvmEnd {
  /**
   * The finals the end denotes the union of, each a KORE JSON v1 document, each once, in one order
   * (k-rust's pattern order), as krust's own answer gives its `finals`.
   */
  finals: string[]
  /** Each Float domain value written in another text than its canonical one, once per sort and text. */
  floats: { sort: string; written: string; canonical: string }[]
}

/**
 * The end `endText`, one KORE pattern as the LLVM backend writes a search's end (nothing before
 * or after it), of the case whose KORE definition is `definitionText`, as the set of finals it
 * denotes: the operands of an `\or{SortGeneratedTopCell{}}` (nested ones too), else the end itself,
 * each once in one order; each `\dv` at a sort the definition declares with
 * `hook{}("FLOAT.Float")` written in its value's canonical text (`0.15000000000000000e4` and
 * `1500.0p53x11` are one), every other `\dv` as written. The finals are not put in the normal form
 * of a conditioned end: `KoreDefinition.normalizeEnd` takes that on both sides of a comparison.
 * `sort`, when given, is the end's sort (the start's): the backend writes `(null)` for a final's
 * own sort (a `\dv`'s sort, an injection's target), and every final of a search from a start at a
 * sort is at that sort, so such a final is read at `sort`.
 * Throws, naming why, where the definition or the end does not parse, a `\dv` is at a sort the
 * definition does not declare, a Float `\dv` has no canonical text, or a `(null)` is no final's
 * own sort or no `sort` is given.
 */
export function normalizeLlvmEnd(definitionText: string, endText: string, sort?: KoreSort): LlvmEnd {
  return JSON.parse(
    normalizeLlvmEndNative(definitionText, endText, sort === undefined ? undefined : JSON.stringify(sort)),
  ) as LlvmEnd
}

/**
 * `normalizeLlvmEnd` with each Float `\dv` in kore.k's spelling of its value (`koreKFloatText`,
 * `1500.0p53x11`) instead of its canonical text; `floats[].canonical` holds that spelling. A NaN
 * or an infinity is kept as written (one NaN text would erase a computed NaN's sign, the open
 * point float-nan-sign-after-negation, decided rest); an above-range literal is written as its own
 * rational's exact decimal and `pNxM`. Throws as `normalizeLlvmEnd` does, and where a Float `\dv`
 * is unreadable.
 */
export function normalizeLlvmEndKoreSpelling(definitionText: string, endText: string, sort?: KoreSort): LlvmEnd {
  return JSON.parse(
    normalizeLlvmEndKoreSpellingNative(definitionText, endText, sort === undefined ? undefined : JSON.stringify(sort)),
  ) as LlvmEnd
}

/**
 * kore.k's spelling of the Float value a literal names (`koreKFloatText`), or why it writes none:
 * `nan` and `infinity` are left raw (one NaN text would erase a computed NaN's sign, the open point
 * float-nan-sign-after-negation, decided rest; which value an infinity token names is open in
 * kore.k), and `unreadable` has no canonical Float text. An above-range literal is a `text`: its own
 * rational's exact decimal, unrounded, and `pNxM` (`1.0e39f` gives `1` and 39 zeros, then
 * `.0p24x8`).
 */
export type KoreKFloatText =
  | { text: string }
  | { refused: 'nan' | 'infinity' | 'unreadable'; reason: string }

/**
 * kore.k's spelling of the value of the Float literal `literal` (a `\dv`'s string, suffix
 * included): the value's exact decimal expansion, an integer part, `.`, and its fractional digits
 * (`0` for an integer), `-` before a negative value, `0.0` and `-0.0` for the zeros, and the suffix
 * `pNxM` in every format (`1.5e3` gives `1500.0p53x11`, `0.1f` gives
 * `0.100000001490116119384765625p24x8`). The value is read as krust's canonical Float text reads
 * the literal. Never throws: a literal it writes no text for gives `{ refused, reason }`.
 */
export function koreKFloatText(literal: string): KoreKFloatText {
  return JSON.parse(koreKFloatTextNative(literal)) as KoreKFloatText
}

/** A term in canonical form (`RunnableDefinition.canonicalTerm`). */
export interface CanonicalTerm {
  /** The canonical term as textual KAST: equal texts, equal terms by the collection laws. */
  text: string
  /** The canonical term as typed KAST JSON v4. */
  kast: Kast
  /** The KORE pattern the term denotes, its collections ordered, printed. */
  kore: string
}
