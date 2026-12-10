import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import test from 'node:test'

import {
  compileBackend,
  compileDefinition,
  compileFrontend,
  createBackend,
  createFrontendFromJson,
  default as init,
  formatKoreDefinition,
  parseKast,
  parseKore,
  parseProgram,
  printKast,
  printKore,
  runFuzzCampaign,
} from '../dist/index.js'

const bytes = readFileSync(new URL('../generated/bindings_bg.wasm', import.meta.url))
await init(bytes)

const backendDefinition = String.raw`[]
module MAIN
  sort SortS{} []
  alias weakExistsFinally{A}(A) : A where weakExistsFinally{A}(@X:A) := @X:A []
  symbol a{}() : SortS{} [constructor{}()]
  symbol b{}() : SortS{} [constructor{}()]
  symbol c{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(a{}(), \top{SortS{}}()),
    \and{SortS{}}(b{}(), \top{SortS{}}())
  ) [label{}("a-to-b")]
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(b{}(), \top{SortS{}}()),
    \and{SortS{}}(c{}(), \top{SortS{}}())
  ) [label{}("b-to-c")]
  claim{} \implies{SortS{}}(
    \and{SortS{}}(\top{SortS{}}(), a{}()),
    weakExistsFinally{SortS{}}(\and{SortS{}}(c{}(), \top{SortS{}}()))
  ) [label{}("reaches-c")]
endmodule []`

test('exposes a simplification budget diagnostic on its execution leaf', () => {
  const definitionKore = readFileSync(
    new URL('../../k-rust/tests/fixtures/execution-budget.kore', import.meta.url),
    'utf8',
  )
  const backend = createBackend({ definitionKore, moduleName: 'MAIN' })
  const leaf = backend.execute({ state: parseKore('start{}()').kore, maxSimplificationIterations: 3 }).leaves[0]
  assert.deepEqual(leaf.diagnostics, [
    { kind: 'simplification-budget-exhausted', limit: 3, subject: 'term' },
  ])
})

test('exposes the diagnostic on only the branch candidate that emitted it', () => {
  const definitionKore = readFileSync(
    new URL('../../k-rust/tests/fixtures/execution-candidates.kore', import.meta.url),
    'utf8',
  )
  const backend = createBackend({ definitionKore, moduleName: 'MAIN' })
  const leaf = backend.execute({
    state: parseKore('start{}()').kore,
    maxSimplificationIterations: 3,
    stopAtBranch: true,
  }).leaves[0]
  assert.equal(leaf.reason, 'branch')
  assert.equal(leaf.diagnostics, undefined)
  assert.deepEqual(
    leaf.candidates.find(({ label }) => label === 'to-g').diagnostics,
    [{ kind: 'simplification-budget-exhausted', limit: 3, subject: 'term' }],
  )
  assert.equal(leaf.candidates.find(({ label }) => label === 'to-b').diagnostics, undefined)
})

const termExhausted = [{ kind: 'simplification-budget-exhausted', limit: 3, subject: 'term' }]
// The fixture's KORE carries no source or location attributes, so a rule's origin is only its
// sentence: its index among all of MAIN's sentences (the sort, nine symbols, then the axioms).
const sentenceIndex = { 'norm-c': 11, 'check-ok': 12 }
const conditionExhausted = (ruleId) => [
  { kind: 'simplification-budget-exhausted', limit: 3, subject: 'predicates' },
  {
    kind: 'rule-condition-unsimplified',
    ruleId,
    origin: { source: null, location: null, sentence: { module: 'MAIN', index: sentenceIndex[ruleId] } },
    limit: 3,
  },
]
const ending = (entries, field, symbol) =>
  entries.find((entry) => JSON.stringify(entry[field]).includes(`"name":"${symbol}"`))

test('exposes each search state, witness and match its own diagnostics', () => {
  const definitionKore = readFileSync(
    new URL('../../k-rust/tests/fixtures/search-diagnostics.kore', import.meta.url),
    'utf8',
  )
  const backend = createBackend({ definitionKore, moduleName: 'MAIN' })
  const search = { state: parseKore('start{}()').kore, maxSimplificationIterations: 3 }
  const states = backend.search(search).states.map((state) => ({ state }))
  assert.deepEqual(ending(states, 'state', 'g').state.diagnostics, termExhausted)
  assert.equal(ending(states, 'state', 'b').state.diagnostics, undefined)
  assert.deepEqual(ending(states, 'state', 'c').state.diagnostics, conditionExhausted('norm-c'))
  const witnesses = backend.searchPaths(search).witnesses.map((witness) => ({ witness }))
  assert.deepEqual(ending(witnesses, 'witness', 'g').witness.diagnostics, termExhausted)
  assert.equal(ending(witnesses, 'witness', 'b').witness.diagnostics, undefined)

  const pattern = parseKore(
    '\\and{SortS{}}(X:SortS{}, \\equals{SortS{}, SortS{}}(check{}(X:SortS{}), ok{}()))',
  ).kore
  const matches = backend.searchPattern({ ...search, pattern }).matches
  assert.equal(ending(matches, 'state', 'b').state.diagnostics, undefined)
  assert.deepEqual(ending(matches, 'state', 'b').diagnostics, conditionExhausted('check-ok'))
  assert.deepEqual(ending(matches, 'state', 'c').state.diagnostics, conditionExhausted('norm-c'))
  assert.deepEqual(ending(matches, 'state', 'c').diagnostics, conditionExhausted('check-ok'))
  const pathMatches = backend.searchPatternPaths({ ...search, pattern }).matches
  assert.equal(ending(pathMatches, 'witness', 'b').witness.diagnostics, undefined)
  assert.deepEqual(ending(pathMatches, 'witness', 'b').diagnostics, conditionExhausted('check-ok'))
})

test('exposes the compiled rule catalog', () => {
  const backend = createBackend({ definitionKore: backendDefinition, moduleName: 'MAIN' })
  try {
    const catalog = backend.ruleCatalog()
    assert.deepEqual(backend.ruleCatalog('MAIN'), catalog)
    assert.deepEqual(
      catalog.filter((rule) => rule.kind === 'rewrite').map((rule) => rule.label),
      ['a-to-b', 'b-to-c'],
    )
    assert.ok(catalog.every((rule) => typeof rule.id === 'string'))
    assert.ok(catalog.every((rule) => Array.isArray(rule.origins)))
    assert.ok(catalog.every((rule) => typeof rule.sharedIdentity === 'boolean'))
  } finally {
    backend.free()
  }
})

// Without associativity or priorities, a+a+a has two well-sorted trees that denote different terms,
// add(a, add(a, a)) and add(add(a, a), a), so no sort decision can pick one. Both are rooted at
// add and differ at its two operands together, so the error names the ambiguity by those two
// subterms, each at its first character, with the readings each takes: a or add(a, a).
const additionAmbiguity = (prefix, first, second) => ({
  name: 'Error',
  message:
    `${prefix}Parsing ambiguity: the readings differ in 2 subterms.\n` +
    [first, second]
      .map(
        (at, index) =>
          `Subterm ${index + 1} at ${at}:\n` +
          '1: syntax Exp ::= "a" [symbol(a)]\n' +
          '    a(.KList)\n' +
          '2: syntax Exp ::= Exp "+" Exp [symbol(add)]\n' +
          '    add(a(.KList),a(.KList))',
      )
      .join('\n'),
})

test('compiles a portable definition into all KORE artifacts', () => {
  const compiled = compileDefinition({
    definition: `
      module MAIN
        syntax Int ::= r"[0-9]+" [token]
      endmodule
    `,
    moduleName: 'MAIN',
  })

  assert.match(compiled.definitionKore, /module MAIN/)
  assert.match(compiled.syntaxDefinitionKore, /module MAIN/)
  assert.equal(compiled.macrosKore, '\n')
  assert.deepEqual(compiled.diagnostics, [])
})

test('compiles unambiguous parametric applications portably', () => {
  const compiled = compileDefinition({
    definition: `
      module MAIN
        syntax Num ::= "one" [symbol(one)]
        syntax Box ::= "box(" Num ")" [function, symbol(box)]
        syntax {S} S ::= "same(" S ")" [symbol(same)]
        rule box(same(one)) => box(one)
      endmodule
    `,
    moduleName: 'MAIN',
  })
  assert.match(compiled.definitionKore, /Lblsame/)
  assert.deepEqual(compiled.diagnostics, [])
})

test('rejects a value-building parametric application at a token sort', () => {
  assert.throws(
    () =>
      compileDefinition({
        definition: `
          module MAIN
            syntax Int ::= r"[0-9]+" [token]
            syntax Box ::= "box(" Int ")" [function, symbol(box)]
            syntax {S} S ::= "same(" S ")" [symbol(same)]
            rule box(same(1)) => box(1)
          endmodule
        `,
        moduleName: 'MAIN',
      }),
    /the instance of `same`.*is at sort Int/,
  )
})

test('reports an ambiguous rule by the two subterms its readings differ in', () => {
  assert.throws(
    () =>
      compileDefinition({
        definition: `
          module MAIN
            syntax Exp ::= "a" [symbol(a)] | Exp "+" Exp [symbol(add)]
            rule a+a+a => a
          endmodule
        `,
        moduleName: 'MAIN',
      }),
    additionAmbiguity('definition.k:4:18: could not parse rule in module "MAIN": ', '4:18', '4:20'),
  )
})

test('folds binary64 Float constants in the portable build', () => {
  // The constant fold computes a FLOAT application through the backend's evaluation entry in
  // every build, so the portable package writes the value a run computes: 0.1 + 0.2 in binary64.
  const compiled = compileDefinition({
    definition: String.raw`
      module MAIN
        syntax Float [hook(FLOAT.Float)]
        syntax Float ::= r"[0-9]+\\.[0-9]+" [token]
        syntax Float ::= "add(" Float "," Float ")" [function, hook(FLOAT.add), symbol(addFloat)]
        syntax Float ::= "result" [function, symbol(result)]
        rule result => add(0.1, 0.2)
      endmodule
    `,
    moduleName: 'MAIN',
  })
  assert.deepEqual(compiled.diagnostics, [])
  // The function rule's right-hand side, as the equation `result() = 3.0000000000000004e-01`.
  const rule = compiled.definitionKore.match(
    /\\equals\{SortFloat\{\},\s*R\}\(\s*Lblresult\{\}\(\),[^]*?\)\s*\)\s*\[/,
  )
  assert.ok(rule, 'the rule for result is emitted')
  assert.match(rule[0], /\\dv\{SortFloat\{\}\}\("3\.0000000000000004e-01p53x11"\)/)
  assert.doesNotMatch(rule[0], /LbladdFloat/)
})

test('executes the portable parser inside WebAssembly', () => {
  const parsed = parseProgram({
    definition: `
      requires "../base.k"
      module MAIN
        imports BASE
        syntax Exp ::= Int
      endmodule
    `,
    moduleName: 'MAIN',
    sort: 'Exp',
    program: '42',
    sourceName: 'definitions/nested/main.k',
    sources: {
      'definitions/base.k': `
        module BASE
          syntax Int ::= r"[0-9]+" [token]
        endmodule
      `,
    },
  })

  assert.equal(parsed.text, '#token("42","Int")')
  assert.equal(parsed.kast.term.node, 'KToken')
  assert.equal(parsed.kast.term.token, '42')
})

test('presents inferred parametric labels like reference kast', () => {
  const parsed = parseProgram({
    definition: `
      module MAIN
        syntax Int ::= r"[0-9]+" [token]
        syntax K ::= Int
        syntax {S} Int ::= "take(" S ")" [function, symbol(take)]
      endmodule
    `,
    moduleName: 'MAIN',
    sort: 'Int',
    program: 'take(1)',
    includePrelude: false,
  })

  assert.equal(parsed.text, 'take(#token("1","Int"))')
  assert.deepEqual(parsed.kast.term.label.params, [])
})

test('infers nested parametric applications portably', () => {
  const parsed = parseProgram({
    definition: `
      module MAIN
        syntax Int ::= r"[0-9]+" [token]
        syntax Box ::= "box(" Int ")" [symbol(box)]
        syntax {S} S ::= "same(" S ")" [symbol(same)]
      endmodule
    `,
    moduleName: 'MAIN',
    sort: 'Box',
    program: 'box(same(1))',
    includePrelude: false,
  })
  assert.equal(parsed.text, 'box(same(#token("1","Int")))')
  assert.deepEqual(parsed.kast.term.args[0].label.params, [])
})

test('reports an ambiguous program by the two subterms its readings differ in', () => {
  assert.throws(
    () =>
      parseProgram({
        definition: `
          module MAIN
            syntax Exp ::= "a" [symbol(a)] | Exp "+" Exp [symbol(add)]
          endmodule
        `,
        moduleName: 'MAIN',
        sort: 'Exp',
        program: 'a+a+a',
        includePrelude: false,
      }),
    additionAmbiguity('could not parse program as Exp with module "MAIN": ', '1:1', '1:3'),
  )
})

test('parses a program with the embedded prelude', () => {
  const parsed = parseProgram({
    definition: `
      module MAIN
        imports INT
        syntax Exp ::= Int | Exp "+" Exp [symbol(plus)]
      endmodule
    `,
    moduleName: 'MAIN',
    sort: 'Exp',
    program: '1 + 2',
    includePrelude: true,
  })
  assert.equal(parsed.text, 'plus(#token("1","Int"),#token("2","Int"))')
})

test('compiles a definition importing the embedded prelude to the native definition.kore', () => {
  // Shared with the Rust tests in src/lib.rs, which assert the same digests natively.
  const fixture = JSON.parse(
    readFileSync(new URL('./fixtures/prelude-int.json', import.meta.url), 'utf8'),
  )
  for (const backend of ['rust', 'llvm']) {
    const compiled = compileDefinition({
      definition: fixture.definition,
      moduleName: fixture.moduleName,
      backend,
      includePrelude: true,
    })
    const digest = createHash('sha256').update(compiled.definitionKore).digest('hex')
    assert.equal(digest, fixture.definitionKoreSha256[backend], backend)
  }
})

test('round-trips KAST and KORE through typed JSON', () => {
  const kast = parseKast('#token("x","Id")')
  assert.equal(printKast(kast.kast), kast.text)

  const kore = parseKore('X:S')
  assert.equal(printKore(kore.kore), kore.text)

  assert.match(
    formatKoreDefinition('[] module TEST sort S{} [] endmodule []'),
    /module TEST[\s\S]*sort S\{\}/,
  )
})

test('prints KAST text that reads back as the printed term', () => {
  for (const [source, text] of [
    ['``X~>foo(.KList)``=>Y', '``X~>foo(.KList)``=>Y'],
    ['X~>``foo(.KList)=>Y``', 'X~>``foo(.KList)=>Y``'],
    ['``X=>Y``=>Z', '``X=>Y``=>Z'],
    ['``X #as Y``=>Z', '``X #as Y``=>Z'],
  ]) {
    const parsed = parseKast(source)
    assert.equal(parsed.text, text)
    assert.equal(printKast(parsed.kast), text)
    assert.deepEqual(parseKast(printKast(parsed.kast)).kast, parsed.kast)
  }
  const rewrite = parseKast('``X~>foo(.KList)``=>Y').kast
  assert.equal(rewrite.term.node, 'KRewrite')
  assert.equal(rewrite.term.lhs.node, 'KSequence')

  const variable = parseKast('X').kast
  const sort = parseKast('#token("1","Int")').kast.term.sort
  assert.throws(
    () => printKast({ ...variable, term: { ...variable.term, sort } }),
    /variable X has sort Int/,
  )
  assert.throws(
    () => printKast({ ...variable, term: { ...variable.term, name: '@X' } }),
    /not readable as textual KAST/,
  )
})

test('runs portable backend operations and reports the SMT boundary', () => {
  const backend = createBackend({ definitionKore: backendDefinition, moduleName: 'MAIN' })
  const a = parseKore('a{}()').kore
  const c = parseKore('c{}()').kore

  assert.equal(backend.capabilities.smt, false)
  assert.equal(printKore(backend.execute({ state: a, maxDepth: 2 }).leaves[0].state), 'c{}()')
  assert.equal(printKore(backend.simplify({ state: a }).state), 'a{}()')
  assert.equal(printKore(backend.simplify({ state: a, readingMode: 'default' }).state), 'a{}()')
  const implication = backend.implies({ antecedent: c, consequent: c })
  assert.equal(implication.schemaVersion, 2)
  assert.equal(implication.status, 'valid')
  assert.equal(printKore(implication.condition.predicate), '\\top{SortS{}}()')
  assert.equal(printKore(implication.condition.substitution), '\\top{SortS{}}()')
  assert.equal(printKore(implication.condition.witnesses), '\\top{SortS{}}()')
  assert.equal(backend.prove({ claim: 'reaches-c' }).status, 'proven')
  assert.throws(
    () => backend.getModel({ state: parseKore('\\top{SortS{}}()').kore }),
    /no Z3|SMT-enabled native build/i,
  )
  assert.throws(
    () => backend.execute({ state: a, stepTimeoutMs: 10 }),
    /monotonic clock|step timeouts/i,
  )
  backend.free()
})

test('searches and observes the persistent portable backend graph', () => {
  const backend = createBackend({ definitionKore: backendDefinition, moduleName: 'MAIN' })
  const a = parseKore('a{}()').kore
  const c = parseKore('c{}()').kore

  assert.equal(backend.capabilities.search, true)
  assert.equal(backend.capabilities.observation, true)

  const states = backend.search({ state: a, searchType: 'final' })
  assert.equal(states.schemaVersion, 1)
  assert.equal(states.modality, 'state-set')
  assert.equal(states.states.length, 1)
  assert.equal(printKore(states.states[0].state), 'c{}()')

  const paths = backend.searchPaths({ state: a, searchType: 'final' })
  assert.equal(paths.modality, 'path-set')
  assert.deepEqual(
    paths.witnesses[0].id.map(({ rule }) => rule),
    ['a-to-b', 'b-to-c'],
  )

  const pattern = backend.searchPattern({ state: a, pattern: c })
  assert.equal(pattern.matches.length, 1)
  assert.equal(pattern.modality, 'state-set')
  const patternPaths = backend.searchPatternPaths({ state: a, pattern: c })
  assert.equal(patternPaths.matches.length, 1)
  assert.equal(patternPaths.modality, 'path-set')

  const observed = backend.searchObserved(
    { state: a },
    { rules: ['a-to-b'] },
  )
  assert.equal(observed.states[0].branch.length, 2)
  assert.deepEqual(
    observed.states[0].observations.map(({ id }) => id.rule),
    ['a-to-b'],
  )
  assert.equal(backend.executeObserved({ state: a }).leaves[0].observations.length, 2)
  assert.equal(backend.execute({ state: a }).modality, 'state-set')
  assert.equal(
    backend.executeObserved({ state: a, resultModality: 'path-set' }).modality,
    'path-set',
  )
  assert.equal(backend.capabilities.coverage, true)
  assert.equal(backend.capabilities.smtUnknowns, true)
  assert.equal(backend.execute({ state: a }).coverage, undefined)
  assert.deepEqual(backend.execute({ state: a, collectCoverage: true }).coverage, {
    applied: ['a-to-b', 'b-to-c'],
    matched: ['a-to-b', 'b-to-c'],
  })

  assert.throws(() => backend.search({ state: a, schemaVersion: 99 }), /schema version 99/)
  assert.throws(() => backend.search({ state: a, maxDeph: 1 }), /unknown field.*maxDeph/i)
  backend.free()
})

// Rust's default 1 MiB wasm32 stack traps on this program from about 920 levels when it is
// parsed in the dev module CI tests (960 in a release one); the module's 8 MiB stack holds the
// depth below, which stays under the engine's own call-stack limit at Node's default (about
// 1,800 levels). Simplification is not tested here: in the dev module the engine's call stack
// binds it at about 390 nested calls whatever the linear stack. docs/backend-port.md, "Stack
// bounds".
test('parses a program deeper than a 1 MiB stack holds', () => {
  const definition = `
    module TICKS
      syntax Pgm ::= "tick" Pgm [function, symbol(tick)] | "done" [symbol(done)]
      rule tick P => P
    endmodule
  `
  const statements = 1400
  const parsed = parseProgram({
    definition,
    moduleName: 'TICKS',
    sort: 'Pgm',
    program: `${'tick '.repeat(statements)}done`,
    includePrelude: false,
  })
  let term = parsed.kast.term
  let ticks = 0
  while (term.label.name === 'tick') {
    ticks += 1
    term = term.args[0]
  }
  assert.equal(ticks, statements)
  assert.equal(term.label.name, 'done')
})

test('compileBackend compiles and creates a portable session', () => {
  const backend = compileBackend({
    definition: `module MAIN
      syntax State ::= "a" [function, symbol(a)] | "b" [symbol(b)]
      rule a => b
    endmodule`,
    moduleName: 'MAIN',
    includePrelude: false,
  })
  assert.equal(backend.capabilities.execution, true)
  assert.equal(backend.capabilities.smt, false)
  assert.equal(printKore(backend.simplify({ state: parseKore('Lbla{}()').kore }).state), 'Lblb{}()')
  backend.free()
})

const readFixture = name =>
  readFileSync(new URL(`../../k-rust-fuzz/tests/data/imp/${name}`, import.meta.url), 'utf8')
const SOLVER = 'none'

// The IMP campaign of the crate's own test (src/fuzz.rs): blind values for `x` and `y` of `le.imp`
// until one falsifies the claim that `r` ends as 1, which any `x > y` does.
const impCampaign = (campaign = {}) => ({
  definition: readFixture('imp.k'),
  moduleName: 'IMP',
  sourceName: 'imp.k',
  includePrelude: true,
  campaign: {
    program: {
      program: { name: 'le.imp', text: readFixture('le.imp'), 'start-sort': 'Pgm' },
      'config-vars': [],
    },
    holes: [
      { name: 'X', sort: 'Int', location: { kind: 'span', program: 'le.imp', find: 'x = 3;', literal: '3' } },
      { name: 'Y', sort: 'Int', location: { kind: 'span', program: 'le.imp', find: 'y = 5;', literal: '5' } },
    ],
    target: {
      kind: {
        kind: 'pattern',
        pattern: '<k> .K </k> <state> (#token("r", "Id") |-> R:Int) _:Map </state> requires R =/=Int 1',
        at: 'final',
      },
      'run-to-completion': false,
      'negated-property': true,
    },
    seed: '24301',
    identity: { 'k-rust-revision': 'binding-test' },
    budget: { cases: '64' },
    ...campaign,
  },
})

test('runs one fuzz campaign on IMP to a confirmed witness', () => {
  const { json, report } = runFuzzCampaign(impCampaign())
  assert.equal(report.schema, 'krust-fuzz-report')
  assert.equal(report.version, 18)
  assert.equal(report.identity.solver, SOLVER)
  assert.equal(report.identity.seed, '24301')
  assert.deepEqual(report.identity.budget, { cases: '64' })
  assert.equal(report.outcome.status, 'witness-found')
  const { witness } = report.outcome
  assert.equal(witness.label, 'property-failure')
  const [x, y] = (witness.shrunk ?? witness.first).holes.map(hole => BigInt(hole.value.int))
  assert.ok(x > y, `${x} > ${y}`)
  assert.deepEqual(report['engine-defects'], [])
  // The report is a function of the specification: a second call gives the same bytes.
  assert.equal(runFuzzCampaign(impCampaign()).json, json)
})

test('throws for a malformed campaign specification', () => {
  assert.throws(
    () => runFuzzCampaign(impCampaign({ options: { 'max-dept': 3 } })),
    /campaign\.options: unknown field `max-dept`/,
  )
  assert.throws(() => runFuzzCampaign(impCampaign({ seed: 7 })), /invalid type/)
})

test('refuses the safety limit and the solve proposer before compiling anything', () => {
  const unparsable = options => ({ ...options, definition: 'not a definition' })
  assert.throws(
    () => runFuzzCampaign(unparsable(impCampaign({ options: { 'safety-limit-ms': 1000 } }))),
    /^Error: campaign\.options\.safety-limit-ms: the per-case safety limit is not available in WebAssembly/,
  )
  assert.throws(
    () => runFuzzCampaign(unparsable(impCampaign({ proposers: { weights: { blind: 1, solve: 1 } } }))),
    /^Error: campaign\.proposers\.weights\.solve: the solve proposer is not available in WebAssembly/,
  )
})

const readCoin = name =>
  readFileSync(new URL(`../../k-rust-fuzz/tests/data/coin/${name}`, import.meta.url), 'utf8')
// k-rust's build identity: its version and the digest of the sources it was built from.
const BUILD_IDENTITY = /^\d+\.\d+\.\d+(-[0-9A-Za-z.-]+)?\+src\.[0-9a-f]{32}$/
const STACK_SIZE = null

// The differential campaign of the fuzz crate's own test: COIN against COIN-KILL, which adds the
// end N + 2 for N > 10, over the `3` of `flip(3)`.
const coinCampaign = () => ({
  definition: readCoin('coin.k'),
  moduleName: 'COIN',
  sourceName: 'coin.k',
  includePrelude: true,
  mutant: { definition: readCoin('coin-kill.k'), moduleName: 'COIN', sourceName: 'coin-kill.k', includePrelude: true },
  campaign: {
    program: { program: { name: 'flip.pgm', text: readCoin('flip.pgm'), 'start-sort': 'Pgm' }, 'config-vars': [] },
    holes: [{ name: 'N', sort: 'Int', location: { kind: 'span', program: 'flip.pgm', find: '3', literal: '3' } }],
    target: { kind: { kind: 'differential' }, 'run-to-completion': false, 'negated-property': false },
    proposers: { explicit: [{ N: { int: '10' } }] },
    seed: '7',
    identity: { 'k-rust-revision': 'binding-test' },
    budget: { cases: '64' },
  },
})

test('runs one differential fuzz campaign that kills a mutant', () => {
  const { report } = runFuzzCampaign(coinCampaign())
  assert.equal(report.identity.definitions.length, 2)
  assert.equal(report.outcome.status, 'witness-found')
  const { witness } = report.outcome
  const killing = witness.shrunk ?? witness.first
  assert.equal(killing.kill, 'added-end')
  assert.ok(BigInt(killing.holes[0].value.int) > 10n, killing.holes[0].value.int)
})

test('refuses a misspelt field inside a hole', () => {
  const options = impCampaign()
  options.campaign.holes[0].constraint = { range: { min: '0', max: '0' } }
  assert.throws(() => runFuzzCampaign(options), /unknown field `constraint`/)
})

test('refuses a misspelt option beside the campaign and in the mutant', () => {
  const options = impCampaign()
  options.syntaxModul = 'IMP-SYNTAX'
  assert.throws(() => runFuzzCampaign(options), /unknown field `syntaxModul`/)
  const coin = coinCampaign()
  coin.mutant.includePrelud = true
  assert.throws(() => runFuzzCampaign(coin), /unknown field `includePrelud`/)
})

test('names this build when the campaign gives no identity', () => {
  const options = impCampaign({ budget: { cases: '1' } })
  delete options.campaign.identity
  const { report } = runFuzzCampaign(options)
  assert.match(report.identity['k-rust-revision'], BUILD_IDENTITY)
  assert.equal(report.identity['thread-stack-size'], STACK_SIZE)
})

test('exposes purely observational provenance, nested closing-brace spans, and opt-in scanner layout', () => {
  const definition = `
    module BLOCKS
      syntax Id ::= r"[a-z]+" [token]
      syntax Stmt ::= Id
                    | "{" body:Stmts "}" [symbol(block)]
      syntax Stmts ::= NeList{Stmt, ""} [symbol(stmts)]
    endmodule
  `
  const source = '{ { x } }'
  const plain = parseProgram({ definition, moduleName: 'BLOCKS', sort: 'Stmt', program: source })
  const withProv = parseProgram({
    definition,
    moduleName: 'BLOCKS',
    sort: 'Stmt',
    program: source,
    includeProvenance: true,
  })
  const withBoth = parseProgram({
    definition,
    moduleName: 'BLOCKS',
    sort: 'Stmt',
    program: source,
    includeProvenance: true,
    includeLayout: true,
  })

  // Byte-for-byte invariance of KAST, diagnostics, and occurrences whether includeLayout is on or off.
  assert.equal(withProv.text, plain.text)
  assert.equal(JSON.stringify(withProv.kast), JSON.stringify(plain.kast))
  assert.equal(JSON.stringify(withProv.diagnostics), JSON.stringify(plain.diagnostics))
  assert.equal(withBoth.text, withProv.text)
  assert.equal(JSON.stringify(withBoth.kast), JSON.stringify(withProv.kast))
  assert.equal(JSON.stringify(withBoth.diagnostics), JSON.stringify(withProv.diagnostics))
  assert.equal(JSON.stringify(withBoth.provenance), JSON.stringify(withProv.provenance))
  assert.equal(plain.provenance, undefined)
  assert.equal(plain.layout, undefined)
  assert.equal(withProv.layout, undefined)

  // Exact byte spans on nested delimiters/closing braces + typed production/field identities.
  const { occurrences, productions } = withProv.provenance
  assert.deepEqual([occurrences[0].start, occurrences[0].end], [0, 9])
  const outerProd = productions[occurrences[0].production]
  assert.equal(outerProd.label.name, 'block')
  assert.equal(outerProd.fields[0].name, 'body')
  assert.equal(outerProd.fields[0].sort.name, 'Stmts')
  assert.ok(occurrences.some((occ) => occ.start === 2 && occ.end === 7))
  assert.ok(occurrences.some((occ) => occ.start === 4 && occ.end === 5))

  // Distinct layout observations for equal-width whitespace vs block comments vs line comments.
  const pairDef = `
    module PAIR
      syntax Id ::= r"[a-z]+" [token]
      syntax Pair ::= Id Id [symbol(pair)]
    endmodule
  `
  const ws = parseProgram({
    definition: pairDef,
    moduleName: 'PAIR',
    sort: 'Pair',
    program: 'a    b',
    includeLayout: true,
  }).layout
  const block = parseProgram({
    definition: pairDef,
    moduleName: 'PAIR',
    sort: 'Pair',
    program: 'a/**/b',
    includeLayout: true,
  }).layout
  const line = parseProgram({
    definition: pairDef,
    moduleName: 'PAIR',
    sort: 'Pair',
    program: 'a//x\nb',
    includeLayout: true,
  }).layout

  assert.equal(ws.complete, true)
  assert.equal(ws.observedExtent, 6)
  assert.equal(block.complete, true)
  assert.equal(block.observedExtent, 6)
  assert.equal(line.complete, true)
  assert.equal(line.observedExtent, 6)
  assert.notDeepEqual(ws.spans, block.spans)
  assert.notDeepEqual(ws.spans, line.spans)
  assert.notDeepEqual(block.spans, line.spans)
  assert.equal(block.patterns[block.spans[0].patterns[0]].builtinKind, 'block-comment')
  assert.equal(line.patterns[line.spans[0].patterns[0]].builtinKind, 'line-comment')
  assert.equal(ws.patterns[ws.spans[0].patterns[0]].builtinKind, 'whitespace')

  // Tied custom #Layout identities.
  const tiedDef = `
    module TIED
      syntax #Layout ::= r"[ ]+" | r"[ \\t]+"
      syntax Id ::= r"[a-z]+" [token]
      syntax Pair ::= Id Id [symbol(pair)]
    endmodule
  `
  const tied = parseProgram({
    definition: tiedDef,
    moduleName: 'TIED',
    sort: 'Pair',
    program: 'a   b',
    includeLayout: true,
  }).layout
  assert.equal(tied.complete, true)
  assert.equal(tied.spans.length, 1)
  assert.equal(tied.spans[0].tied, true)
  assert.deepEqual(tied.spans[0].patterns, [0, 1])
})

test('Frontend round-trips provenance-decorated typed KAST into backend execution', () => {
  const definition = `
    requires "domains.md"

    module ORIG-SYNTAX
      imports INT-SYNTAX
      syntax Exp ::= Int
                   | "{" Exp "}" [symbol(brace)]
    endmodule

    module ORIG
      imports ORIG-SYNTAX
      imports INT
      syntax LocatedExp ::= Exp
                          | origin(Int, Int, Exp) [symbol(origin)]
      configuration <k> $PGM:LocatedExp </k> <extra> $EXTRA:Int </extra> <out> 0 </out>
      rule <k> origin(S, E, brace(N:Int)) => .K </k>
           <extra> X:Int </extra>
           <out> _ => (S *Int 1000) +Int (E *Int 10) +Int N +Int X </out>
    endmodule
  `
  const frontend = compileFrontend({
    definition,
    moduleName: 'ORIG',
    syntaxModule: 'ORIG-SYNTAX',
    includePrelude: true,
  })
  try {
    assert.equal(frontend.mainModule, 'ORIG')
    assert.equal(frontend.syntaxModule, 'ORIG-SYNTAX')
    assert.equal(frontend.configurationVariables.PGM, 'LocatedExp')
    assert.equal(frontend.configurationVariables.EXTRA, 'Int')
    assert.ok(frontend.compiledDefinition()?.definitionKore.includes('module ORIG'))

    const parsed = frontend.parseProgram({
      sort: 'Exp',
      program: '  { 7 } ',
      includeProvenance: true,
      includeLayout: true,
    })
    const { start, end } = parsed.provenance.occurrences[0]
    assert.deepEqual([start, end], [2, 7])
    const decorated = {
      format: 'KAST',
      version: 4,
      term: {
        node: 'KApply',
        label: { node: 'KLabel', name: 'origin', params: [] },
        arity: 3,
        args: [
          { node: 'KToken', sort: { node: 'KSort', name: 'Int', params: [] }, token: String(start) },
          { node: 'KToken', sort: { node: 'KSort', name: 'Int', params: [] }, token: String(end) },
          parsed.kast.term,
        ],
      },
    }
    const extraKast = {
      format: 'KAST',
      version: 4,
      term: { node: 'KToken', sort: { node: 'KSort', name: 'Int', params: [] }, token: '100' },
    }
    const assembled = frontend.assembleConfiguration({
      program: { kast: decorated },
      variables: { EXTRA: { kast: extraKast } },
    })
    const backend = frontend.createBackend()
    try {
      const result = backend.execute({
        state: assembled.kore,
        startReadings: assembled.startReadings,
      })
      const printed = printKore(result.leaves[0].state)
      assert.match(printed, /\\dv\{SortInt\{\}\}\("2177"\)/)
    } finally {
      backend.free()
    }

    // Error paths: non-ground / matching-logic KAST, invalid bindings, sort with kast, io+stdin conflict.
    assert.throws(
      () =>
        frontend.assembleConfiguration({
          program: {
            kast: {
              format: 'KAST',
              version: 4,
              term: { node: 'KVariable', name: 'X', sort: { node: 'KSort', name: 'LocatedExp', params: [] } },
            },
          },
          variables: { EXTRA: { kast: extraKast } },
        }),
      /must be ground/,
    )
    assert.throws(
      () =>
        frontend.assembleConfiguration({
          program: {
            kast: {
              format: 'KAST',
              version: 4,
              term: {
                node: 'KApply',
                label: { node: 'KLabel', name: '#Bottom', params: [{ node: 'KSort', name: 'LocatedExp', params: [] }] },
                arity: 0,
                args: [],
              },
            },
          },
          variables: { EXTRA: { kast: extraKast } },
        }),
      /must be a concrete term/,
    )
    assert.throws(
      () =>
        frontend.assembleConfiguration({
          program: { kast: decorated },
          sort: 'LocatedExp',
          variables: { EXTRA: { kast: extraKast } },
        }),
      /surface 'text'/,
    )
    assert.throws(
      () =>
        frontend.assembleConfiguration({
          program: { kast: decorated },
          variables: { EXTRA: { kast: extraKast } },
          io: true,
          stdin: 'abc',
        }),
      /io: true/,
    )
    assert.throws(
      () =>
        frontend.assembleConfiguration({
          program: { text: '{ 7 }', kast: decorated },
          variables: { EXTRA: { kast: extraKast } },
        }),
      /exactly one of 'text' or 'kast'/,
    )
  } finally {
    frontend.free()
  }
})

test('Frontend.unparse renders program and pretty modes in WebAssembly and supports Unicode regex properties', () => {
  const definition = String.raw`
    module LANG-SYNTAX
      imports INT-SYNTAX
      syntax Id ::= r"[\\p{XID_Start}_]\\p{XID_Continue}*" [token]
      syntax Exp ::= Id
                   | Int
                   | "(" Exp ")" [bracket]
                   > left:
                     Exp "*" Exp [left, symbol(mul)]
                   > left:
                     Exp "+" Exp [left, symbol(add)]
                   > "let" Id "=" Exp [symbol(letBind)]
    endmodule

    module LANG
      imports LANG-SYNTAX
      imports INT
      configuration <k> $PGM:Exp </k> <out> 0:Int </out>
      rule <k> let _X:Id = E:Exp => E </k>
    endmodule
  `
  const compiled = compileDefinition({
    definition,
    moduleName: 'LANG',
    syntaxModule: 'LANG-SYNTAX',
    includePrelude: true,
  })
  assert.deepEqual(compiled.diagnostics, [])

  const frontend = compileFrontend({
    definition,
    moduleName: 'LANG',
    syntaxModule: 'LANG-SYNTAX',
    includePrelude: true,
  })
  const backend = createBackend({
    definitionKore: compiled.definitionKore,
    moduleName: 'LANG',
  })
  try {
    // 1. Unicode identifiers + keyword longest-match (`letπ` is an Id, `let π = ...` is letBind).
    const parsedIdent = frontend.parseProgram({ program: 'letπ', sort: 'Exp' })
    const unparsedIdent = frontend.unparse({ kast: parsedIdent.kast, mode: 'program', sort: 'Exp' })
    assert.equal(unparsedIdent.text, 'letπ')
    assert.equal(unparsedIdent.verified, true)
    assert.deepEqual(unparsedIdent.warnings, [])

    // 2. Bracket insertion for precedence (`(1 + 2) * 3` vs `1 + 2 * 3`), plus exact negative Int.
    const parsedLet = frontend.parseProgram({
      program: 'let Élan = (1 + -2) * 3',
      sort: 'Exp',
    })
    const unparsedLet = frontend.unparse({ kast: parsedLet.kast, mode: 'program', sort: 'Exp' })
    assert.equal(unparsedLet.verified, true)
    assert.deepEqual(
      frontend.parseProgram({ program: unparsedLet.text, sort: 'Exp' }).kast,
      parsedLet.kast,
    )

    // 3. Execute in WasmBackend, pretty-print full state, and extract cell term for program-mode unparse.
    const initial = frontend.assembleConfiguration({ program: { kast: parsedLet.kast } })
    const exec = backend.execute({ state: initial.kore })
    const finalState = exec.leaves[0].state

    const pretty = frontend.unparse({ kore: finalState, mode: 'pretty' })
    assert.ok(pretty.text.includes('<k>'), `expected <k> cell in pretty output, got: ${pretty.text}`)
    assert.ok(pretty.text.includes('<out>'), `expected <out> cell in pretty output, got: ${pretty.text}`)
    assert.equal(pretty.verified, undefined)

    // Extract the KSequence's first KItem inner Exp from <k> ... </k>.
    const findApp = (node, name) => {
      if (!node || typeof node !== 'object') return undefined
      if (node.tag === 'App' && node.name === name) return node
      if (Array.isArray(node.args)) {
        for (const arg of node.args) {
          const hit = findApp(arg, name)
          if (hit) return hit
        }
      }
      if (Array.isArray(node.patterns)) {
        for (const p of node.patterns) {
          const hit = findApp(p, name)
          if (hit) return hit
        }
      }
      return undefined
    }
    const kCell = findApp(finalState.term, "Lbl'-LT-'k'-GT-'")
    assert.ok(kCell, `expected <k> cell in final state: ${printKore(finalState)}`)
    const kseq = kCell.args[0]
    assert.equal(kseq.name, 'kseq')
    const expInj = kseq.args[0]
    const expKore = {
      format: 'KORE',
      version: 1,
      term: expInj.name === 'inj' ? expInj.args[0] : expInj,
    }

    const unparsedKore = frontend.unparse({ kore: expKore, mode: 'program' })
    assert.equal(unparsedKore.verified, true)
    assert.deepEqual(unparsedKore.warnings, [])
    assert.equal(unparsedKore.text, '( 1 + -2 ) * 3')

    // 4. `koreText` input works identically.
    const unparsedText = frontend.unparse({
      koreText: printKore(expKore),
      mode: 'program',
      sort: 'Exp',
    })
    assert.equal(unparsedText.text, unparsedKore.text)
    assert.equal(unparsedText.verified, true)

    // 5. Unknown/unprintable symbols surface structured warnings in non-strict mode and throw when strict: true.
    const unknownKore = parseKore('LblunknownSym{}()').kore
    const warnResult = frontend.unparse({ kore: unknownKore, mode: 'pretty' })
    assert.ok(warnResult.warnings.length > 0, 'expected structured warning for unknown symbol')
    assert.throws(
      () => frontend.unparse({ kore: unknownKore, mode: 'pretty', strict: true }),
      /unknownSym|unparse/,
    )
    assert.throws(
      () => frontend.unparse({ kore: expKore, koreText: printKore(expKore), mode: 'program' }),
      /exactly one of/,
    )

    // 6. Deep KORE term is cleanly rejected by the wasm32 recursion-depth guard instead of trapping.
    const oneInt = parseKore('\\dv{SortInt{}}("1")').kore.term
    const oneExp = {
      tag: 'App',
      name: 'inj',
      sorts: [{ tag: 'SortApp', name: 'SortInt', args: [] }, { tag: 'SortApp', name: 'SortExp', args: [] }],
      args: [oneInt],
    }
    let deep = oneExp
    for (let i = 0; i < 300; i += 1) {
      deep = {
        tag: 'App',
        name: 'Lbladd',
        sorts: [],
        args: [oneExp, deep],
      }
    }
    assert.throws(
      () => frontend.unparse({ kore: { format: 'KORE', version: 1, term: deep }, mode: 'pretty' }),
      /exceeds maximum unparse depth/,
    )
    // Deep `SortApp` nesting without explicit `sort` must also be rejected before sort inference.
    let deepSort = { tag: 'SortApp', name: 'SortInt', args: [] }
    for (let i = 0; i < 300; i += 1) {
      deepSort = { tag: 'SortApp', name: 'SortWrap', args: [deepSort] }
    }
    assert.throws(
      () =>
        frontend.unparse({
          kore: { format: 'KORE', version: 1, term: { tag: 'Top', sort: deepSort } },
          mode: 'program',
        }),
      /exceeds maximum unparse depth/,
    )
    // Deep `{ kast }` terms and sorts must also be rejected before `SortInjector` / `term_to_kore`.
    let deepKast = { node: 'KToken', sort: { node: 'KSort', name: 'Int', params: [] }, token: '1' }
    for (let i = 0; i < 300; i += 1) {
      deepKast = {
        node: 'KApply',
        label: { node: 'KLabel', name: 'add', params: [] },
        arity: 2,
        args: [{ node: 'KToken', sort: { node: 'KSort', name: 'Int', params: [] }, token: '1' }, deepKast],
      }
    }
    assert.throws(
      () =>
        frontend.unparse({
          kast: { format: 'KAST', version: 4, term: deepKast },
          mode: 'pretty',
        }),
      /exceeds maximum unparse depth/,
    )
    let deepKastSort = { node: 'KSort', name: 'Int', params: [] }
    for (let i = 0; i < 300; i += 1) {
      deepKastSort = { node: 'KSort', name: 'Wrap', params: [deepKastSort] }
    }
    assert.throws(
      () =>
        frontend.unparse({
          kast: {
            format: 'KAST',
            version: 4,
            term: { node: 'KToken', sort: deepKastSort, token: '1' },
          },
          mode: 'pretty',
        }),
      /exceeds maximum unparse depth/,
    )
    // Deep `options.sort` strings must be rejected before recursive `parse_sort` on both paths.
    const deepSortString = `${'Wrap{'.repeat(5000)}Int${'}'.repeat(5000)}`
    assert.throws(
      () =>
        frontend.unparse({
          kast: parsedIdent.kast,
          mode: 'program',
          sort: deepSortString,
        }),
      /exceeds maximum unparse depth/,
    )
    assert.throws(
      () =>
        frontend.unparse({
          kore: expKore,
          mode: 'program',
          sort: deepSortString,
        }),
      /exceeds maximum unparse depth/,
    )
  } finally {
    backend.free()
    frontend.free()
  }
})
