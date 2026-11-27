// A flattened probe can contain declarations of several K modules in the same source file.
import { expect, test } from 'bun:test'
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { join, resolve } from 'node:path'
import type { KorePattern, KoreSentence } from '../../../crates/k-rust-napi/typescript/index.ts'

const root = resolve(import.meta.dir, '..')
const binding = process.env.K_RUST_NAPI ?? resolve(root, '../../crates/k-rust-napi')
const { KoreDefinition } = createRequire(import.meta.url)(
  resolve(binding, 'dist/index.js'),
) as typeof import('../../../crates/k-rust-napi/typescript/index.ts')

test('extracts K module ownership and both simplification forms from a flattened probe', () => {
  mkdirSync(join(root, '.lake'), { recursive: true })
  const work = mkdtempSync(join(root, '.lake/extract-builtin-'))
  try {
    mkdirSync(join(work, 'KcoreSpec'))
    mkdirSync(join(work, 'prelude'))
    cpSync(join(root, 'KcoreSpec/FixedSignature.lean'), join(work, 'KcoreSpec/FixedSignature.lean'))
    const source = 'krust-builtin://domains.md'
    const modules = [
      ['EARLY', 10, 20],
      ['LATE', 30, 40],
    ].map(([name, first, last]) => ({
      name,
      att: {
        att: {
          'org.kframework.attributes.Source': source,
          'org.kframework.attributes.Location': [first, 1, last, 10],
        },
      },
    }))
    writeFileSync(
      join(work, 'frontend.json'),
      JSON.stringify({ format: 'KRUST-PROVENANCE', version: 8, term: { node: 'KDefinition', modules } }),
    )
    const attr = (name: string, args: KorePattern[] = []): KorePattern => ({
      tag: 'App',
      name,
      sorts: [],
      args,
    })
    const place = (line: number) => [
      attr("org'Stop'kframework'Stop'attributes'Stop'Source", [
        { tag: 'String', value: 'Source(' + source + ')' },
      ]),
      attr("org'Stop'kframework'Stop'attributes'Stop'Location", [
        { tag: 'String', value: `Location(${line},1,${line},8)` },
      ]),
    ]
    const late: KoreSentence = {
      tag: 'Sort',
      hooked: false,
      name: 'SortTestLater',
      parameters: [],
      attributes: place(35),
    }
    const early: KoreSentence = {
      ...late,
      name: 'SortTestEarlier',
      attributes: [...place(12), attr('simplification')],
    }
    const sentences: KoreSentence[] = [{ tag: 'Import', module: 'K', attributes: [] }, late, early]
    const input = join(work, 'definition.kore')
    writeFileSync(
      input,
      KoreDefinition.fromJson({
        format: 'KORE-DEFINITION',
        version: 1,
        definition: {
          attributes: [],
          modules: [
            { name: 'K', attributes: [], sentences: [] },
            { name: 'PROBE', attributes: [], sentences },
          ],
        },
      }).print(),
    )
    const extract = () =>
      Bun.spawnSync([process.execPath, join(import.meta.dir, 'extract_builtin.mts'), input], {
        cwd: work,
        env: { ...process.env, K_RUST_NAPI: binding },
      })
    const run = extract()
    expect(run.stderr.toString()).toBe('')
    expect(run.exitCode).toBe(0)
    for (const [name, args] of [
      ['builtin', []],
      ['builtin-arg', [{ tag: 'String', value: '' }]],
    ] as const) {
      const output = KoreDefinition.parse(readFileSync(join(work, 'prelude', name + '.kore'), 'utf8')).toJson()
        .definition
      expect(output.modules.map((m) => m.name)).toEqual(['KERNEL', 'EARLY', 'LATE'])
      expect(output.modules[0].sentences).toEqual([sentences[0]])
      expect(output.modules[1].sentences).toEqual([
        { ...early, attributes: [...place(12), attr('simplification', [...args])] },
      ])
      expect(output.modules[2].sentences).toEqual([late])
    }
    // A builtin location outside every source module cannot be assigned to the library.
    modules[1].att.att['org.kframework.attributes.Location'] = [45, 1, 50, 10]
    writeFileSync(
      join(work, 'frontend.json'),
      JSON.stringify({ format: 'KRUST-PROVENANCE', version: 8, term: { node: 'KDefinition', modules } }),
    )
    expect(extract().stderr.toString()).toContain('no unique module')
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
})
