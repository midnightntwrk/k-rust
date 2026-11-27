// Run with K_RUST_NAPI pointing at a checkout's built crates/k-rust-napi.
import { expect, test } from 'bun:test'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { resolve } from 'node:path'

const bindingDir = process.env.K_RUST_NAPI ?? resolve(import.meta.dir, '../../../crates/k-rust-napi')
const { KoreDefinition } = createRequire(import.meta.url)(resolve(bindingDir, 'dist/index.js')) as
  typeof import('../../../crates/k-rust-napi/typescript/index.ts')

const data = readFileSync(resolve(import.meta.dir, '../KcoreSpec/BuiltinData.lean'), 'utf8')
const hashes = /^def textHashes : List String := \["([0-9a-f]{64})", "([0-9a-f]{64})"\]$/m.exec(data)
if (!hashes) throw new Error('BuiltinData.textHashes must give both prelude SHA-256 values')

for (const [index, name] of ['builtin.kore', 'builtin-arg.kore'].entries()) {
  test(name + ' matches BuiltinData.textHashes and round-trips through the definition printer', () => {
    const bytes = readFileSync(resolve(import.meta.dir, name))
    expect(createHash('sha256').update(bytes).digest('hex')).toBe(hashes[index + 1])
    const ast = KoreDefinition.parse(bytes.toString('utf8')).toJson()
    const printed = KoreDefinition.fromJson(ast).print()
    expect(KoreDefinition.parse(printed).toJson()).toEqual(ast)
  })
}
