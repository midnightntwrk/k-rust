# kcore Python ports blocked on the napi binding

These scripts are kcore's entries on the Python guard's allowlist (`krs/crates/krs-test-support/tests/python_kore_guard.allowlist`). PORTS-KC (2026-11-30, branch q-portskc) ported two of them to Bun over the napi binding (`crates/k-rust-napi`) and proved each byte-equal to its Python:

- `k2lean/tests/krs-imp-ill-typed.ts`: cmp matches all 407,119 bytes of the mutated KRS IMP definition;
- `kcore/kcore-spec/test/constructs/scope-count.ts`: stdout matches on all 1,050 current inputs.

The rest are blocked. A port may handle K or KORE only through the binding, never by parsing, printing, comparing or rewriting the text itself. Each script below needs a capability the binding lacks. The groups name the capability; each script's line says exactly what it needs. This is binding work for after KORE-in-K.

## A. Source-preserving K edits

The binding must insert or replace rules, imports, syntax alternatives and cells in a K file, keeping every other byte.

- `k2lean/tests/contract-owise.py`: contract's `if` and `repeat` rules.
- `k2lean/tests/kimp-owise.py`: kimp's Boolean rules and `if`.
- `k2lean/tests/racelog-owise.py`: racelog's `spawn` guard and `skip` rule.
- `k2lean/tests/kimp-print.py`: a K import, a syntax alternative, a plain or stdout cell, and a rule added to `calc.k`.
- `k2lean/tests/refine-mutant.py`: rules, guards, syntax and configurations across its eight IMP, VM and range modes.

## B. Source-preserving KORE edits

- `kcore/kcore-spec/test/carried/variants.py`: insert before the last `endmodule`, keeping the layout of each sentence, and duplicate the selector-inverse axiom verbatim. The binding's whole-definition printer changes bytes in four of the five variants.
- `kcore/kcore-spec/kk/coverage.py`: restore the `FIXTURE` and `BUILTIN` paths throughout a cached KORE text, comments included, keeping every other byte.

## C. K and Markdown source spans

The binding must give modules, imports and grammar alternatives with their original spelling and locations, hooks in order, and sentence ranges, including whether a sentence is commented out.

- `kcore/kcore-spec/test/constructs/extract.py`: selected modules, imports and grammar alternatives, with spelling and location.
- `kcore/kcore-spec/test/constructs/e4e5.py`: the first line of evidence and the `//@` indices for grammar nodes in fixture excerpts. The binding gives sentence spans but not the source excerpts.
- `kcore/kcore-spec/test/constructs/e6map.py`: module ranges of the builtin K and Markdown sources, hooks in order, and sentence ranges, including commented-out sentences.

## D. kfix's stripped normal form

This is the exact text used for fixture hashes and comparisons. It replaces labels with module-qualified ones, orders disjuncts and existentials, and renumbers generated variables.

- `kcore/kcore-spec/test/constructs/kfix.py`, and its importer `modifiers.py`.
- `kcore/kcore-spec/test/constructs/rest.py`: compares stripped companion texts after removing a named attribute, and also looks up exact evidence fragments in fixture text.

## E. Readers of mixed tool output

- `kcore/kcore-spec/test/place/flipnorm.py`: a reader of mixed `kcore account` prose and clipped KORE sentences that returns the place-independent report, keeping refusals and counts.
- `k2lean/tests/gate-check.py`: the first differing report line after its normalization, including lines that hold KORE replay predicates or printed K configurations.
- `k2lean/tests/simple-acceptance.py`: decoded output buffers from SIMPLE `FINAL` configurations in toK notation, and the expected alternatives from search `.simple.out` files.

## Not blocked

- `kcore/kcore-spec/test/constructs/account-depth.py`: recommended for deletion. No tracked program calls it or uses its output, and `kfix.py accounts` already performs its two-depth comparison.
- `kcore/kcore-spec/test/constructs/tiegen.py`: excluded. It is pinned and is never run or edited.

## The owner's cleanup

Shrinking the allowlist is the owner's edit. Once the ported `.py` files are deleted, these lines can go:

- line 50, `k2lean/tests/krs-imp-ill-typed.py`;
- line 80, the importer `scope-count.py` → `kfix.py`;
- line 78, if `account-depth.py` is retired.

The seven `k-syntax` inventory lines stay until groups A and E are done.
