#!/usr/bin/env bash
# The example definitions as generated packages: regenerate each with `kcore gen`, build it, then the
# user's modules over it. Peano is generated with `--tie` and built with its tie (by blocks): the one
# worked example of a definition read from its KORE text whose `emit` gives the text back, proved in the
# kernel. The others are generated with `--wf` (`wf defn` decided in the kernel, no tie), but ref-kk
# with `--core` (`coreOK` decided in the kernel, no `wf`). krust's runs in
# examples/runs (findings/work/m25/rpcrun.py) become certificate modules (NAME.Certs.*). Each module in its
# own process under a 12 GiB memory scope, one thread (gen/build.sh).
# With --build-only, nothing is generated: the committed packages are built as they stand (test/regen.sh
# checks that they are what `kcore gen` writes).
# Usage: examples/run.sh [--build-only] [NAME...]  (from anywhere; kcore-spec built first)
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
only=0; [ "${1:-}" = --build-only ] && { only=1; shift; }
want=" ${*:-peano prio kink-imp kimp imp-sec imp-sec-leaky ph kimp-ni kryp proj-hook vault vault-leaky colls-list lazy fprio colls ref-peano ref-fprio ref-kimp ref-kk} "
on() { case "$want" in *" $1 "*) return 0;; esac; return 1; }
# gen KORE NAME NS OPTION...: `kcore gen` into examples/NAME (skipped with --build-only)
gen() { [ $only = 1 ] && return 0; a=$1 b=$2; shift 2; gen/gen.sh "$a" "examples/$b" "$@" || exit 1; }
step() { echo "=== $*"; "$@" || exit 1; }
if on peano; then gen examples/peano/Peano/definition.kore peano Peano --tie --cert term=examples/runs/peano-term.cert.json
  step gen/build.sh --tie examples/peano User.Statements User.Facts User.Proofs User.Cert User.Reach User.Faithful User.Faithful3 User.Model User.Course; fi
if on prio; then gen f2-examples/prio.kore prio Prio --wf --cert goD=examples/runs/prio-goD.cert.json --cert goB=examples/runs/prio-goB.cert.json; step gen/build.sh examples/prio User.Cert User.Course; fi
if on kink-imp; then gen f2-examples/imp.kore kink-imp KinkImp --wf; step gen/build.sh examples/kink-imp User.Overlaps; fi
# kimp's store secret except at the observed identifiers (`--keyed env`, Kinds/NI.lean): one
# obligation, `CALC.var`, refuted by two runs (kimp-ni's NI.Keyed); User.Reach, one rule read as a claim
if on kimp; then gen f2-examples/kimp.kore kimp Kimp --wf --keyed env; step gen/build.sh examples/kimp User.Reach User.Faithful4 User.Course; fi
if on imp-sec; then gen f2-examples/imp-sec.kore imp-sec ImpSec --wf; step gen/build.sh examples/imp-sec User.Faithful; fi
# the weakened checker (findings/work/p3/leaky-kore.sh) that kimp-ni's Leak.lean refutes
if on imp-sec-leaky; then gen f2-examples/imp-sec-leaky.kore imp-sec-leaky ImpSecLeaky --wf; step gen/build.sh examples/imp-sec-leaky; fi
if on ph; then gen f2-examples/ph.kore ph Ph --wf; step gen/build.sh examples/ph User.Overlaps; fi
if on kimp-ni; then step gen/build.sh --only --with examples/kimp --with examples/imp-sec --with examples/imp-sec-leaky \
  examples/kimp-ni NI.Names NI.Spec NI.Incl NI.Examples NI.Kind NI.Leak NI.Keyed; fi
# DOMAINS, BYTES and KEVM's plugin KRYPTO: the builtin modules' hooks and KRYPTO's are parameters
if on kryp; then gen examples/kryp/Kryp/definition.kore kryp Kryp --wf; step gen/build.sh examples/kryp; fi
# a project hook (`hook{}("TOY.add")`) declared total, served by a hook module (User/toy_module.wasm): totalParams
# is [add]; soundness and completeness under ParamsTotal and FnLaws, and the account of what they owe
# the module, named by its digest (User.HookModule)
if on proj-hook; then gen examples/proj-hook/ProjHook/definition.kore proj-hook ProjHook --wf; step gen/build.sh examples/proj-hook User.HookModule; fi
# noninterference for a secret cell (`--high sec`, Kinds/NI.lean): vault's decided by the condition,
# vault-leaky's one obligation refuted by two runs (User.Leak)
if on vault; then gen f2-examples/vault.kore vault Vault --wf --high sec; step gen/build.sh examples/vault; fi
if on vault-leaky; then gen f2-examples/vault-leaky.kore vault-leaky VaultLeaky --wf --high sec; step gen/build.sh examples/vault-leaky User.Leak; fi
# list patterns (`ListItem(X) L`, `L ListItem(_)`): a core outside `ok`, well formed from `okAll`
if on colls-list; then gen f2-examples/colls-list.kore colls-list CollsList --wf; step gen/build.sh examples/colls-list User.Faithful User.Course; fi
# strict evaluation: an `#if` guarding a partial division and an `andBool` guarding a partial
# predicate, the package's two lazy obligations; the kernel's runs (User.Strict)
if on lazy; then gen f2-examples/lazy.kore lazy Lazy --wf; step gen/build.sh examples/lazy User.Strict; fi
# function priorities: `priority(n)` clauses at 40, 50 and 100, an `[owise]` with a `requires`, one
# over a pattern beside a clause of priority 30, and two agreeing clauses of one priority (User.Values)
if on fprio; then gen f2-examples/fprio.kore fprio Fprio --wf; step gen/build.sh examples/fprio User.Values; fi
# a cell map (`<acct multiplicity="*" type="Map">` in `<accts>`) and list patterns; without the tie,
# which needs `emit` to write a cell collection's own sentences (its sort's and symbols' attributes,
# its laws, and the cell-into-collection subsort and no-junk axioms, which are not read); a
# `PatVal` of the map pattern and one step (User.Course)
if on colls; then gen f2-examples/colls.kore colls Colls --wf
  step gen/build.sh examples/colls User.Course; fi
# read from K 7.1.337 kompile's own KORE, not krust's (findings/RD-2-kompile-kore.md): without the tie,
# which needs emit to print kompile's text; `--wf` gives `wf defn` and soundness and completeness
if on ref-peano; then gen f2-examples/ref-peano.kore ref-peano RefPeano --wf
  step gen/build.sh examples/ref-peano; fi
# `ag`'s agreement, its one named obligation, discharged (User.Agree)
if on ref-fprio; then gen f2-examples/fprio.kompile.kore ref-fprio RefFprio --wf
  step gen/build.sh examples/ref-fprio User.Agree; fi
# K's claim `sum-spec` (imp-semantics, examples/specs/imp-sum-spec.k) proved on the package: the
# loop's run by induction, all-path through determinism, entailed by Γ through soundness (User.SumSpec);
# `sum-N` (imp-simple-spec.k), the whole program from the empty store (User.SumN); each step `fire i`
# the statement of `sum-spec` written from its text and from its KORE sentence (User.SumSpecStmt), and
# the one `k2lean kcore-claims` writes from that sentence (User.SumSpecGen); both statements proved for
# every interpretation of the hooks, with no hypothesis on the functions (User.SumSpecHolds), and
# what that says in matching logic through sound_at and complete_at (User.SumSpecML); the claim at
# N = 3, S = 0, .K, counter 0 (User.SumSpecInstance); `KK.enc` at two configurations of kimp and
# `KK.encodable`'s conditions at kimp's text (User.KKEncSamples)
if on ref-kimp; then gen f2-examples/ref-kimp.kore ref-kimp RefKimp --wf
  step gen/build.sh examples/ref-kimp User.SumSpec User.SumN User.SumSpecStmt User.SumSpecGen User.RunInstance User.SumSpecHolds User.SumSpecML User.SumSpecInstance User.KKEncSamples; fi
# 2026-11-27: the catalogue deleted its encoded kore.k. This example reads the text committed in examples/ref-kk.
# kore.k (krs/semantics/kore), read from K 7.1.337 kompile's KORE of it (test/kk-kompile.toml records
# the command), with `--core`: `coreOK_defn`, its conjuncts each decided on its own and those that
# read names on the names' codes, and from it `sound_hyp` and `complete_hyp`. With `--wf` one module
# decides every conjunct of `faithOK` on the names themselves, and for this text the kernel needs
# more than the 12 GiB scope there (namesNumbered about 10 GiB alone, itesApart beyond 12 GiB alone);
# its functions coherent at HookParams.none (User.Coherent: `KK.coherent`); one clause of its `eval`
# inverted (User.EvalInversion: `KK.eval_app_inv`); FnDet at HookParams.none (User.FnSolves:
# `KK.fnDet`); PrioDecided with `leq`'s Bool results (User.PrioDecided: `KK.prioDecided`,
# `KK.leq_result`); CoDefined (User.CoDefined: `KK.coDefined`); FnSolves and Consistent at
# HookParams.none by consistent_of (User.Consistent: `KK.fnSolves`, `KK.consistent`); the cascade
# text's kit and symbol facts (User.KkKit, User.KkFacts), the text gen/kkcascade.py emits for `app`,
# `lookup` and `mkInj` (User.KkCascade), and the same functions' text by hand and as written for the
# measurement (User.SpikeBase, User.SpikeHand, User.SpikeCascade); the mirrors of kore.k's sorts as
# its values and the signature `KCore.KK.sig` of the three step statements (User.Emb, User.Sig), and
# the other mirrors' embeddings with emb's inversion (User.EmbKit); `leq` on an embedded subsort
# table (User.Leq: `KCore.KK.leq_eval_leqF`, `KCore.KK.leq_eval`); the text gen/kkcascade.py emits
# over kore.k's mirrors (User.KkGenEmb, from User/cascade-emb.toml) and its measurement by hand
# (User.SpikeEmb); the embeddings `kcore kk-native` runs are sig's (User.NativeTie); the walk and lookup helpers over the mirrors (User.HelpWalk)
# `match`, `matchTs` and `matchK` on embedded mirrors at a pattern without a collection pattern (User.MatchEval: `KCore.KK.match_eval`);
# kore.k's order functions over the mirrors and insert and member on encodings (User.HelpOrder);
# a term's instance under a substitution, as kore.k's `inst` gives it (User.Inst: `KCore.KK.Inst`, `KCore.KK.inst_Inst`)
# the motive of the induction on an evaluation of kore.k and its step cases (User.SpecMotive: `KCore.KK.Spec`, `KCore.KK.StepCase`, `KCore.KK.spec_of_steps`);
# kore.k's `eval` is the identity on encoded values (User.EvalValue: `KCore.KK.eval_value`);
# strictHook at the Int, Bool, ite, K-equality and String operation codes against KCore's hooks, and =/=Bool as notBool (B1 ==Bool B2) (User.HooksScalar: `KCore.KK.hooks_scalar`, `KCore.KK.boolNe_comp`);
# ; kore.k's collection helpers over the mirrors and colOf against the collection value of the same items (User.HelpColl);
# kore.k's collection helpers over the mirrors and colOf against the collection value of the same items (User.HelpColl) colOf against the value a collection symbol builds from its arguments' values (User.CollVal: `KCore.KK.colOf_collVal`);
# ; the motive of the induction on an evaluation of kore.k and its step cases (User.SpecMotive: `KCore.KK.Spec`, `KCore.KK.StepCase`, `KCore.KK.spec_of_steps`); kore.k's collection helpers over the mirrors and colOf against the collection value of the same items (User.HelpColl); `matchCol`, `choose`, `split`, `splitOn`, `rest` on embedded mirrors, and `match` at every pattern (User.ColMatchEval: `KCore.KK.match_eval_col`);
# strictHook at the Int, Bool, ite, K-equality and String operation codes against KCore's hooks, and =/=Bool as notBool (B1 ==Bool B2) (User.HooksScalar: `KCore.KK.hooks_scalar`, `KCore.KK.boolNe_comp`) kore.k's collection helpers over the mirrors and colOf against the collection value of the same items (User.HelpColl) strictHook at the Map, Set and List operation codes against KCore's hooks (User.HooksColl: `KCore.KK.hooks_coll`)
# the step cases of the induction at eval, evalTs, ensure and strictHook, the collection construction given (User.SpecTerms: `KCore.KK.stepCases_terms_kst`)
# the case of a collection construction from C13, so the step cases of the terms hold with no hypothesis (User.SpecCb: `KCore.KK.cbStep_c13`, `KCore.KK.stepCases_terms_c13`)
# C13 is not implied by execReady and the ten older conditions: a map element declared at another key sort, where KCore's element has no value and kore.k's colOf has one (User.C13Witness, witness W1);
# kore.k's walk of a function's clauses inverted, one equation at a time, and its priorities (User.WalkInv: `KCore.KK.tryM_inv_ksc`, `KCore.KK.below_next_ksc`); the object side of a clause and what eval gives at its terms' instances (User.ClauseObj: `KCore.KK.reqEval_spec_ksc`, `KCore.KK.rhsEval_spec_ksc`); the step cases at apply, applyL, result, evalAt, evalIf, tryAt, orElse, tryCl and tryM, with no hypothesis (User.SpecClauses: `KCore.KK.stepCases_clauses_ksc`)
# `Spec` of every evaluation of kore.k, the thirteen step cases assembled, and what it gives at eval, apply and tryCl (User.SpecAll: `KCore.KK.spec_all`, `KCore.KK.eval_spec`, `KCore.KK.apply_spec`, `KCore.KK.tryCl_none`)
# kore.k's walk of the rewrite rules against the object semantics: stuck where no rule applies, else the results of the rules of the least priority at which one is listed (User.RuleWalk: `KCore.KK.rule_walk`, `KCore.KK.firedBy_step_krw`)
# what kore.k's succs gives at an encoded definition and configuration: stuck where no rule applies, else next(L) of the results of the rules of the least applying priority, one value, one result (User.SuccsChar: `KCore.KK.succs_char`, `KCore.KK.succs_value`, `KCore.KK.succs_unique`)
# the three statements at KK.sig: succs is sound, stuck only where no rule applies, and complete under hco (User.KkThree: `KCore.KK.succs_sound`, `KCore.KK.succs_stuck`, `KCore.KK.succs_complete`, `KCore.KK.succs_stuck_iff`, `KCore.KK.succs_applies_no_result`)
if on ref-kk; then gen examples/ref-kk/RefKk/definition.kore ref-kk RefKk --core
  step gen/build.sh examples/ref-kk User.Coherent User.EvalInversion User.FnSolves User.KkKit User.PrioDecided User.CoDefined User.Consistent \
    User.KkFacts User.KkCascade User.SpikeBase User.SpikeHand User.SpikeCascade User.Emb User.Sig User.EmbKit User.Leq User.HelpTerms User.KkGenEmb User.SpikeEmb User.NativeTie User.HelpWalk User.MatchEval User.HelpOrder User.Inst User.SpecMotive User.EvalValue User.HooksScalar User.HelpColl User.CollVal User.ColMatchEval User.HooksColl User.SpecTerms User.SpecCb User.C13Witness User.WalkInv User.ClauseObj User.SpecClauses User.SpecAll User.RuleWalk User.SuccsChar User.KkThree; fi
# C10 at kimp (User.KimpInst, a module of ref-kk built over ref-kimp's generated modules too): `encDef` of kimp's
# semantics is the literal `E₀`, kore.k's `succs` evaluated at it and at one configuration, and the named step
# `succs_sound` gives there (`KCore.KK.KimpInst.encDef_kimp`, `succs_at`, `step_named`)
if on ref-kimp && on ref-kk; then step gen/build.sh --only --with examples/ref-kimp examples/ref-kk User.KimpInst; fi
echo "all built"
