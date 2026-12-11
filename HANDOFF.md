# RECFIX handoff (2026-12-12)

## RECFIX2 repair (two breaches of the no-regex-on-KORE rule, redone through the binding)

RECFIX read symbol declarations with grep, and stripped the binding's printed finals with sed. Both
redone with /artifacts/worktrees/k-rust-k224/crates/k-rust-napi/dist/index.js under /usr/bin/node:
- Declarations: KoreDefinition.parse(text).sentences({kind: "Symbol"}) for each symbol's attributes by
  name, statedFactAxioms(text) for its one-value facts, and appliedSymbols over every non-rewrite axiom
  (rewrite axioms found by walking the parsed tree's tags). Result: rand, srand, uuid (c1126), pow, pm
  (c118), mv (c1330), rf (c1331), ff (c2346, c3680), max, min (c2519) are hooked, with no total{}(),
  no functional{}(), no one-value fact, and no non-rewrite axiom applying them; f (c136, c840) is
  unhooked function{}() only, no total{}(), no functional{}(), no one-value fact; its axioms are
  equations recognised as no fact (c136: f(a) = b; c840: f(a) = f(a) and an owise f(X) = b). Every
  claim stands; no paragraph changed.
- Finals: each rewrite axiom's right side read as the Rewrites node's dest of the parsed axiom (the
  start's parse where no rewrite axiom is written), printed by printKore at a width that keeps one
  line. All 7 strict finals (c1330 c1331 c2346 c3680 c2519 c136 c840) are byte-identical to the
  committed strings, and their parsed trees are structurally identical.

Committed: e1961d247c (Q23 (a), 9 controls), a1f94abc21 (count ids, 34 unowed controls).
Not yet triaged: the corpus scan for Q23 (a) naming-only open ids (below). Each row is a control whose
strict end is open on an entry whose [[reading]] values are only some/none/some-or-none, minus the
count ids (t397 t400 t493) and the sentence-adding entries (t207 t801 t407). These are candidates only:
`value` alone does not show that a reading names rather than adds a sentence, and a step that drops or
inspects the application (c2080's shape) keeps the point. Verify each control from its text before
editing. Re-check with expect.ts (write, then --check), countopen.ts --check and an n1met diff over
/artifacts/targets/k-rust-measure/main-327760732a.json. Use /usr/bin/node for the binding, because the
nix bun's glibc is too old for the .node.

Suggested order:
1. The `[t03, t468]` siblings of c1126. Fix one where the run is one rewrite from the start and the right
   side's applications carry no total and no one-value sentence (read through the binding).
2. The t290-only rows (ENDFIX: t290 is naming-only). Fix only the literal-operand shapes, as at c2518
   and c2519. c509 is the SCHEMA's Q10 precedent, and BLINDCMP's blind side kept c1312 open.
3. t90: split by point. nan-literal-sign follows c2346. out-of-range-literal needs a conditioned list,
   so hold it with c1591 (Q64).
4. The rest (t13 with t03, t143, t144, t790, ...) need reading one by one.

owed=0 rows were outside Q23SWEEP's population (it swept owed strict ends only).

```
c1003	owed=1	de=finals	naming=t532	other=-
c1004	owed=1	de=finals	naming=t728	other=-
c1020	owed=1	de=finals	naming=t356	other=-
c1021	owed=1	de=finals	naming=t356	other=-
c1022	owed=1	de=finals	naming=t356	other=-
c1200	owed=0	de=finals	naming=t789	other=t03
c1240	owed=1	de=finals	naming=t356	other=-
c1241	owed=1	de=finals	naming=t356	other=-
c1242	owed=1	de=finals	naming=t456	other=-
c1243	owed=1	de=finals	naming=t456	other=-
c1244	owed=1	de=finals	naming=t456	other=-
c1255	owed=0	de=finals	naming=t464	other=-
c1260	owed=0	de=finals	naming=t793	other=t03
c1275	owed=0	de=finals	naming=t787	other=t03
c1276	owed=0	de=finals	naming=t775	other=t03
c1277	owed=0	de=finals	naming=t775	other=t03
c1278	owed=0	de=finals	naming=t781	other=t03
c1279	owed=0	de=finals	naming=t781	other=t03
c1280	owed=0	de=finals	naming=t788	other=t03
c1281	owed=0	de=finals	naming=t788	other=t03
c1282	owed=0	de=finals	naming=t792	other=t03
c13	owed=0	de=finals	naming=t13	other=t03
c1312	owed=1	de=finals	naming=t290	other=-
c1313	owed=1	de=finals	naming=t290	other=-
c1322	owed=1	de=finals	naming=t795	other=-
c1323	owed=1	de=finals	naming=t144	other=-
c1330	owed=1	de=finals	naming=t442	other=-
c1335	owed=1	de=finals	naming=t142	other=-
c1336	owed=1	de=finals	naming=t142	other=-
c1338	owed=0	de=finals	naming=t790	other=t495
c134	owed=0	de=finals	naming=t464	other=-
c1340	owed=1	de=finals	naming=t809	other=t03
c1345	owed=0	de=nomodel	naming=t397,t447	other=t03
c1470	owed=0	de=finals	naming=t733	other=-
c1490	owed=1	de=finals	naming=t476	other=-
c1491	owed=1	de=finals	naming=t476	other=-
c1492	owed=1	de=finals	naming=t476	other=t03
c1532	owed=1	de=finals	naming=t834	other=t03
c1562	owed=1	de=finals	naming=t290	other=-
c1564	owed=1	de=finals	naming=t843	other=t03
c1566	owed=1	de=finals	naming=t809	other=t03
c1582	owed=0	de=undetermined	naming=t829	other=t815
c1583	owed=0	de=undetermined	naming=t829	other=t815
c1584	owed=0	de=undetermined	naming=t829	other=t815
c1588	owed=0	de=undetermined	naming=t800,t829	other=t815
c1589	owed=0	de=undetermined	naming=t800,t829	other=t815
c1590	owed=1	de=finals	naming=t90	other=-
c1591	owed=1	de=finals	naming=t90	other=-
c1595	owed=0	de=finals	naming=t800	other=-
c1610	owed=1	de=finals	naming=t799	other=-
c1611	owed=1	de=finals	naming=t356	other=-
c1640	owed=0	de=finals	naming=t800	other=-
c1641	owed=0	de=finals	naming=t800	other=-
c1642	owed=0	de=finals	naming=t538	other=-
c1781	owed=1	de=finals	naming=t790	other=-
c1782	owed=1	de=finals	naming=t796	other=-
c1783	owed=1	de=finals	naming=t144,t147	other=-
c1800	owed=1	de=finals	naming=t13	other=t03,t803
c182	owed=1	de=finals	naming=t13,t397,t400	other=t03
c1821	owed=1	de=finals	naming=t90	other=-
c1822	owed=1	de=finals	naming=t90	other=-
c1880	owed=1	de=finals	naming=t13,t795	other=t03,t803
c203	owed=1	de=finals	naming=t175	other=t03
c205	owed=0	de=finals	naming=t171	other=-
c2061	owed=1	de=finals	naming=t472	other=-
c2062	owed=1	de=finals	naming=t472	other=-
c2063	owed=1	de=finals	naming=t472	other=-
c207	owed=0	de=finals	naming=t176	other=t03
c2077	owed=1	de=finals	naming=t472	other=-
c2080	owed=1	de=finals	naming=t13,t397,t400	other=t03
c2105	owed=1	de=finals	naming=t741	other=t03
c2131	owed=1	de=finals	naming=t397,t400,t493,t716	other=t469
c2182	owed=0	de=finals	naming=t716	other=t469
c2200	owed=0	de=finals	naming=t13	other=t03
c2308	owed=1	de=finals	naming=t468	other=t03
c2310	owed=0	de=finals	naming=t468	other=t03
c24	owed=0	de=finals	naming=t13	other=t03
c243	owed=1	de=finals	naming=t356	other=-
c244	owed=1	de=finals	naming=t356	other=-
c2520	owed=1	de=finals	naming=t290	other=-
c2521	owed=1	de=finals	naming=t290	other=-
c2522	owed=1	de=finals	naming=t143,t290	other=-
c2523	owed=1	de=finals	naming=t143,t290	other=-
c260	owed=1	de=finals	naming=t245	other=-
c263	owed=1	de=finals	naming=t245	other=-
c264	owed=0	de=finals	naming=t176,t186	other=-
c269	owed=1	de=finals	naming=t494	other=-
c27	owed=0	de=finals	naming=t13	other=t03
c270	owed=1	de=finals	naming=t245	other=-
c271	owed=1	de=finals	naming=t494	other=-
c272	owed=1	de=finals	naming=t245	other=-
c275	owed=1	de=finals	naming=t245	other=-
c279	owed=1	de=finals	naming=t245	other=-
c28	owed=0	de=finals	naming=t13	other=t03
c2939	owed=1	de=finals	naming=t144	other=-
c2940	owed=1	de=finals	naming=t144	other=-
c303	owed=1	de=finals	naming=t178	other=-
c305	owed=1	de=finals	naming=t447	other=t03
c324	owed=0	de=finals	naming=t143,t90	other=-
c325	owed=1	de=finals	naming=t442	other=t03
c340	owed=0	de=finals	naming=t427	other=-
c3401	owed=1	de=finals	naming=t290	other=-
c3403	owed=1	de=finals	naming=t290	other=-
c341	owed=0	de=finals	naming=t427	other=-
c342	owed=0	de=finals	naming=t441	other=t03
c343	owed=0	de=finals	naming=t441	other=t03
c3481	owed=0	de=finals	naming=t143	other=-
c3487	owed=0	de=finals	naming=t143	other=-
c3582	owed=1	de=finals	naming=t468	other=t03
c3596	owed=1	de=finals	naming=t456	other=-
c3599	owed=1	de=finals	naming=t456	other=-
c360	owed=1	de=finals	naming=t440	other=t03
c361	owed=1	de=finals	naming=t440	other=-
c362	owed=0	de=finals	naming=t440	other=-
c3652	owed=1	de=finals	naming=t468	other=t03
c3683	owed=0	de=finals	naming=t848	other=t03
c3685	owed=0	de=finals	naming=t846	other=t03
c3686	owed=1	de=finals	naming=t846	other=-
c3930	owed=0	de=finals	naming=t837	other=t03
c3931	owed=0	de=finals	naming=t847	other=t03
c3932	owed=0	de=finals	naming=t844	other=t03
c3933	owed=0	de=finals	naming=t837	other=t03
c3934	owed=1	de=finals	naming=t809	other=t03
c3937	owed=1	de=finals	naming=t532	other=-
c3938	owed=0	de=finals	naming=t725	other=t03
c3939	owed=0	de=finals	naming=t837	other=t03
c3970	owed=0	de=finals	naming=t790	other=t495
c3971	owed=0	de=finals	naming=t790	other=t495
c3972	owed=0	de=finals	naming=t790	other=t495
c3974	owed=0	de=finals	naming=t790	other=t495
c4001	owed=0	de=finals	naming=t851	other=t03
c4050	owed=1	de=finals	naming=t13,t397,t400	other=t03,t214
c4051	owed=1	de=finals	naming=t13,t397,t400	other=t03,t214
c4056	owed=1	de=finals	naming=t13	other=t03
c4057	owed=1	de=finals	naming=t13	other=t03
c4081	owed=1	de=finals	naming=t468	other=t03
c4082	owed=1	de=finals	naming=t468	other=t03
c4091	owed=1	de=finals	naming=t143,t90	other=-
c4093	owed=1	de=finals	naming=t728	other=-
c4200	owed=1	de=finals	naming=t178	other=t03
c4202	owed=1	de=finals	naming=t448	other=t03
c4203	owed=0	de=finals	naming=t427	other=-
c421	owed=1	de=finals	naming=t206	other=-
c4216	owed=0	de=nomodel	naming=t202	other=-
c4240	owed=0	de=nomodel	naming=t175	other=-
c4243	owed=0	de=nomodel	naming=t450	other=-
c4248	owed=0	de=nomodel	naming=t447	other=-
c4249	owed=0	de=nomodel	naming=t179	other=-
c4252	owed=0	de=finals	naming=t468	other=t03
c4253	owed=0	de=finals	naming=t837,t145	other=t03
c4254	owed=0	de=nomodel	naming=t460	other=-
c4255	owed=0	de=nomodel	naming=t478	other=-
c4260	owed=1	de=finals	naming=t468	other=t03
c4262	owed=0	de=nomodel	naming=t441	other=-
c4263	owed=1	de=finals	naming=t468	other=t03
c4270	owed=1	de=finals	naming=t532	other=-
c4271	owed=1	de=finals	naming=t809	other=t03
c4300	owed=1	de=finals	naming=t447	other=t03
c4301	owed=1	de=finals	naming=t447	other=t03
c4308	owed=1	de=finals	naming=t143,t290	other=-
c4319	owed=1	de=finals	naming=t790,t468	other=t03
c4430	owed=1	de=finals	naming=t468	other=t03
c4431	owed=1	de=finals	naming=t290,t819	other=-
c4432	owed=1	de=finals	naming=t728,t825	other=-
c4521	owed=1	de=finals	naming=t809	other=t03
c4522	owed=1	de=finals	naming=t144,t809	other=t03
c4523	owed=1	de=finals	naming=t144,t809	other=t03
c4550	owed=1	de=finals	naming=t290,t809	other=-
c4582	owed=1	de=finals	naming=t207,t787	other=-
c4641	owed=1	de=finals	naming=t290	other=-
c4643	owed=1	de=finals	naming=t144,t809	other=t03
c4751	owed=0	de=finals	naming=t848,t144	other=t03
c502	owed=1	de=finals	naming=t90	other=-
c503	owed=1	de=finals	naming=t90	other=-
c506	owed=1	de=finals	naming=t145	other=-
c509	owed=1	de=finals	naming=t290	other=-
c511	owed=0	de=finals	naming=t290	other=-
c5114	owed=1	de=finals	naming=t144,t809	other=-
c5115	owed=1	de=finals	naming=t144,t809	other=-
c5134	owed=1	de=finals	naming=t145	other=t03
c52	owed=1	de=finals	naming=t202	other=t03
c5221	owed=0	de=finals	naming=t13	other=t03
c5342	owed=0	de=nomodel	naming=t397,t447	other=t03
c542	owed=1	de=finals	naming=t459	other=-
c543	owed=1	de=finals	naming=t459	other=-
c544	owed=1	de=finals	naming=t181	other=-
c5520	owed=0	de=finals	naming=t843	other=t03
c562	owed=1	de=finals	naming=t186	other=-
c563	owed=1	de=finals	naming=t186	other=-
c5643	owed=1	de=finals	naming=t468	other=t03
c5653	owed=1	de=finals	naming=t144,t290,t849	other=t03
c5654	owed=1	de=finals	naming=t144,t809	other=t03
c5655	owed=1	de=finals	naming=t144,t145,t849	other=t03
c5656	owed=1	de=finals	naming=t144,t290,t849	other=t03
c5661	owed=1	de=finals	naming=t143,t144,t290	other=t03
c5664	owed=1	de=finals	naming=t847	other=t03
c5665	owed=1	de=finals	naming=t143,t144,t145	other=t03
c5667	owed=1	de=finals	naming=t468	other=t03
c5668	owed=1	de=finals	naming=t144,t844,t847,t848	other=t03
c5700	owed=1	de=finals	naming=t171	other=-
c5701	owed=1	de=finals	naming=t176	other=-
c5702	owed=1	de=finals	naming=t733	other=-
c5711	owed=1	de=finals	naming=t143	other=-
c5712	owed=1	de=finals	naming=t143	other=-
c5713	owed=1	de=finals	naming=t837	other=t03
c5730	owed=1	de=finals	naming=t440	other=t766
c5732	owed=1	de=finals	naming=t790	other=t495
c5770	owed=1	de=finals	naming=t451	other=-
c5795	owed=1	de=finals	naming=t493,t850	other=t469
c5801	owed=1	de=finals	naming=t829	other=t815
c5803	owed=1	de=finals	naming=t427	other=t03
c581	owed=1	de=finals	naming=t356	other=-
c582	owed=1	de=finals	naming=t356	other=-
c5905	owed=1	de=finals	naming=t207,t787	other=t03
c6209	owed=1	de=finals	naming=t834	other=t03
c6210	owed=1	de=finals	naming=t468	other=t03
c6211	owed=1	de=finals	naming=t13	other=t03,t803
c6309	owed=0	de=-	naming=t468	other=t03,t454
c6316	owed=1	de=finals	naming=t13	other=t03
c6317	owed=1	de=finals	naming=t13	other=t03
c6401	owed=0	de=finals	naming=t13	other=t03
c6403	owed=0	de=finals	naming=t13	other=t03
c6501	owed=1	de=finals	naming=t13	other=t03
c6700	owed=1	de=finals	naming=t13,t397,t400	other=t03
c6701	owed=1	de=finals	naming=t13,t397,t400	other=t03
c741	owed=0	de=finals	naming=t843	other=t03
c742	owed=0	de=finals	naming=t843	other=t03
c750	owed=1	de=finals	naming=t178,t538	other=-
c751	owed=1	de=finals	naming=t541	other=t03
c754	owed=1	de=finals	naming=t541	other=t03
c756	owed=1	de=finals	naming=t541	other=t03
c757	owed=1	de=finals	naming=t541	other=t03
c761	owed=0	de=finals	naming=t143,t90	other=-
c762	owed=1	de=finals	naming=t144	other=-
c770	owed=1	de=finals	naming=t466	other=-
c790	owed=1	de=finals	naming=t13,t397,t400	other=t03
c792	owed=1	de=finals	naming=t13	other=t03
c793	owed=1	de=finals	naming=t13	other=t03
c794	owed=1	de=finals	naming=t13,t397,t400	other=t03
c796	owed=0	de=finals	naming=t790	other=-
c797	owed=0	de=finals	naming=t790	other=-
c798	owed=0	de=finals	naming=t790	other=t495
c799	owed=0	de=finals	naming=t790	other=-
c804	owed=0	de=finals	naming=t181	other=-
c805	owed=0	de=finals	naming=t181	other=-
c806	owed=0	de=finals	naming=t538	other=-
c810	owed=0	de=finals	naming=t143	other=-
c811	owed=0	de=finals	naming=t145	other=-
c821	owed=1	de=finals	naming=t448	other=-
c822	owed=1	de=finals	naming=t448	other=-
c832	owed=1	de=finals	naming=t90	other=-
c833	owed=1	de=finals	naming=t90	other=-
c834	owed=0	de=finals	naming=t143,t90	other=-
c840	owed=1	de=finals	naming=t13	other=-
c930	owed=0	de=finals	naming=t90	other=-
c952	owed=1	de=finals	naming=t90	other=-
c980	owed=0	de=finals	naming=t143	other=-
c993	owed=1	de=finals	naming=t468	other=t03
```
