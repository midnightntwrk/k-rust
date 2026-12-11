# RECFIX handoff (2026-12-12)

## RECFIX2 status (2026-12-12; branch recfix, main 4eba4f62b0 merged)

Commits: (1) the repair below; (2) countopen.ts --check reads every control (1591 after the merge), and
its four failures fixed (c114 t493 joins t400; c5600 opens on t397 t400 t493 beside a [default_end]
of the moved pair; c2181 held start beside [default_end] c(false, true); c402 EXEMPT, flagged for a8);
(3) triage batches 1-2; (4) batch 3 and this file.

Checks, run after every batch (the tools under /usr/bin/node with the k224 binding; expect.ts with
--definition /artifacts/targets/k-rust-k219/kore-k-definition, which only feeds TICKET_ROWS):
expect.ts write then --check (0 differ), countopen.ts --check (0 fail, all controls), bun
tools/check.ts (PASS), n1met over /artifacts/targets/k-rust-measure/main-327760732a.json (N1 0 unmet
of 128 throughout; no witness lost; exact strict ends beside a default end 58 -> 62; naming-only
witnesses through a [default_end] 60 -> 67).

Triage of the Q23 (a) candidates below:
- changed (11): c2308 c3582 c3652 c4081 c4082 c6210 c993 (t468 leaves [t03, t468], c1126's shape:
  one rewrite from the start writing the application, governed symbols with no total, functional or
  written one-value sentence, read through the binding); c1562 c3401 c3403 (t290 at max/min of literal
  operands -> exact finals, the rule's right side printed through the binding); c930 (t90
  nan-literal-sign -> exact c(true, true, false, true, sign(NaND)), built through the binding).
- already changed by RECFIX (1): c1330 c840.
- unsure, left on the handoff's c2080 caveat, not re-derived (a second rule c(X) => d drops the
  application; arguments not read):
  c2310 c4252 c4260 c4263 c4430 c5667.
- skipped by rule (Q64, out-of-range t90, t790, t207, handoff precedents): c1590 c1591 c1821 c1822
  c832 c833 c952 c324 c4091 c761 c834 (t90 above-range); c1338 c1781 c3970 c3971 c3972 c3974 c4319
  c5732 c796 c797 c798 c799 (t790); c4582 c5905 (t207); c509 c1312.
- unsure, left: c502 c503 (t90 literal-forms points, productions and prose-form: whether a spelling is
  a literal at all, not a naming of its value); c5643 (rule left side an \and, many KRYPTO hooks).
- not reached (209), listed by id, not judged:
c1003 c1004 c1020 c1021 c1022 c1200 c1240 c1241 c1242 c1243 c1244 c1255 c1260 c1275 c1276 c1277
c1278 c1279 c1280 c1281 c1282 c13 c1313 c1322 c1323 c1335 c1336 c134 c1340 c1345 c1470 c1490 c1491
c1492 c1532 c1564 c1566 c1582 c1583 c1584 c1588 c1589 c1595 c1610 c1611 c1640 c1641 c1642 c1782
c1783 c1800 c182 c1880 c203 c205 c2061 c2062 c2063 c207 c2077 c2080 c2105 c2131 c2182 c2200 c24 c243
c244 c2520 c2521 c2522 c2523 c260 c263 c264 c269 c27 c270 c271 c272 c275 c279 c28 c2939 c2940 c303
c305 c325 c340 c341 c342 c343 c3481 c3487 c3596 c3599 c360 c361 c362 c3683 c3685 c3686 c3930 c3931
c3932 c3933 c3934 c3937 c3938 c3939 c4001 c4050 c4051 c4056 c4057 c4093 c4200 c4202 c4203 c421 c4216
c4240 c4243 c4248 c4249 c4253 c4254 c4255 c4262 c4270 c4271 c4300 c4301 c4308 c4431 c4432 c4521
c4522 c4523 c4550 c4641 c4643 c4751 c506 c511 c5114 c5115 c5134 c52 c5221 c5342 c542 c543 c544 c5520
c562 c563 c5653 c5654 c5655 c5656 c5661 c5664 c5665 c5668 c5700 c5701 c5702 c5711 c5712 c5713 c5730
c5770 c5795 c5801 c5803 c581 c582 c6209 c6211 c6309 c6316 c6317 c6401 c6403 c6501 c6700 c6701 c741
c742 c750 c751 c754 c756 c757 c762 c770 c790 c792 c793 c794 c804 c805 c806 c810 c811 c821 c822 c980
Next, in the handoff's order: the t290 rows with t143 beside (c2522 c2523 c4308 c4431 c4550, literal
operands, t143 stays open), then the computed-zero t290 rows (c1313 c2520 c2521 c4641 c511 c5653
c5656 c5661), then the rest one by one. scratchpad tools (symdecl.ts, triage.ts, rhsfinals.ts) were
not committed; triage.ts's table is the quickest way back in (rewrite count, whether each starts at the
start's head, the right side's function symbols with hook, total, functional and one-value fact).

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
