#!/usr/bin/env python3
"""Tests of check.py's derived gaps of an uncovered reading (a8, RBSTATUS and RBSTATUS2,
2026-11-30): python3 tools/test_check_gap.py.

An uncovered reading's gaps are what it is missing, derived from the facts the coverage is computed
from (MUTATIONS.toml, kink.lock, FLOW.toml's mutation waivers, DEFAULTS.toml, FRONTEND-TESTS.toml),
never written by hand: no-mutant, kill-unrecorded, waived, no-citing-rule, pick-without-control,
no-krs-control, alias-without-target. A reading missing several has them all, distinct and in that
order, so that none masks another. The baseline writer writes them in place of a hand node, one
gap as a string and several as a list; the ratchet holds gaps that differ from the present ones as
a stale row, and counts the uncovered ids by gap. A covered id that is uncovered now is a
regression, a check of its own whatever the gap, and the writer keeps its covered row.

Each test writes a package of TOML files only (test_check_readings.Package); no file of it holds K
or KORE text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
import test_check_readings as tr  # noqa: E402

FIRST, SECOND, THIRD = (f'kk:t91-one-point#{r}' for r in ('first', 'second', 'third'))
CITE = tr.Default.CITE
SURVIVED = {'status': 'survived', 'killer': None}
CLEAN = {'strict': False, 'faults': [], 'stale': [], 'regressions': []}


def gaps(p):
    """reading id -> its gaps, for each row that has them."""
    return {r['id']: r.get(check.GAP) for r in p.report()['ids'] if check.GAP in r}


class Derived(unittest.TestCase):
    def test_no_mutant(self):
        # no mutation takes second or third; the default first has no mutant of its own, and its
        # alternatives have none: each wants one written
        p = tr.Package([tr.ONE], defaults=CITE)
        self.assertEqual(gaps(p), {FIRST: ['no-mutant'], SECOND: ['no-mutant'], THIRD: ['no-mutant']})

    def test_kill_unrecorded(self):
        # a mutant takes second, kink.lock records no kill of it: the next record
        for lock in ('', tr.verdict('t91-second-taken', **SURVIVED)):
            p = tr.Package([tr.ONE], defaults=CITE,
                           mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-third-taken', 'x'),
                           lock=lock + tr.verdict('t91-third-taken'))
            self.assertEqual(gaps(p), {FIRST: ['kill-unrecorded'], SECOND: ['kill-unrecorded']}, lock)

    def test_a_default_has_every_gap_of_its_alternatives(self):
        # second mutated and unkilled, third with no mutant: the default wants both, in order
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        self.assertEqual(gaps(p)[FIRST], ['no-mutant', 'kill-unrecorded'])
        self.assertEqual(gaps(p)[SECOND], ['kill-unrecorded'])

    def test_waived(self):
        # a waiver carries second's survivor (or its kill): the waiver's ticket, never the next record
        for lock in (tr.verdict('t91-second-taken', **SURVIVED), tr.verdict('t91-second-taken')):
            p = tr.Package([tr.ONE], defaults=CITE,
                           mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-third-taken', 'x'),
                           lock=lock + tr.verdict('t91-third-taken'), flow=tr.waiver('t91-second-taken'))
            self.assertEqual(gaps(p), {FIRST: ['waived'], SECOND: ['waived']})

    def test_an_unwaived_survivor_beside_a_waived_one_is_kill_unrecorded(self):
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-second-taken-a', 'x'),
                       flow=tr.waiver('t91-second-taken'))
        self.assertEqual(gaps(p)[SECOND], ['kill-unrecorded'])

    def test_no_citing_rule(self):
        # every alternative killed, no DEFAULTS.toml row: the choice rule and its row
        mutations, lock = tr.KILL_ALTERNATIVES
        p = tr.Package([tr.ONE], mutations=mutations, lock=lock)
        self.assertEqual(gaps(p), {FIRST: ['no-citing-rule']})
        p = tr.Package([tr.ONE], mutations=mutations, lock=lock, defaults=CITE)
        self.assertEqual(gaps(p), {})
        self.assertEqual(p.status(FIRST), 'covered-by-default')

    def test_a_missing_citing_rule_is_never_masked_by_a_missing_mutant(self):
        # a8's ruling (RBSTATUS2): no DEFAULTS.toml row and an alternative with no mutant are both
        # missing, so both are the default's gaps
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-third-taken', 'x'), lock=tr.verdict('t91-third-taken'))
        self.assertEqual(gaps(p)[FIRST], ['no-mutant', 'no-citing-rule'])
        p = tr.Package([tr.ONE])
        self.assertEqual(gaps(p)[FIRST], ['no-mutant', 'no-citing-rule'])
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-third-taken', 'x'))
        self.assertEqual(gaps(p)[FIRST], ['kill-unrecorded', 'no-citing-rule'])

    def test_policy(self):
        low, high, rest = (f'kk:t94-policy-rest#{r}' for r in ('low', 'high', 'rest'))
        controls = {'c1-low': '', 'c2-high': ''}

        def cite(pick_controls):
            return tr.cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate', ['low', 'high'],
                                  pick_controls)
        # the reading the policy never picks has no mutant: each pick wants it
        p = tr.Package([tr.POLICY_REST], controls=controls, defaults=cite({'low': ['c1-low'], 'high': ['c2-high']}))
        self.assertEqual(gaps(p), {low: ['no-mutant'], high: ['no-mutant'], rest: ['no-mutant']})
        # rest killed, high with no control
        p = tr.Package([tr.POLICY_REST], controls=controls, defaults=cite({'low': ['c1-low'], 'high': []}),
                       mutations=tr.mutation('t94-rest-taken', 'x'), lock=tr.verdict('t94-rest-taken'))
        self.assertEqual(gaps(p), {low: ['pick-without-control'], high: ['pick-without-control']})
        # rest unkilled as well: both gaps
        p = tr.Package([tr.POLICY_REST], controls=controls, defaults=cite({'low': ['c1-low'], 'high': []}),
                       mutations=tr.mutation('t94-rest-taken', 'x'))
        self.assertEqual(gaps(p)[low], ['kill-unrecorded', 'pick-without-control'])
        # no policy row
        p = tr.Package([tr.POLICY_REST], mutations=tr.mutation('t94-rest-taken', 'x'), lock=tr.verdict('t94-rest-taken'))
        self.assertEqual(gaps(p), {low: ['no-citing-rule'], high: ['no-citing-rule']})
        # no policy row and rest with no mutant: both
        p = tr.Package([tr.POLICY_REST])
        self.assertEqual(gaps(p)[low], ['no-mutant', 'no-citing-rule'])

    def test_an_alias_takes_its_target_gaps(self):
        import test_check_same_as as ts
        aliasing = ts.entry(ts.ALIASING, ts.alias('first', THIRD), ts.alias('second', SECOND))
        p = tr.Package([tr.ONE, aliasing], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        found = gaps(p)
        self.assertEqual(found[f'kk:{ts.ALIASING}#first'], found[THIRD])
        self.assertEqual(found[f'kk:{ts.ALIASING}#second'], ['kill-unrecorded'])
        # a target that is no reading of the catalogue
        p = tr.Package([tr.ONE, ts.entry(ts.ALIASING, ts.alias('first', 'kk:t91-one-point#gone'),
                                         ts.alias('second', SECOND))])
        self.assertEqual(gaps(p)[f'kk:{ts.ALIASING}#first'], ['alias-without-target'])

    def test_every_uncovered_row_has_its_gaps_and_no_covered_one_does(self):
        for p in (tr.Package([tr.ONE, tr.SEVERAL, tr.POLICY_REST], mutations=tr.mutation('t91-second-taken', 'x')),
                  tr.Package([tr.ONE, tr.SEVERAL, tr.POLICY_REST])):
            for row in p.report()['ids']:
                self.assertEqual(check.GAP in row, check.status_class(row['status']) == check.UNCOVERED, row)
                if check.GAP in row:
                    found = row[check.GAP]
                    # a non-empty list of distinct gaps, in GAPS's order
                    self.assertTrue(found, row)
                    self.assertEqual(found, [g for g in check.GAPS if g in found], row)

    def test_gap_list_refuses_none_and_an_unknown_gap(self):
        self.assertEqual(check.gap_list(['no-citing-rule', 'no-mutant', 'no-mutant'], 'x'),
                         ['no-mutant', 'no-citing-rule'])
        for wrong in ([], ['no-such-gap'], ['no-mutant', 'no-such-gap']):
            with self.assertRaises(ValueError):
                check.gap_list(wrong, 'x')


class Baseline(unittest.TestCase):
    def baseline(self, rows, evidence='', strict=False):
        return f'strict = {"true" if strict else "false"}\n[reading]\n{rows}[evidence]\n{evidence}'

    def test_the_writer_writes_one_gap_as_a_string_and_several_as_a_list(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn('uncovered by gap: 2 no-mutant, 2 kill-unrecorded (1 ids with several, counted under each)',
                      out)
        held = check.load_baseline(p.root)['reading']
        self.assertEqual(held, {FIRST: {'status': 'uncovered', 'gap': ['no-mutant', 'kill-unrecorded']},
                                SECOND: {'status': 'uncovered', 'gap': 'kill-unrecorded'},
                                THIRD: {'status': 'uncovered', 'gap': 'no-mutant'}})
        self.assertEqual(p.verdict()[1], CLEAN)

    def test_held_gaps(self):
        self.assertEqual(check.held_gaps('no-mutant'), ['no-mutant'])
        self.assertEqual(check.held_gaps(['no-mutant', 'no-citing-rule']), ['no-mutant', 'no-citing-rule'])
        # the writer's form only: one gap is a string, several distinct ones are in GAPS's order
        for wrong in ('no-such-gap', '', [], ['no-mutant'], ['no-citing-rule', 'no-mutant'],
                      ['no-mutant', 'no-mutant'], ['no-mutant', 'no-such-gap'], 3):
            self.assertIsNone(check.held_gaps(wrong), wrong)

    def test_changed_gaps_are_stale(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'),
                       baseline=self.baseline(
                           f'"{FIRST}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
                           f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
                           f'"{THIRD}" = {{ status = "uncovered", waits_on = "H24" }}\n'))
        _, seen = p.verdict()
        # first gained kill-unrecorded beside no-mutant, second a mutant: stale, never a fault; third's
        # hand node is held until rewritten
        self.assertEqual(seen, {**CLEAN, 'stale': [
            f'{FIRST}: uncovered, gap no-mutant in the baseline, no-mutant+kill-unrecorded now',
            f'{SECOND}: uncovered, gap no-mutant in the baseline, kill-unrecorded now']})
        # the same list held: nothing
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'),
                       baseline=self.baseline(
                           f'"{FIRST}" = {{ status = "uncovered", gap = ["no-mutant", "kill-unrecorded"] }}\n'
                           f'"{SECOND}" = {{ status = "uncovered", gap = "kill-unrecorded" }}\n'
                           f'"{THIRD}" = {{ status = "uncovered", gap = "no-mutant" }}\n'))
        self.assertEqual(p.verdict()[1], CLEAN)

    def test_a_gap_of_no_form_is_a_fault(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            f'"{FIRST}" = {{ status = "uncovered", gap = ["no-mutant"] }}\n'
            f'"{SECOND}" = {{ status = "uncovered", gap = "no-such-gap" }}\n'
            f'"{THIRD}" = {{ status = "uncovered", gap = ["no-citing-rule", "no-mutant"] }}\n'))
        faults = p.verdict()[1]['faults']
        self.assertEqual([f.split(':', 2)[1] for f in faults],
                         ['t91-one-point#first', 't91-one-point#second', 't91-one-point#third'])
        self.assertTrue(all('in the baseline is no gap and no list of two or more distinct gaps' in f for f in faults))

    def test_an_uncovered_row_with_neither_gap_nor_node_is_a_fault(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            f'"{FIRST}" = {{ status = "uncovered" }}\n'
            f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
            f'"{THIRD}" = {{ status = "uncovered", waits_on = "UNASSIGNED" }}\n'))
        self.assertEqual(p.verdict()[1]['faults'], [f'{FIRST}: {check.NO_NODE}', f'{THIRD}: {check.NO_NODE}'])

    def test_a_new_uncovered_id_names_its_gaps(self):
        p = tr.Package([tr.ONE], baseline=self.baseline(
            f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
            f'"{THIRD}" = {{ status = "uncovered", gap = "no-mutant" }}\n'))
        self.assertEqual(p.verdict()[1]['faults'], [
            f'{FIRST}: uncovered and not in the baseline (check.py --readings-baseline writes it with its gap, '
            'no-mutant+no-citing-rule)'])

    def test_the_run_counts_the_gaps(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        report, seen = p.verdict()
        self.assertEqual(report['gaps'], {'no-mutant': 2, 'kill-unrecorded': 2})
        self.assertEqual(report['gaps_several'], 1)
        self.assertIn('readings gaps of the uncovered ids: 2 no-mutant, 2 kill-unrecorded (1 ids with several, '
                      'counted under each); 0 behind or at a ticket, apart (what each is missing, derived; '
                      'check.py, GAPS)', check.readings_lines(report, seen))
        p = tr.Package([tr.ONE], defaults=CITE)
        report, seen = p.verdict()
        self.assertIn('readings gaps of the uncovered ids: 3 no-mutant; 0 behind or at a ticket, apart (what each '
                      'is missing, derived; check.py, GAPS)', check.readings_lines(report, seen))

    def test_a_row_behind_a_ticket_is_counted_apart_and_written_with_its_node(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            tr.behind(THIRD, ('KK-A',))))
        report, _ = p.verdict()
        self.assertEqual(report['gaps'], {'no-mutant': 2})
        self.assertEqual(report['gaps_ticketed'], 1)
        p.main(['--readings-baseline'])
        self.assertNotIn(check.GAP, check.load_baseline(p.root)['reading'][THIRD])


class Regressions(unittest.TestCase):
    """Covered to uncovered is a fault whatever the gap (a8, RBSTATUS2): a check of its own against
    the committed baseline, and the writer keeps the covered row, so the ratchet only shrinks."""
    baseline = Baseline.baseline

    def held(self, status=None, evidence=None, strict=False):
        rows = ''.join(f'"{i}" = {{ status = "{s}" }}\n' for i, s in (status or {}).items())
        ev = ''.join(f'"{m}" = {{ status = "{s}" }}\n' for m, s in (evidence or {}).items())
        return self.baseline(rows, ev, strict)

    def test_a_regression_is_a_fault_whatever_the_gap(self):
        # second, held covered-by-mutant, is uncovered now with each gap a reading of its own can have
        for kw, gap in ((dict(), ['no-mutant']),
                        (dict(mutations=tr.mutation('t91-second-taken', 'x')), ['kill-unrecorded']),
                        (dict(mutations=tr.mutation('t91-second-taken', 'x'),
                              lock=tr.verdict('t91-second-taken', **SURVIVED), flow=tr.waiver('t91-second-taken')),
                         ['waived'])):
            p = tr.Package([tr.ONE], defaults=CITE, baseline=self.held({SECOND: 'covered-by-mutant'}), **kw)
            report, seen = p.verdict()
            self.assertEqual(gaps(p)[SECOND], gap)
            self.assertEqual(seen['regressions'], [f'{SECOND}: covered-by-mutant in the baseline, uncovered now'], gap)
            # the ratchet's own faults leave it to the regressions check
            self.assertFalse(any(f.startswith(f'{SECOND}:') for f in seen['faults']), seen['faults'])
            self.assertIn(f'readings regressions: would fail: {SECOND}: covered-by-mutant in the baseline, '
                          'uncovered now', check.readings_lines(report, seen))

    def test_each_covered_class_and_an_evidence_mutant(self):
        for cls in check.COVERED_CLASSES:
            p = tr.Package([tr.ONE], baseline=self.held({FIRST: cls}))
            self.assertEqual(p.verdict()[1]['regressions'], [f'{FIRST}: {cls} in the baseline, uncovered now'])
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-ev-evidence', tr.Evidence.TEXT),
                       baseline=self.held(evidence={'t91-ev-evidence': 'covered'}))
        self.assertEqual(p.verdict()[1]['regressions'],
                         ['evidence mutant t91-ev-evidence: covered in the baseline, uncovered now'])
        # uncovered held and uncovered now, or a class that is no covered one: no regression
        p = tr.Package([tr.ONE], baseline=self.held({FIRST: 'uncovered', SECOND: 'distinguishing-control'}))
        self.assertEqual(p.verdict()[1]['regressions'], [])

    def test_a_ticket_does_not_excuse_it(self):
        # third, held covered, is behind a ticket now: still a regression
        report = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(tr.behind(THIRD, ('KK-A',)))).report()
        row = next(r for r in report['ids'] if r['id'] == THIRD)
        self.assertIn(check.BEHIND_TICKET, row)
        found = check.regressions(report, {'reading': {THIRD: {'status': 'covered-by-default'}}})
        self.assertEqual(found, {'ids': {THIRD: 'covered-by-default'}, 'evidence': []})

    def test_strict_fails_the_run(self):
        def rows(strict):
            return self.baseline(f'"{FIRST}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
                                 f'"{SECOND}" = {{ status = "covered-by-mutant" }}\n'
                                 f'"{THIRD}" = {{ status = "uncovered", gap = "no-mutant" }}\n', strict=strict)
        p = tr.Package([tr.ONE], defaults=CITE, baseline=rows(True))
        report, seen = p.verdict()
        self.assertEqual(seen['faults'], [])
        self.assertTrue(check.readings_fail(report, seen))
        self.assertIn(f'readings regressions: FAIL: {SECOND}: covered-by-mutant in the baseline, uncovered now',
                      check.readings_lines(report, seen))
        # report only: printed, the run goes on
        p = tr.Package([tr.ONE], defaults=CITE, baseline=rows(False))
        self.assertFalse(check.readings_fail(*p.verdict()))

    def test_the_writer_keeps_the_covered_row(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-ev-evidence', tr.Evidence.TEXT),
                       baseline=self.held({SECOND: 'covered-by-mutant'}, evidence={'t91-ev-evidence': 'covered'}))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn('2 regressions kept covered (the ratchet only shrinks)', out)
        data = check.load_baseline(p.root)
        self.assertEqual(data['reading'][SECOND], {'status': 'covered-by-mutant'})
        self.assertEqual(data['evidence'], {'t91-ev-evidence': {'status': 'covered'}})
        # the rewritten baseline still faults it, until the reading is covered again
        _, seen = p.verdict()
        self.assertEqual(seen['regressions'], [
            f'{SECOND}: covered-by-mutant in the baseline, uncovered now',
            'evidence mutant t91-ev-evidence: covered in the baseline, uncovered now'])
        self.assertEqual(seen['faults'], [])
        # covered again: a written baseline holds it covered and nothing faults
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'),
                       lock=tr.verdict('t91-second-taken'), baseline=self.held({SECOND: 'covered-by-mutant'}))
        self.assertEqual(p.verdict()[1]['regressions'], [])


if __name__ == '__main__':
    unittest.main()
