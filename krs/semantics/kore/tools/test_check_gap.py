#!/usr/bin/env python3
"""Tests of check.py's derived gap of an uncovered reading (a8, RBSTATUS, 2026-11-30):
python3 tools/test_check_gap.py.

An uncovered reading's gap is what it is missing, derived from the facts the coverage is computed
from (MUTATIONS.toml, kink.lock, FLOW.toml's mutation waivers, DEFAULTS.toml, FRONTEND-TESTS.toml),
never written by hand: no-mutant, kill-unrecorded, waived, no-citing-rule, pick-without-control,
no-krs-control, alias-without-target, the first in that order where a reading has several. The
baseline writer writes it in place of a hand node; the ratchet holds a gap that differs from the
present one as a stale row, and counts the uncovered ids by gap.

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


def gaps(p):
    """reading id -> its gap, for each row that has one."""
    return {r['id']: r.get(check.GAP) for r in p.report()['ids'] if check.GAP in r}


class Derived(unittest.TestCase):
    def test_no_mutant(self):
        # no mutation takes second or third; the default first has no mutant of its own, and its
        # alternatives have none: each wants one written
        p = tr.Package([tr.ONE], defaults=CITE)
        self.assertEqual(gaps(p), {FIRST: 'no-mutant', SECOND: 'no-mutant', THIRD: 'no-mutant'})

    def test_kill_unrecorded(self):
        # a mutant takes second, kink.lock records no kill of it: the next record
        for lock in ('', tr.verdict('t91-second-taken', **SURVIVED)):
            p = tr.Package([tr.ONE], defaults=CITE,
                           mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-third-taken', 'x'),
                           lock=lock + tr.verdict('t91-third-taken'))
            self.assertEqual(gaps(p), {FIRST: 'kill-unrecorded', SECOND: 'kill-unrecorded'}, lock)

    def test_a_default_takes_the_first_gap_of_its_alternatives(self):
        # second mutated and unkilled, third with no mutant: the default wants a mutant first
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        self.assertEqual(gaps(p)[FIRST], 'no-mutant')
        self.assertEqual(gaps(p)[SECOND], 'kill-unrecorded')

    def test_waived(self):
        # a waiver carries second's survivor (or its kill): the waiver's ticket, never the next record
        for lock in (tr.verdict('t91-second-taken', **SURVIVED), tr.verdict('t91-second-taken')):
            p = tr.Package([tr.ONE], defaults=CITE,
                           mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-third-taken', 'x'),
                           lock=lock + tr.verdict('t91-third-taken'), flow=tr.waiver('t91-second-taken'))
            self.assertEqual(gaps(p), {FIRST: 'waived', SECOND: 'waived'})

    def test_an_unwaived_survivor_beside_a_waived_one_is_kill_unrecorded(self):
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-second-taken', 'x') + tr.mutation('t91-second-taken-a', 'x'),
                       flow=tr.waiver('t91-second-taken'))
        self.assertEqual(gaps(p)[SECOND], 'kill-unrecorded')

    def test_no_citing_rule(self):
        # every alternative killed, no DEFAULTS.toml row: the choice rule and its row
        mutations, lock = tr.KILL_ALTERNATIVES
        p = tr.Package([tr.ONE], mutations=mutations, lock=lock)
        self.assertEqual(gaps(p), {FIRST: 'no-citing-rule'})
        p = tr.Package([tr.ONE], mutations=mutations, lock=lock, defaults=CITE)
        self.assertEqual(gaps(p), {})
        self.assertEqual(p.status(FIRST), 'covered-by-default')
        # with an alternative also bare, the mutant ranks first
        p = tr.Package([tr.ONE], mutations=tr.mutation('t91-third-taken', 'x'), lock=tr.verdict('t91-third-taken'))
        self.assertEqual(gaps(p)[FIRST], 'no-mutant')

    def test_policy(self):
        low, high, rest = (f'kk:t94-policy-rest#{r}' for r in ('low', 'high', 'rest'))
        controls = {'c1-low': '', 'c2-high': ''}

        def cite(pick_controls):
            return tr.cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate', ['low', 'high'],
                                  pick_controls)
        # the reading the policy never picks has no mutant: each pick wants it
        p = tr.Package([tr.POLICY_REST], controls=controls, defaults=cite({'low': ['c1-low'], 'high': ['c2-high']}))
        self.assertEqual(gaps(p), {low: 'no-mutant', high: 'no-mutant', rest: 'no-mutant'})
        # rest killed, high with no control
        p = tr.Package([tr.POLICY_REST], controls=controls, defaults=cite({'low': ['c1-low'], 'high': []}),
                       mutations=tr.mutation('t94-rest-taken', 'x'), lock=tr.verdict('t94-rest-taken'))
        self.assertEqual(gaps(p), {low: 'pick-without-control', high: 'pick-without-control'})
        # no policy row
        p = tr.Package([tr.POLICY_REST], mutations=tr.mutation('t94-rest-taken', 'x'), lock=tr.verdict('t94-rest-taken'))
        self.assertEqual(gaps(p), {low: 'no-citing-rule', high: 'no-citing-rule'})

    def test_an_alias_takes_its_target_gap(self):
        import test_check_same_as as ts
        aliasing = ts.entry(ts.ALIASING, ts.alias('first', THIRD), ts.alias('second', SECOND))
        p = tr.Package([tr.ONE, aliasing], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        found = gaps(p)
        self.assertEqual(found[f'kk:{ts.ALIASING}#first'], found[THIRD])
        self.assertEqual(found[f'kk:{ts.ALIASING}#second'], 'kill-unrecorded')
        # a target that is no reading of the catalogue
        p = tr.Package([tr.ONE, ts.entry(ts.ALIASING, ts.alias('first', 'kk:t91-one-point#gone'),
                                         ts.alias('second', SECOND))])
        self.assertEqual(gaps(p)[f'kk:{ts.ALIASING}#first'], 'alias-without-target')

    def test_every_uncovered_row_has_a_gap_and_no_covered_one_does(self):
        p = tr.Package([tr.ONE, tr.SEVERAL, tr.POLICY_REST], mutations=tr.mutation('t91-second-taken', 'x'))
        for row in p.report()['ids']:
            self.assertEqual(check.GAP in row, check.status_class(row['status']) == check.UNCOVERED, row)
            if check.GAP in row:
                self.assertIn(row[check.GAP], check.GAPS)


class Baseline(unittest.TestCase):
    def baseline(self, rows):
        return f'strict = false\n[reading]\n{rows}[evidence]\n'

    def test_the_writer_writes_each_gap(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn('uncovered by gap: 2 no-mutant, 1 kill-unrecorded', out)
        held = check.load_baseline(p.root)['reading']
        self.assertEqual(held, {FIRST: {'status': 'uncovered', 'gap': 'no-mutant'},
                                SECOND: {'status': 'uncovered', 'gap': 'kill-unrecorded'},
                                THIRD: {'status': 'uncovered', 'gap': 'no-mutant'}})
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': []})

    def test_a_changed_gap_is_stale(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'),
                       baseline=self.baseline(
                           f'"{FIRST}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
                           f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
                           f'"{THIRD}" = {{ status = "uncovered", waits_on = "H24" }}\n'))
        _, seen = p.verdict()
        # second gained a mutant: stale, never a fault; third's hand node is held until rewritten
        self.assertEqual(seen, {'strict': False, 'faults': [],
                                'stale': [f'{SECOND}: uncovered, gap no-mutant in the baseline, kill-unrecorded now']})

    def test_an_uncovered_row_with_neither_gap_nor_node_is_a_fault(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            f'"{FIRST}" = {{ status = "uncovered" }}\n'
            f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
            f'"{THIRD}" = {{ status = "uncovered", waits_on = "UNASSIGNED" }}\n'))
        self.assertEqual(p.verdict()[1]['faults'], [f'{FIRST}: {check.NO_NODE}', f'{THIRD}: {check.NO_NODE}'])

    def test_a_new_uncovered_id_names_its_gap(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            f'"{FIRST}" = {{ status = "uncovered", gap = "no-mutant" }}\n'
            f'"{SECOND}" = {{ status = "uncovered", gap = "no-mutant" }}\n'))
        self.assertEqual(p.verdict()[1]['faults'], [
            f'{THIRD}: uncovered and not in the baseline (check.py --readings-baseline writes it with its gap, '
            'no-mutant)'])

    def test_the_run_counts_the_gaps(self):
        p = tr.Package([tr.ONE], defaults=CITE, mutations=tr.mutation('t91-second-taken', 'x'))
        report, seen = p.verdict()
        self.assertEqual(report['gaps'], {'no-mutant': 2, 'kill-unrecorded': 1})
        self.assertIn('readings gaps of the uncovered ids: 2 no-mutant, 1 kill-unrecorded; 0 behind or at a '
                      'ticket, apart (what each is missing, derived; check.py, GAPS)',
                      check.readings_lines(report, seen))

    def test_a_row_behind_a_ticket_is_counted_apart_and_written_with_its_node(self):
        p = tr.Package([tr.ONE], defaults=CITE, baseline=self.baseline(
            tr.behind(THIRD, ('KK-A',))))
        report, _ = p.verdict()
        self.assertEqual(report['gaps'], {'no-mutant': 2})
        self.assertEqual(report['gaps_ticketed'], 1)
        p.main(['--readings-baseline'])
        self.assertNotIn(check.GAP, check.load_baseline(p.root)['reading'][THIRD])


if __name__ == '__main__':
    unittest.main()
