#!/usr/bin/env python3
"""Tests of FRONTEND-TESTS.toml's start-builder rows (k-rust-a8, option A, 2026-11-30):
python3 -I tools/test_check_start_builder.py.

A [[control]] row with `subject = "start-builder"` names an alternative of a point the registry
decides by a default that native/DEFAULTS-EXEMPT.toml classes frontend. The row records the kill of
the builder variant that takes its reading (the reading's --mutant-name), its test the killer: the
test runs k-rust's start builder, pins what it writes under the default, and fails under the
variant. The reading is covered-by-krs-case, and the default, as any default, once every other
reading of its point is killed. The row is of its point: the entry's other points stay kore.k's.

Each test writes a package of TOML files only, through test_check_readings's Package. No file here
holds KORE or K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
from test_check_exempt import exempt  # noqa: E402
from test_check_readings import ONE, REGISTRY, SEVERAL, Package, frontend, mutation, row  # noqa: E402

status_class = check.status_class
PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIRST, SECOND, THIRD = (f'kk:t91-one-point#{r}' for r in ('first', 'second', 'third'))
RS = 'krs/crates/krs-exec/tests/frontend_readings.rs'
SECOND_TEST, THIRD_TEST, PLAIN_TEST = (f'{RS}::t91_{t}' for t in ('second', 'third', 'plain'))
COVERED = check.COVERED_BY_KRS_CASE
EXEMPT_PATH = os.path.join('native', check.EXEMPT_FILE)


def start_row(reading, test, **extra):
    return frontend({'subject': check.START_BUILDER, 'reading': reading, 'test': test, **extra})


class StartBuilder(unittest.TestCase):
    def package(self, rows, cls='frontend', registry=REGISTRY, **kw):
        p = Package([ONE], registry=registry, **kw)
        p.write(check.FRONTEND_FILE, rows)
        if cls is not None:
            p.write(EXEMPT_PATH, exempt('one-meaning', cls=cls))
        return p

    def faults(self, rows, **kw):
        return self.package(rows, **kw).report()['frontend']['faults']

    def test_every_alternative_killed_covers_the_point(self):
        report = self.package(start_row(SECOND, SECOND_TEST) + start_row(THIRD, THIRD_TEST)).report()
        status = {r['id']: r['status'] for r in report['ids']}
        self.assertEqual(status[SECOND], f'{COVERED}({SECOND_TEST})')
        self.assertEqual(status[THIRD], f'{COVERED}({THIRD_TEST})')
        # the default is covered by the tests that pin its outcome and kill each alternative's mutant
        self.assertEqual(status[FIRST], f'{COVERED}({SECOND_TEST}, {THIRD_TEST})')
        # each row is the record of its builder variant's kill, its test the killer
        killers = {r['id']: r.get('killers') for r in report['ids']}
        self.assertEqual(killers[SECOND], {'t91-second-taken': SECOND_TEST})
        self.assertEqual(killers[THIRD], {'t91-third-taken': THIRD_TEST})
        self.assertEqual(killers[FIRST], {'t91-second-taken': SECOND_TEST, 't91-third-taken': THIRD_TEST})
        front = report['frontend']
        # no evidence.json records kompile's rejection: a start-builder entry is no frontend-only one
        self.assertEqual(front['faults'], [])
        self.assertEqual(front['ids'], [FIRST, SECOND, THIRD])
        self.assertEqual(front['counts'], {COVERED: 3, check.DISTINGUISHING_CONTROL: 0, check.UNCOVERED: 0})
        self.assertEqual(front['tests'], {SECOND: SECOND_TEST, THIRD: THIRD_TEST})
        # out of kore.k's counts, and the exemption still holds
        self.assertEqual(sum(report['counts'].values()), 0)
        self.assertEqual(report['premcheck']['faults'], [])
        lines = check.readings_lines(report, check.ratchet(report, None))
        self.assertTrue(any(line.startswith('frontend: 3 frontend ids: 3 covered, 0 with a distinguishing '
                                            'control, 0 with no control') for line in lines), lines)

    def test_an_alternative_without_a_row_leaves_it_and_the_default_uncovered(self):
        rows = {r['id']: r for r in self.package(start_row(SECOND, SECOND_TEST)).report()['ids']}
        self.assertEqual(rows[SECOND]['status'], f'{COVERED}({SECOND_TEST})')
        self.assertEqual(rows[THIRD]['status'], f'{check.UNCOVERED}({check.NO_KRS_CASE})')
        # the default names the alternative whose builder variant no row records killed
        self.assertEqual(rows[FIRST]['status'], f'{check.UNCOVERED}(alternatives without their builder '
                                                f'variant killed: {THIRD}; {check.FRONTEND_FILE})')
        self.assertNotIn('killers', rows[FIRST])
        for hid in (FIRST, THIRD):
            self.assertEqual(rows[hid][check.GAP], [check.GAP_NO_KRS_CONTROL])

    def test_the_row_must_name_an_alternative(self):
        faults = self.faults(start_row(FIRST, SECOND_TEST))
        self.assertEqual(len(faults), 1, faults)
        self.assertIn("is its point's default", faults[0])

    def test_subject_member_and_form(self):
        for rows, part in ((frontend({'subject': 'elsewhere', 'reading': SECOND, 'test': SECOND_TEST}),
                            "subject 'elsewhere' is none of start-builder"),
                           (start_row(SECOND, SECOND_TEST, member='a'), 'a start-builder row names no member'),
                           (start_row(SECOND, 'not a test'), "test 'not a test' is not <path>.rs::<test name>"),
                           (start_row('kk:t91-one-point#fourth', SECOND_TEST), 'is no reading id of the catalogue')):
            faults = self.faults(rows)
            self.assertEqual(len(faults), 1, (rows, faults))
            self.assertIn(f'{check.FRONTEND_FILE} [[control]] 1: ', faults[0])
            self.assertIn(part, faults[0])

    def test_the_point_must_be_decided_and_exempt_as_frontend(self):
        part = f'no point the registry decides by a default that native/{check.EXEMPT_FILE} classes frontend'
        for kw in ({'cls': None}, {'cls': 'equivalence'},
                   {'registry': row('one-meaning', 'kk:t91-one-point', status='open')}):
            faults = self.faults(start_row(SECOND, SECOND_TEST), **kw)
            self.assertEqual(len(faults), 1, (kw, faults))
            self.assertIn(part, faults[0])

    def test_a_reading_a_mutant_takes_is_a_fault(self):
        faults = self.faults(start_row(SECOND, SECOND_TEST), mutations=mutation('t91-second-taken', 'x'))
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('is taken by a mutant: t91-second-taken', faults[0])

    def test_no_row_of_another_kind_names_the_point(self):
        faults = self.faults(start_row(SECOND, SECOND_TEST) + frontend((THIRD, PLAIN_TEST)))
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('kk:t91-one-point is named by a start-builder row ([[control]] 1) already', faults[0])

    def several(self, rows):
        """SEVERAL (left: rest, left-own the default; right: rest the default), its left point's
        parameter exempt as frontend: a start-builder row may name the left point alone."""
        p = Package([SEVERAL])
        p.write(check.FRONTEND_FILE, rows)
        p.write(EXEMPT_PATH, exempt('left-meaning'))
        return p.report()

    def test_a_row_is_of_its_point_not_of_its_entry(self):
        left_rest, left_own, right_rest = (f'kk:t92-several-points/{p}' for p in
                                           ('left#rest', 'left#left-own', 'right#rest'))
        test = f'{RS}::t92_left_rest'
        report = self.several(start_row(left_rest, test))
        rows = {r['id']: r for r in report['ids']}
        # the left point's readings are frontend ids, covered by the kill the row records
        self.assertEqual(rows[left_rest]['status'], f'{COVERED}({test})')
        self.assertEqual(rows[left_own]['status'], f'{COVERED}({test})')
        self.assertEqual(report['frontend']['ids'], [left_rest, left_own])
        # the right point stays kore.k's: no frontend id, in kore.k's counts, its default uncovered
        # for want of a citing rule as any kore.k default
        self.assertFalse(rows[right_rest]['frontend'])
        self.assertEqual(sum(report['counts'].values()), 1)
        self.assertEqual(status_class(rows[right_rest]['status']), check.UNCOVERED)
        self.assertIn('no citing rule', rows[right_rest]['status'])
        # the start-builder point holds no kompile rejection, and nothing else asks for one
        self.assertEqual(report['frontend']['faults'], [])

    def test_a_plain_row_at_the_other_point_still_needs_kompile_rejection(self):
        right_rest = 'kk:t92-several-points/right#rest'
        report = self.several(start_row('kk:t92-several-points/left#rest', f'{RS}::t92_left_rest')
                              + frontend((right_rest, PLAIN_TEST)))
        faults = report['frontend']['faults']
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('kk:t92-several-points: evidence.json records no kompile exit', faults[0])

    def test_the_ratchet_holds_the_class(self):
        rows = start_row(SECOND, SECOND_TEST) + start_row(THIRD, THIRD_TEST)
        held = ''.join(f'"{h}" = {{ status = "{COVERED}" }}\n' for h in (FIRST, SECOND, THIRD))
        _, seen = self.package(rows, baseline=f'strict = true\n[reading]\n{held}').verdict()
        self.assertEqual((seen['faults'], seen['stale'], seen['regressions']), ([], [], []))
        # covered in the baseline, uncovered now (the row gone): a regression
        _, seen = self.package(frontend(), baseline=f'strict = true\n[reading]\n{held}').verdict()
        self.assertTrue(any(f'{SECOND}: {COVERED} in the baseline' in f for f in seen['regressions']),
                        seen['regressions'])

    def test_the_catalogue_covers_t439_by_its_start_builder_row(self):
        report = check.reading_coverage(PACKAGE)
        status = {r['id']: r['status'] for r in report['ids']}
        test = f'{RS}::t439_counter_unstated'
        for reading in ('counter-unstated', 'initializer-value'):
            self.assertEqual(status[f'kk:t439-kompiled-start#{reading}'], f'{COVERED}({test})')
        self.assertEqual(report['frontend']['faults'], [])


if __name__ == '__main__':
    unittest.main()
