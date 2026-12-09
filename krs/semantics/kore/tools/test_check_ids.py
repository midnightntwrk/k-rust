#!/usr/bin/env python3
"""Tests of check.py's id-number uniqueness (a8, 2026-11-30): python3 tools/test_check_ids.py.

Within each of cases/, texts/ and native/controls/, no two directories carry the same leading
number: two branches that each add c1258-* surface as a clash at whichever lands second. The
fixtures are empty directories under a temporary package; no test here holds KORE or K text."""
import contextlib
import io
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

CONTROLS = os.path.join(check.NATIVE, 'controls')


class Ids(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.package = self.tmp.name

    def tearDown(self):
        self.tmp.cleanup()

    def dirs(self, space, *names):
        for name in names:
            os.makedirs(os.path.join(self.package, space, name))

    def run_main(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check.main(['--no-run'], package=self.package)
        return code, out.getvalue().splitlines()

    def test_number_of_a_name(self):
        self.assertEqual(check.id_number('c1258-t397-inst', 'c'), 1258)
        self.assertEqual(check.id_number('t01-rule-applies', 't'), 1)
        self.assertEqual(check.id_number('c7', 'c'), 7)
        self.assertIsNone(check.id_number('t01-rule-applies', 'c'))
        self.assertIsNone(check.id_number('cx-no-number', 'c'))
        self.assertIsNone(check.id_number('README.md', 'c'))

    def test_distinct_numbers_are_no_clash(self):
        self.dirs(CONTROLS, 'c1258-a', 'c1259-b', 'c12-c')
        self.dirs('cases', 'c01-a', 'c02-b')
        self.dirs('texts', 't01-a', 't02-b')
        self.assertEqual(check.id_clash_faults(self.package), [])

    def test_a_control_clash_names_both_directories(self):
        self.dirs(CONTROLS, 'c1258-t397-inst', 'c1258-ite-inst', 'c1259-other')
        self.assertEqual(check.id_clash_faults(self.package),
                         [f'ids: FAIL {CONTROLS}: c1258 is the number of 2 directories: '
                          'c1258-ite-inst, c1258-t397-inst'])

    def test_numbers_compare_as_integers(self):
        self.dirs(CONTROLS, 'c0258-a', 'c258-b')
        self.assertEqual(check.id_clash_faults(self.package),
                         [f'ids: FAIL {CONTROLS}: c258 is the number of 2 directories: c0258-a, c258-b'])

    def test_case_and_text_clashes(self):
        self.dirs('cases', 'c05-a', 'c05-b', 'c05-c')
        self.dirs('texts', 't143-a', 't143-b')
        self.assertEqual(check.id_clash_faults(self.package),
                         ['ids: FAIL cases: c5 is the number of 3 directories: c05-a, c05-b, c05-c',
                          'ids: FAIL texts: t143 is the number of 2 directories: t143-a, t143-b'])

    def test_the_spaces_are_separate(self):
        self.dirs('cases', 'c60-a')
        self.dirs(CONTROLS, 'c60-b')
        self.assertEqual(check.id_clash_faults(self.package), [])

    def test_malformed_and_unnumbered_names_are_outside(self):
        self.dirs('malformed', 'n23-dup-module', 'n23-dup-sort')
        self.dirs(CONTROLS, 'scratch', 'x1-a', 'x1-b')
        os.makedirs(os.path.join(self.package, CONTROLS), exist_ok=True)
        with open(os.path.join(self.package, CONTROLS, 'c3-file'), 'w'):
            pass
        self.dirs(CONTROLS, 'c3-dir')
        self.assertEqual(check.id_clash_faults(self.package), [])

    def test_a_package_without_the_directories(self):
        self.assertEqual(check.id_clash_faults(self.package), [])

    def test_a_clash_fails_the_run(self):
        code, lines = self.run_main()
        self.assertEqual(code, 0, lines)
        self.dirs(CONTROLS, 'c1258-a', 'c1258-b')
        code, lines = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn(f'ids: FAIL {CONTROLS}: c1258 is the number of 2 directories: c1258-a, c1258-b', lines)
        self.assertTrue(lines[-1].startswith('FAIL kore-in-k:'), lines[-1])


if __name__ == '__main__':
    unittest.main()
