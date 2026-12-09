#!/usr/bin/env python3
"""Tests of PREMCHECK's exemptions (native/DEFAULTS-EXEMPT.toml, k-rust-a8, 2026-11-28):
python3 -I tools/test_check_exempt.py.

Each test writes a package of TOML files only, through test_check_readings's Package: an entry, a
registry, and, where a test needs them, native/DEFAULTS.toml, native/EQUIVALENT.toml,
native/UNMUTATED.toml and native/DEFAULTS-EXEMPT.toml. No file here holds KORE or K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
from test_check_readings import ONE, REGISTRY, Package, cite, record, row  # noqa: E402

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALTERNATIVES = ('kk:t91-one-point#second', 'kk:t91-one-point#third')


def exempt(parameter, cls='frontend', reason='decided where the input is written', extra=''):
    return f'[[exempt]]\nparameter = "{parameter}"\nclass = "{cls}"\nreason = "{reason}"\n{extra}'


def equivalent(*readings):
    return ''.join(f'[[equivalent]]\nreading = "{h}"\nargument = "no reading changes what kore.k reads"\n'
                   for h in readings)


class Exempt(unittest.TestCase):
    def prem(self, rows, registry=REGISTRY, defaults=None, unmutated=None, eq=None):
        p = Package([ONE], registry=registry, defaults=defaults, unmutated=unmutated)
        if rows is not None:
            p.write(os.path.join('native', check.EXEMPT_FILE), rows)
        if eq is not None:
            p.write(os.path.join('native', check.EQUIVALENT_FILE), eq)
        return p, p.report()['premcheck']

    def fault(self, rows, part, **kw):
        _, prem = self.prem(rows, **kw)
        self.assertEqual(prem['exempt'], {})
        self.assertEqual(len(prem['faults']), 1, prem['faults'])
        self.assertIn(f'{check.EXEMPT_FILE} [[exempt]] 1: ', prem['faults'][0])
        self.assertIn(part, prem['faults'][0])
        self.assertIn('one-meaning', prem['decided_without_row'])

    def test_no_file_exempts_nothing(self):
        _, prem = self.prem(None)
        self.assertEqual((prem['faults'], prem['exempt']), ([], {}))
        self.assertIn('one-meaning', prem['decided_without_row'])

    def test_frontend_row_leaves_the_count(self):
        p, prem = self.prem(exempt('one-meaning'))
        self.assertEqual(prem['faults'], [])
        self.assertEqual(prem['exempt'], {'one-meaning': {'class': 'frontend',
                                                          'reason': 'decided where the input is written'}})
        self.assertNotIn('one-meaning', prem['decided_without_row'])
        self.assertNotIn('cited_points', prem)
        # an exemption changes no reading's status: the default is still owed its citing rule
        self.assertIn('no citing rule', p.status('kk:t91-one-point#first'))

    def test_cited_row_is_a_fault(self):
        _, prem = self.prem(exempt('one-meaning'),
                            defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'))
        self.assertEqual(prem['exempt'], {})
        self.assertEqual(len(prem['faults']), 1, prem['faults'])
        self.assertIn('cited by a kore.k choice rule', prem['faults'][0])

    def test_row_not_decided_is_a_fault(self):
        _, prem = self.prem(exempt('one-meaning'), registry=row('one-meaning', 'kk:t91-one-point', status='open'))
        self.assertEqual(prem['exempt'], {})
        self.assertEqual(len(prem['faults']), 1, prem['faults'])
        self.assertIn('registry parameter one-meaning is not decided', prem['faults'][0])

    def test_unknown_parameter_is_a_fault(self):
        self.fault(exempt('no-such-meaning'), '0 registry rows name parameter no-such-meaning')

    def test_unknown_class_is_a_fault(self):
        self.fault(exempt('one-meaning', cls='elsewhere'), "class 'elsewhere' is none of")

    def test_form_faults(self):
        _, prem = self.prem('[[exempt]]\nparameter = "one-meaning"\nclass = "frontend"\nwhy = "x"\n')
        text = '\n'.join(prem['faults'])
        for part in ('unknown key why', 'reason is no non-empty string'):
            self.assertIn(part, text)
        self.assertEqual(prem['exempt'], {})
        _, prem = self.prem('exempt = 1\n')
        self.assertEqual(prem['faults'], [f'{check.EXEMPT_FILE}: exempt is no array of tables'])
        _, prem = self.prem('other = 1\n' + exempt('one-meaning'))
        self.assertIn(f'{check.EXEMPT_FILE}: unknown top-level key', '\n'.join(prem['faults']))

    def test_twice_is_a_fault(self):
        _, prem = self.prem(exempt('one-meaning') + exempt('one-meaning', cls='frontend'))
        self.assertEqual(list(prem['exempt']), ['one-meaning'])
        self.assertEqual(len(prem['faults']), 1, prem['faults'])
        self.assertIn('[[exempt]] 2: another row (1) exempts one-meaning', prem['faults'][0])

    def test_equivalence_needs_the_point_recorded(self):
        self.fault(exempt('one-meaning', cls='equivalence'),
                   f'{check.EQUIVALENT_FILE} does not record kk:t91-one-point#second, kk:t91-one-point#third')
        # recorded in part: EQUIVALENT.toml's own check drops the records, so the exemption has none
        _, prem = self.prem(exempt('one-meaning', cls='equivalence'), eq=equivalent(ALTERNATIVES[0]))
        self.assertEqual(prem['exempt'], {})
        self.assertIn('does not record kk:t91-one-point#second', '\n'.join(prem['faults']))
        _, prem = self.prem(exempt('one-meaning', cls='equivalence'), eq=equivalent(*ALTERNATIVES))
        self.assertEqual(prem['faults'], [])
        self.assertEqual(prem['exempt']['one-meaning']['class'], 'equivalence')

    def test_no_instance_needs_the_records(self):
        self.fault(exempt('one-meaning', cls='no-instance'),
                   f'{check.UNMUTATED_FILE} does not record kk:t91-one-point#second, kk:t91-one-point#third')
        self.fault(exempt('one-meaning', cls='no-instance'), 'does not record kk:t91-one-point#third',
                   unmutated=record(ALTERNATIVES[0]))
        # an EQUIVALENT.toml record is no UNMUTATED.toml record
        self.fault(exempt('one-meaning', cls='no-instance'), f'{check.UNMUTATED_FILE} does not record',
                   eq=equivalent(*ALTERNATIVES))
        _, prem = self.prem(exempt('one-meaning', cls='no-instance'),
                            unmutated=''.join(record(h) for h in ALTERNATIVES))
        self.assertEqual(prem['faults'], [])
        self.assertEqual(prem['exempt']['one-meaning']['class'], 'no-instance')

    def test_fault_fails_the_run_and_is_printed(self):
        p, _ = self.prem(exempt('one-meaning', cls='equivalence'))
        report, verdict = p.verdict()
        self.assertTrue(check.readings_fail(report, verdict))
        lines = check.readings_lines(report, verdict)
        self.assertTrue(any(line.startswith(f'premcheck: FAIL {check.EXEMPT_FILE} [[exempt]] 1: ')
                            for line in lines))

    def test_summary_line_counts_by_class(self):
        p, _ = self.prem(exempt('one-meaning') + exempt('left-meaning', cls='frontend'))
        report, verdict = p.verdict()
        self.assertFalse(check.readings_fail(report, verdict))
        line = [x for x in check.readings_lines(report, verdict) if 'decided rows exempt' in x][0]
        self.assertIn('decided registry rows with no citation, 0 faults; 2 decided rows exempt '
                      f'(native/{check.EXEMPT_FILE}, 2 frontend)', line)

    def test_catalogue(self):
        prem = check.reading_coverage(PACKAGE)['premcheck']
        self.assertEqual([f for f in prem['faults'] if check.EXEMPT_FILE in f], [])
        self.assertEqual(set(prem['exempt']) & set(prem['decided_without_row']), set())
        classes = {p: e['class'] for p, e in prem['exempt'].items()}
        for parameter, cls in (('literal-two-token-productions', 'frontend'),
                               ('claim-without-path-attribute', 'frontend'),
                               ('start-counter', 'frontend'),
                               ('encodebytes-surrogate', 'no-instance'),
                               ('anywhere-production-value', 'equivalence'),
                               ('k-sequence-freeness', 'equivalence')):
            self.assertEqual(classes.get(parameter), cls, parameter)


if __name__ == '__main__':
    unittest.main()
