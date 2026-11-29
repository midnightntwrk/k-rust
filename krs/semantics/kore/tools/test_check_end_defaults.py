#!/usr/bin/env python3
"""Tests of check.py's END_DEFAULTS check (k-rust-a8's ruling 2, 2026-11-28): a control's
`defaults = {parameter = reading}` and `[[end.spurious]]` markers against the kills native/kink.lock
records, both ways: python3 -I tools/test_check_end_defaults.py.

The controls, the decided parameters, the takers, the lock and the mutants are built as dicts, the
structured forms check's readers give; the file readers are tested over TOML written to a temporary
package. No test here holds KORE or K text."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

CTRL = 'c900-fixture'
OTHER = 'c901-fixture'
DOC = f'native/controls/{CTRL}/kore-k.toml'
OTHER_DOC = f'native/controls/{OTHER}/kore-k.toml'
DECIDED = {
    'one-param': {'entry': 't90-one', 'point': 't90-one', 'readings': ['dflt'], 'policy': False},
    'pol-param': {'entry': 't91-pol', 'point': 't91-pol', 'readings': ['pick-a', 'pick-b'], 'policy': True},
}
TAKERS = {('t90-one', 'other'): ['t90-other-taken'],
          ('t91-pol', 'pick-a'): ['t91-pick-a-taken'],
          ('t91-pol', 'pick-b'): ['t91-pick-b-taken'],
          ('t91-pol', 'rest'): ['t91-rest-taken']}
MUTANTS = {'t90-other-taken', 't91-pick-a-taken', 't91-pick-b-taken', 't91-rest-taken', 'unrelated'}
KNOWN = {CTRL, OTHER}


def ctrl(defaults=None, spurious=None):
    return {'defaults': defaults or {}, 'spurious': spurious or {}}


def killed(doc):
    return {'status': 'killed', 'killer': doc, 'control': check.control_of(doc)}


SURVIVED = {'status': 'survived', 'killer': None, 'control': None}


class Check(unittest.TestCase):
    def run_check(self, controls, lock, known=KNOWN):
        return check.end_defaults_check(controls, DECIDED, TAKERS, lock, known, MUTANTS)

    def statuses(self, out):
        return [(c, p, s) for c, p, _, s, _ in out['rows']]

    def test_control_of(self):
        self.assertEqual(check.control_of(DOC), CTRL)
        self.assertEqual(check.control_of(f'native/controls/{CTRL}/kore-k.t03-x.y.toml'), CTRL)
        self.assertIsNone(check.control_of('texts/t90-one/kore-k.toml'))
        self.assertIsNone(check.control_of(None))

    def test_a_held_by_the_recorded_killer(self):
        out = self.run_check({CTRL: ctrl({'one-param': 'dflt'})}, {'t90-other-taken': killed(DOC)})
        self.assertEqual(out['faults'], [])
        self.assertEqual(self.statuses(out), [(CTRL, 'one-param', check.HELD)])

    def test_a_pending_where_the_mutant_has_no_row(self):
        out = self.run_check({CTRL: ctrl({'one-param': 'dflt'})}, {})
        self.assertEqual(out['faults'], [])
        self.assertEqual(self.statuses(out), [(CTRL, 'one-param', check.PENDING_RECORD)])

    def test_a_pending_where_the_control_is_newer_than_the_lock(self):
        out = self.run_check({CTRL: ctrl({'one-param': 'dflt'})}, {'t90-other-taken': killed(OTHER_DOC)},
                             known={OTHER})
        self.assertEqual(self.statuses(out), [(CTRL, 'one-param', check.PENDING_RECORD)])

    def test_a_unattested_where_another_document_is_the_killer(self):
        controls = {CTRL: ctrl({'one-param': 'dflt'}), OTHER: ctrl({'one-param': 'dflt'})}
        out = self.run_check(controls, {'t90-other-taken': killed(OTHER_DOC)})
        self.assertEqual(out['faults'], [])
        self.assertIn((CTRL, 'one-param', check.UNATTESTED), self.statuses(out))
        self.assertIn((OTHER, 'one-param', check.HELD), self.statuses(out))

    def test_a_fault_where_every_alternative_survives(self):
        out = self.run_check({CTRL: ctrl({'one-param': 'dflt'})}, {'t90-other-taken': SURVIVED})
        self.assertTrue(any('every alternative mutant survives' in f for f in out['faults']), out)

    def test_a_fault_unknown_parameter_and_reading(self):
        out = self.run_check({CTRL: ctrl({'nope': 'dflt', 'one-param': 'other'})}, {})
        self.assertTrue(any('nope is no parameter' in f for f in out['faults']), out)
        self.assertTrue(any('other is not its default reading or a pick' in f for f in out['faults']), out)

    def test_a_fault_where_no_mutant_takes_another_reading(self):
        decided = dict(DECIDED, lone={'entry': 't92', 'point': 't92', 'readings': ['d'], 'policy': False})
        out = check.end_defaults_check({CTRL: ctrl({'lone': 'd'})}, decided, TAKERS, {}, KNOWN, MUTANTS)
        self.assertTrue(any('no mutant takes another reading' in f for f in out['faults']), out)

    def test_waiting_ticket_where_no_mutant_and_the_expectation_is_waived(self):
        decided = dict(DECIDED, lone={'entry': 't92', 'point': 't92', 'readings': ['d'], 'policy': False})
        out = check.end_defaults_check({CTRL: ctrl({'lone': 'd'})}, decided, TAKERS, {}, KNOWN, MUTANTS,
                                       {CTRL: 'KK-FIXTURE'})
        self.assertEqual(out['faults'], [])
        self.assertIn((CTRL, 'lone', check.WAITING_TICKET), self.statuses(out))
        # a waiver of another control leaves the fault
        out = check.end_defaults_check({CTRL: ctrl({'lone': 'd'})}, decided, TAKERS, {}, KNOWN, MUTANTS,
                                       {'c999-other': 'KK-FIXTURE'})
        self.assertTrue(any('no mutant takes another reading' in f for f in out['faults']), out)

    def test_a_policy_pick_rests_on_the_other_readings(self):
        # pick-a's alternatives are pick-b's and rest's mutants, never pick-a's own
        out = self.run_check({CTRL: ctrl({'pol-param': 'pick-a'})},
                             {'t91-pick-a-taken': killed(DOC), 't91-pick-b-taken': SURVIVED,
                              't91-rest-taken': SURVIVED})
        self.assertTrue(any('every alternative mutant survives' in f for f in out['faults']), out)
        out = self.run_check({CTRL: ctrl({'pol-param': 'pick-a'})},
                             {'t91-pick-a-taken': SURVIVED, 't91-pick-b-taken': killed(DOC),
                              't91-rest-taken': SURVIVED})
        self.assertEqual(self.statuses(out), [(CTRL, 'pol-param', check.HELD)])

    def test_b_a_recorded_kill_without_the_parameter_faults(self):
        out = self.run_check({CTRL: ctrl()}, {'t90-other-taken': killed(DOC)})
        self.assertTrue(any(f.startswith(f'{CTRL}: kills t90-other-taken') and 'one-param' in f
                            for f in out['faults']), out)

    def test_b_a_control_without_end_toml_keys_faults_too(self):
        out = self.run_check({}, {'t90-other-taken': killed(DOC)})
        self.assertTrue(any(f.startswith(f'{CTRL}: kills') for f in out['faults']), out)

    def test_b_any_pick_mutant_of_a_policy_binds(self):
        out = self.run_check({CTRL: ctrl()}, {'t91-pick-a-taken': killed(DOC)})
        self.assertTrue(any('pol-param' in f for f in out['faults']), out)

    def test_b_spurious_marker_exempts(self):
        out = self.run_check({CTRL: ctrl(spurious={'t90-other-taken': 'the end parts for another reason'})},
                             {'t90-other-taken': killed(DOC)})
        self.assertEqual(out['faults'], [])

    def test_b_kills_by_entries_bind_nothing(self):
        out = self.run_check({}, {'t90-other-taken': killed('texts/t90-one/kore-k.toml')})
        self.assertEqual(out['faults'], [])

    def test_spurious_marker_faults(self):
        out = self.run_check({CTRL: ctrl(spurious={'missing': 'r', 'unrelated': 'r', 't90-other-taken': ' '})}, {})
        faults = out['faults']
        self.assertTrue(any('spurious missing: no mutant' in f for f in faults), faults)
        self.assertTrue(any('spurious unrelated: no decided parameter' in f for f in faults), faults)
        self.assertTrue(any('spurious t90-other-taken: no reason' in f for f in faults), faults)


class Readers(unittest.TestCase):
    def test_end_toml_and_lock(self):
        with tempfile.TemporaryDirectory() as package:
            cdir = os.path.join(package, 'native', 'controls', CTRL)
            os.makedirs(cdir)
            with open(os.path.join(cdir, 'end.toml'), 'w') as f:
                f.write('module = "M"\nargument = "a"\n\n[[end]]\nfinals = []\n'
                        'defaults = {one-param = "dflt"}\n\n[[end.spurious]]\n'
                        'mutant = "t90-other-taken"\nreason = "r"\n\n'
                        '[[end]]\nreadings = ["kk:t03-applied-rule-blocks#applied-blocks"]\nfinals = []\n')
            with open(os.path.join(package, 'native', 'kink.lock'), 'w') as f:
                f.write('schema = "kink-flow-verdicts"\n\n[run]\n\n[[run.mutation]]\nid = "t90-other-taken"\n'
                        f'status = "killed"\nkiller = "{DOC}"\n\n[[run.mutation]]\nid = "t91-rest-taken"\n'
                        'status = "survived"\n\n[compare]\n\n[[compare.verdict]]\n'
                        f'program = "{OTHER_DOC}"\n')
            self.assertEqual(check.control_end_defaults(package),
                             {CTRL: {'defaults': {'one-param': 'dflt'}, 'spurious': {'t90-other-taken': 'r'}}})
            lock, known = check.lock_evidence(package)
            self.assertEqual(lock['t90-other-taken']['control'], CTRL)
            self.assertEqual(lock['t91-rest-taken']['status'], 'survived')
            self.assertEqual(known, {OTHER})

    def test_decided_parameters(self):
        entries = [{'id': 't90-one', 'reading': [{'name': 'dflt'}, {'name': 'other'}],
                    'default': {'parameter': 'one-param', 'reading': 'dflt'}},
                   {'id': 't91-pol', 'reading': [{'name': 'pick-a'}, {'name': 'pick-b'}],
                    'default': {'parameter': 'pol-param', 'policy': 'p', 'picks': ['pick-a', 'pick-b']}}]
        self.assertEqual(check.decided_parameters(entries), DECIDED)


if __name__ == '__main__':
    unittest.main()
