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
    'one-param': {'entry': 't90-one', 'point': 't90-one', 'points': ['t90-one'], 'readings': ['dflt'],
                  'policy': False, 'departures': []},
    'pol-param': {'entry': 't91-pol', 'point': 't91-pol', 'points': ['t91-pol'], 'readings': ['pick-a', 'pick-b'],
                  'policy': True, 'policy_name': 'p', 'departures': []},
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

    def test_a_the_policy_name_rests_on_every_reading(self):
        # k-rust-a8, 2026-11-30: at a policy parameter `defaults` may name the policy itself; its
        # alternatives are every reading's takers at the point, each pick's own among them
        out = self.run_check({CTRL: ctrl({'pol-param': 'p'})},
                             {'t91-pick-a-taken': killed(DOC), 't91-pick-b-taken': SURVIVED,
                              't91-rest-taken': SURVIVED})
        self.assertEqual(out['faults'], [])
        self.assertEqual(self.statuses(out), [(CTRL, 'pol-param', check.HELD)])
        out = self.run_check({CTRL: ctrl({'pol-param': 'p'})}, {})
        self.assertEqual(out['faults'], [])
        self.assertEqual(self.statuses(out), [(CTRL, 'pol-param', check.PENDING_RECORD)])
        out = self.run_check({CTRL: ctrl({'pol-param': 'p'})},
                             {'t91-pick-a-taken': SURVIVED, 't91-pick-b-taken': SURVIVED,
                              't91-rest-taken': SURVIVED})
        self.assertTrue(any('every alternative mutant survives' in f for f in out['faults']), out)

    def test_a_a_policy_name_is_its_own_rows_only(self):
        # another name at the policy parameter, and a policy's name at a parameter of one reading
        out = self.run_check({CTRL: ctrl({'pol-param': 'q', 'one-param': 'p'})}, {})
        faults = out['faults']
        self.assertTrue(any('pol-param = q: q is not its default reading or a pick (pick-a, pick-b), '
                            'nor its policy (p)' in f for f in faults), faults)
        self.assertTrue(any('one-param = p: p is not its default reading or a pick (dflt)' in f
                            and 'policy' not in f for f in faults), faults)
        # a policy parameter whose name was not read admits its picks only
        decided = dict(DECIDED, **{'pol-param': {k: v for k, v in DECIDED['pol-param'].items()
                                                 if k != 'policy_name'}})
        out = check.end_defaults_check({CTRL: ctrl({'pol-param': 'p'})}, decided, TAKERS, {}, KNOWN, MUTANTS)
        self.assertTrue(any('p is not its default reading or a pick' in f for f in out['faults']), out)

    def test_b_the_policy_name_answers_a_pick_kill(self):
        out = self.run_check({CTRL: ctrl({'pol-param': 'p'})}, {'t91-pick-b-taken': killed(DOC)})
        self.assertEqual(out['faults'], [])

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


# the points that take another entry's row (row_takers), and a departure at a settled point
# (settled_point, depart_mutants, departure_takers): entries and registry rows as tomllib gives them
READINGS3 = [{'name': 'closure-none'}, {'name': 'any-member'}, {'name': 'rest'}]
OWNER = {'id': 't95-owner', 'ruling': {'status': 'unsettled'}, 'reading': READINGS3,
         'default': {'parameter': 'owner-row', 'reading': 'rest'}}


def family(eid, **over):
    e = {'id': eid, 'ruling': {'status': 'unsettled'}, 'reading': READINGS3,
         'rests_on': ['kk:t405-hook-attribute', 'kk:t95-owner']}
    e.update(over)
    return e


ROW = {'name': 'owner-row', 'entry': 'kk:t95-owner', 'status': 'decided', 'default': 'rest'}
SETTLED = {'id': 't96-settled', 'ruling': {'status': 'settled'}}
DEPART_ROW = {'name': 'settled-depart', 'entry': 'kk:t96-settled', 'status': 'decided', 'kind': 'depart',
              'default': 'rest',
              'columns': [{'source': 'text', 'relation': 'departs', 'outcome': 'v', 'mutant': 'text-value',
                           'evidence': 'krs/semantics/kore/texts/t96-settled/entry.toml:3'},
                          {'source': 'llvm', 'relation': 'departs', 'outcome': 'w', 'mutant': 'llvm-value'},
                          {'source': 'haskell', 'outcome': 'unmeasured'}]}


class Takers(unittest.TestCase):
    def test_a_family_entry_takes_the_row(self):
        loaded = [OWNER, family('t97-fam'), family('t98-fam2')]
        self.assertEqual(check.row_takers(loaded, [ROW]), {'t95-owner': ['t97-fam', 't98-fam2']})
        d = check.decided_parameters(loaded, [ROW])['owner-row']
        self.assertEqual(d['points'], ['t95-owner', 't97-fam', 't98-fam2'])
        self.assertEqual(d['point'], 't95-owner')

    def test_no_link_off_the_structure(self):
        cases = {
            'its own default': family('t97-fam', default={'parameter': 'x', 'reading': 'rest'}),
            'settled': family('t97-fam', ruling={'status': 'settled'}),
            'other reading names': family('t97-fam', reading=[{'name': 'closure-none'}, {'name': 'rest'}]),
            'not resting on the owner': family('t97-fam', rests_on=['kk:t405-hook-attribute']),
            'several points': family('t97-fam', reading=[dict(r, points=['p']) for r in READINGS3]),
        }
        for why, e in cases.items():
            self.assertEqual(check.row_takers([OWNER, e], [ROW]), {}, why)
        # a row of its own
        own = dict(ROW, name='fam-row', entry='kk:t97-fam')
        self.assertEqual(check.row_takers([OWNER, family('t97-fam')], [ROW, own]), {})
        # two owners whose readings it names: no one row is named
        other = dict(OWNER, id='t94-other')
        two = family('t97-fam', rests_on=['kk:t95-owner', 'kk:t94-other'])
        self.assertEqual(check.row_takers([OWNER, other, two], [ROW, dict(ROW, name='other-row', entry='kk:t94-other')]), {})
        # no registry
        self.assertEqual(check.row_takers([OWNER, family('t97-fam')], None), {})

    def test_a_family_mutant_is_an_alternative(self):
        loaded = [OWNER, family('t97-fam')]
        decided = check.decided_parameters(loaded, [ROW])
        takers = {('t97-fam', 'closure-none'): ['t97-closure-none-taken']}
        doc = f'native/controls/{CTRL}/kore-k.toml'
        out = check.end_defaults_check({CTRL: ctrl({'owner-row': 'rest'})}, decided, takers,
                                       {'t97-closure-none-taken': killed(doc)}, KNOWN, {'t97-closure-none-taken'})
        self.assertEqual(out['faults'], [])
        self.assertEqual([(c, p, s) for c, p, _, s, _ in out['rows']], [(CTRL, 'owner-row', check.HELD)])
        # (b): its killer owes the parameter
        out = check.end_defaults_check({CTRL: ctrl()}, decided, takers,
                                       {'t97-closure-none-taken': killed(doc)}, KNOWN, {'t97-closure-none-taken'})
        self.assertTrue(any(f.startswith(f'{CTRL}: kills t97-closure-none-taken') and 'owner-row' in f
                            for f in out['faults']), out)
        # without the link the family mutant is no alternative: the fault the controls met
        out = check.end_defaults_check({CTRL: ctrl({'owner-row': 'rest'})}, check.decided_parameters(loaded), takers,
                                       {}, KNOWN, {'t97-closure-none-taken'})
        self.assertTrue(any('no mutant takes another reading at kk:t95-owner' in f for f in out['faults']), out)

    def test_a_settled_departure_decides_a_parameter(self):
        d = check.decided_parameters([SETTLED], [DEPART_ROW])
        self.assertEqual(d, {'settled-depart': {'entry': 't96-settled', 'point': 't96-settled',
                                                'points': ['t96-settled'], 'readings': ['rest'],
                                                'policy': False, 'departures': ['text-value', 'llvm-value']}})
        # its text column must cite the entry (settled_departure), and it is decided and of kind depart
        bad = dict(DEPART_ROW, columns=[dict(DEPART_ROW['columns'][0], evidence='elsewhere.toml')])
        self.assertEqual(check.decided_parameters([SETTLED], [bad]), {})
        self.assertEqual(check.decided_parameters([SETTLED], [dict(DEPART_ROW, kind=None)]), {})
        self.assertEqual(check.decided_parameters([SETTLED], [dict(DEPART_ROW, status='undecided')]), {})

    def test_a_settled_point_of_an_entry_of_several(self):
        entry = {'id': 't99-sev', 'ruling': {'status': 'unsettled'},
                 'reading': [{'name': 'a', 'points': ['open-one']}, {'name': 'b', 'points': ['open-one']}],
                 'default': [{'parameter': 'sev-open', 'point': 'open-one', 'reading': 'a'},
                             {'parameter': 'sev-settled', 'point': 'fixed', 'reading': 'rest'}]}
        rows = [{'name': 'sev-open', 'entry': 'kk:t99-sev', 'point': 'open-one', 'status': 'decided',
                 'kind': 'depart', 'default': 'a', 'columns': [{'source': 'llvm', 'mutant': 'b'}]},
                dict(DEPART_ROW, name='sev-settled', entry='kk:t99-sev', point='fixed')]
        d = check.decided_parameters([entry], rows)
        self.assertEqual(d['sev-settled']['point'], 't99-sev/fixed')
        self.assertEqual(d['sev-settled']['departures'], ['text-value', 'llvm-value'])
        # a point with readings takes its alternatives from them, not from the columns
        self.assertEqual(d['sev-open']['departures'], [])

    def test_departure_takers_by_the_name_rule(self):
        d = check.decided_parameters([SETTLED], [DEPART_ROW])
        mutants = ['t96-text-value-taken', 't96-llvm-value-taken-site', 't96-llvm-value-taken-two-words',
                   't96-rest-taken', 'unrelated']
        self.assertEqual(check.departure_takers(d, mutants, {'t96-text-value-taken': 'KK-X'}),
                         {('t96-settled', 'text-value'): [],
                          ('t96-settled', 'llvm-value'): ['t96-llvm-value-taken-site']})
        sev = {'p': {'entry': 't99-sev', 'point': 't99-sev/fixed', 'points': ['t99-sev/fixed'],
                     'readings': ['rest'], 'policy': False, 'departures': ['x']}}
        self.assertEqual(check.departure_takers(sev, ['t99-fixed-x-taken', 't99-x-taken']),
                         {('t99-sev/fixed', 'x'): ['t99-fixed-x-taken']})
        # held, and the fault where every one survives
        takers = check.departure_takers(d, mutants)
        out = check.end_defaults_check({CTRL: ctrl({'settled-depart': 'rest'})}, d, takers,
                                       {'t96-text-value-taken': killed(DOC), 't96-llvm-value-taken-site': SURVIVED},
                                       KNOWN, set(mutants))
        self.assertEqual([(c, p, s) for c, p, _, s, _ in out['rows']], [(CTRL, 'settled-depart', check.HELD)])
        out = check.end_defaults_check({CTRL: ctrl({'settled-depart': 'rest'})}, d, takers,
                                       {'t96-text-value-taken': SURVIVED, 't96-llvm-value-taken-site': SURVIVED},
                                       KNOWN, set(mutants))
        self.assertTrue(any('every alternative mutant survives' in f for f in out['faults']), out)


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

    def test_decided_parameters_carry_a_settled_departure_policy_name(self):
        # the registry path: a decided departure at a settled point whose row is a policy
        row = dict(DEPART_ROW, policy='per-case', picks=['text-value', 'llvm-value'])
        del row['default']
        d = check.decided_parameters([SETTLED], [row])['settled-depart']
        self.assertEqual((d['policy'], d['policy_name'], d['readings']),
                         (True, 'per-case', ['text-value', 'llvm-value']))
        # a row of one default carries no policy name
        self.assertNotIn('policy_name', check.decided_parameters([SETTLED], [DEPART_ROW])['settled-depart'])


if __name__ == '__main__':
    unittest.main()
