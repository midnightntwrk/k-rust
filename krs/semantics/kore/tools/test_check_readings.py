#!/usr/bin/env python3
"""Tests of check.py's readings report (MUTCHECK, MUTCHECK-2, PREMCHECK):
python3 tools/test_check_readings.py.

Each test writes a package of TOML files only: texts/<id>/entry.toml (an entry's id, readings and
default), native/READINGS.toml, native/controls/<c>/end.toml (blocks and the hypotheses they name),
native/MUTATIONS.toml (a mutant's id and misunderstanding), native/kink.lock (its verdict),
native/DEFAULTS.toml (the choice rules' citations, a policy row's controls per pick),
native/READINGS-BASELINE.toml (the ratchet), native/PREMISES.toml (premise families),
native/FLOW.toml (its mutation waivers alone), native/UNMUTATED.toml (the readings recorded with no
mutation) and a registry (open-points.toml). No file here holds KORE or K text: a block's end is a placeholder
string and a rule label an opaque string, never read."""
import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from unittest import mock
import weakref

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

ONE = '''id = "t91-one-point"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "first"
[[reading]]
name = "second"
[[reading]]
name = "third"
[default]
parameter = "one-meaning"
reading = "first"
decided_by = "KCore"
'''

SEVERAL = '''id = "t92-several-points"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "rest"
points = ["left", "right"]
[[reading]]
name = "left-own"
points = ["left"]
[[default]]
point = "left"
parameter = "left-meaning"
reading = "left-own"
decided_by = "KCore"
[[default]]
point = "right"
parameter = "right-meaning"
reading = "rest"
decided_by = "KCore"
'''

POLICY = '''id = "t93-policy"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "low"
[[reading]]
name = "high"
[default]
parameter = "pick-meaning"
policy = "least-candidate"
picks = ["low", "high"]
decided_by = "KCore"
'''


# a policy whose picks leave a reading out: rest is never picked
POLICY_REST = '''id = "t94-policy-rest"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "low"
[[reading]]
name = "high"
[[reading]]
name = "rest"
[default]
parameter = "pick-rest-meaning"
policy = "least-candidate"
picks = ["low", "high"]
decided_by = "KCore"
'''


def hypothesis(hid):
    return f'[[hypothesis]]\nid = "{hid}"\n'


def mutation(mid, text):
    return f'[[mutation]]\nid = "{mid}"\nmisunderstanding = "{text}"\n'


def verdict(mid, status='killed', killer='native/controls/c9-x/kore-k.toml'):
    row = f'[[run.mutation]]\nid = "{mid}"\nstatus = "{status}"\n'
    return row + (f'killer = "{killer}"\n' if killer else '')


def block(readings, unsupported=None):
    names = ', '.join(f'"{r}"' for r in readings)
    out = f'[[end]]\nreadings = [{names}]\n'
    return out + (f'unsupported = "{unsupported}"\n' if unsupported else 'finals = ["placeholder"]\n')


def cite(entry, parameter, reading, labels=('KORE-NATIVE.choice',), point=None, extra=''):
    names = ', '.join(f'"{label}"' for label in labels)
    out = f'[[default]]\nentry = "{entry}"\nparameter = "{parameter}"\nreading = "{reading}"\nlabels = [{names}]\n'
    return out + (f'point = "{point}"\n' if point else '') + extra


def cite_policy(entry, parameter, policy, picks, controls=None, labels=('KORE-NATIVE.choice',), extra=''):
    """A policy row; `controls` (pick -> control dirs) is written as its [default.controls] table."""
    names = ', '.join(f'"{label}"' for label in labels)
    listed = ', '.join(f'"{p}"' for p in picks)
    out = (f'[[default]]\nentry = "{entry}"\nparameter = "{parameter}"\npolicy = "{policy}"\n'
           f'picks = [{listed}]\nlabels = [{names}]\n{extra}')
    if controls is not None:
        out += '[default.controls]\n' + ''.join(
            f'"{p}" = [{", ".join(chr(34) + d + chr(34) for d in dirs)}]\n' for p, dirs in controls.items())
    return out


def row(name, entry, default=None, point=None, status='decided', policy=None, picks=()):
    out = f'[[parameter]]\nname = "{name}"\nentry = "{entry}"\nstatus = "{status}"\n'
    out += f'default = "{default}"\n' if default else ''
    out += f'policy = "{policy}"\n' if policy else ''
    out += f'picks = [{", ".join(chr(34) + p + chr(34) for p in picks)}]\n' if picks else ''
    return out + (f'point = "{point}"\n' if point else '')


# the registry of the fixtures: ONE, SEVERAL's two points and POLICY, as their [default]s say
REGISTRY = (row('one-meaning', 'kk:t91-one-point', 'first')
            + row('left-meaning', 'kk:t92-several-points', 'left-own', point='left')
            + row('right-meaning', 'kk:t92-several-points', 'rest', point='right')
            + row('pick-meaning', 'kk:t93-policy', policy='least-candidate', picks=('low', 'high'))
            + row('pick-rest-meaning', 'kk:t94-policy-rest', policy='least-candidate', picks=('high', 'low')))
KILL_ALTERNATIVES = (mutation('t91-second-taken', 'x') + mutation('t91-third-taken', 'x'),
                     verdict('t91-second-taken') + verdict('t91-third-taken'))


class Package:
    def __init__(self, entries, readings='', controls=None, mutations='', lock='', defaults=None,
                 registry=REGISTRY, baseline=None, premises=None, flow=None, unmutated=None):
        self.root = tempfile.mkdtemp()
        weakref.finalize(self, shutil.rmtree, self.root, True)
        for text in entries:
            eid = text.split('"', 2)[1]
            self.write(os.path.join('texts', eid, 'entry.toml'), text)
        self.write('native/READINGS.toml', readings)
        for c, text in (controls or {}).items():
            self.write(os.path.join('native', 'controls', c, 'end.toml'), 'module = "M"\n' + text)
        self.write('native/MUTATIONS.toml', mutations)
        self.write('native/kink.lock', 'schema = "kink-flow-verdicts"\n[run]\n' + lock)
        if defaults is not None:
            self.write('native/DEFAULTS.toml', defaults)
        if registry is not None:
            self.write('open-points.toml', registry)
        if baseline is not None:
            self.write('native/READINGS-BASELINE.toml', baseline)
        if premises is not None:
            self.write('native/PREMISES.toml', premises)
        if flow is not None:
            self.write('native/FLOW.toml', flow)
        if unmutated is not None:
            self.write('native/UNMUTATED.toml', unmutated)
        self.env = mock.patch.dict(os.environ, {check.OPEN_POINTS_ENV: os.path.join(self.root, 'open-points.toml')})

    def write(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write(text)

    def report(self):
        with self.env:
            return check.reading_coverage(self.root)

    def status(self, hid):
        return {r['id']: r['status'] for r in self.report()['ids']}[hid]

    def main(self, args):
        out = io.StringIO()
        with self.env, contextlib.redirect_stdout(out):
            code = check.main(args, package=self.root)
        return code, out.getvalue()

    def verdict(self):
        report = self.report()
        return report, check.ratchet(report, check.load_baseline(self.root))


class Names(unittest.TestCase):
    def test_one_point(self):
        self.assertEqual(check.mutant_name('t91-one-point', 'second'), 't91-second-taken')

    def test_several_points(self):
        self.assertEqual(check.mutant_name('t92-several-points', 'rest', 'left'), 't92-left-rest-taken')

    def test_case_number(self):
        self.assertEqual(check.mutant_name('c14-fn-undef', 'x'), 'c14-x-taken')

    def test_flag_prints_and_refuses(self):
        p = Package([ONE, SEVERAL])
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check.main(['--mutant-name', 'kk:t92-several-points/right#rest', 'kk:t91-one-point#third'],
                              package=p.root)
        self.assertEqual(code, 0)
        self.assertEqual(out.getvalue().split('\n'), ['kk:t92-several-points/right#rest t92-right-rest-taken',
                                                     'kk:t91-one-point#third t91-third-taken', ''])
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            # a reading of several points has no id without its point
            self.assertEqual(check.main(['--mutant-name', 'kk:t92-several-points#rest'], package=p.root), 1)


class Default(unittest.TestCase):
    """A default is covered iff (i) a DEFAULTS.toml row cites it and (ii) every alternative at its
    point has a killed mutant."""
    ID = 'kk:t91-one-point#first'
    CITE = cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first')

    def test_cited_and_alternatives_killed(self):
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1], defaults=self.CITE)
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertEqual(rows[self.ID]['status'], 'covered-by-default')
        self.assertEqual(rows[self.ID]['labels'], ['KORE-NATIVE.choice'])
        self.assertEqual(rows['kk:t91-one-point#second']['status'], 'covered-by-mutant(t91-second-taken)')

    def test_an_alternative_without_a_killed_mutant(self):
        for lock in (verdict('t91-second-taken'),
                     verdict('t91-second-taken') + verdict('t91-third-taken', status='survived', killer=None)):
            p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=lock, defaults=self.CITE)
            self.assertEqual(p.status(self.ID),
                             'uncovered(alternatives without a killed mutant: kk:t91-one-point#third)')

    def test_no_citing_rule(self):
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1])
        self.assertEqual(p.status(self.ID), 'uncovered(no citing rule (native/DEFAULTS.toml))')

    def test_never_covered_by_a_mutant_of_its_own(self):
        p = Package([ONE], mutations=mutation('t91-first-taken', 'x'), lock=verdict('t91-first-taken'))
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertEqual(rows[self.ID]['killed'], ['t91-first-taken'])
        self.assertTrue(rows[self.ID]['status'].startswith('uncovered(no citing rule'), rows[self.ID]['status'])

    def test_readings_row_and_control_cover_nothing(self):
        p = Package([ONE], hypothesis(self.ID), {'c9-x': block([self.ID])})
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertTrue(rows[self.ID]['status'].startswith('uncovered('))
        self.assertTrue(rows[self.ID]['readings_row'])
        self.assertEqual(rows[self.ID]['controls'], ['c9-x'])

    def test_hypotheses_without_readings_row_are_reported(self):
        other = 'kk:t91-one-point#second'
        p = Package([ONE], hypothesis(self.ID), {'c9-x': block([self.ID, other]),
                                                  'c9-y': block([other, self.ID],
                                                                unsupported=check.READINGS_INADMISSIBLE)})
        self.assertEqual(p.report()['hypotheses_without_readings_row'], [other])

    def test_default_of_a_point(self):
        right = 'kk:t92-several-points/right#rest'
        left = 'kk:t92-several-points/left#left-own'
        cites = (cite('kk:t92-several-points', 'right-meaning', right, point='right')
                 + cite('kk:t92-several-points', 'left-meaning', left, point='left'))
        p = Package([SEVERAL], defaults=cites)
        # right has one reading: nothing to kill
        self.assertEqual(p.status(right), 'covered-by-default')
        # at left rest is the alternative
        self.assertEqual(p.status(left), 'uncovered(alternatives without a killed mutant: '
                                         'kk:t92-several-points/left#rest)')
        p = Package([SEVERAL], mutations=mutation('t92-left-rest-taken', 'x'),
                    lock=verdict('t92-left-rest-taken'), defaults=cites)
        self.assertEqual(p.status(left), 'covered-by-default')
        self.assertEqual(p.status('kk:t92-several-points/left#rest'), 'covered-by-mutant(t92-left-rest-taken)')

    def test_policy_picks_are_no_default(self):
        p = Package([POLICY], hypothesis('kk:t93-policy#low'), {'c9-x': block(['kk:t93-policy#low'])})
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertFalse(rows['kk:t93-policy#low']['default'])
        self.assertTrue(rows['kk:t93-policy#low']['policy_pick'])
        self.assertEqual(rows['kk:t93-policy#low']['status'], 'uncovered(no citing rule (native/DEFAULTS.toml))')


class Premcheck(unittest.TestCase):
    """native/DEFAULTS.toml's rows against the registry and the entries."""

    def faults(self, defaults, entries=(ONE, SEVERAL, POLICY), registry=REGISTRY):
        report = Package(list(entries), defaults=defaults, registry=registry).report()
        return report['premcheck']['faults'], report

    def test_agreeing_row(self):
        faults, report = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'))
        self.assertEqual(faults, [])
        self.assertEqual(report['premcheck']['cites'], {'kk:t91-one-point#first': ['KORE-NATIVE.choice']})
        self.assertEqual(report['premcheck']['decided_without_row'], ['left-meaning', 'pick-meaning', 'pick-rest-meaning', 'right-meaning'])

    def test_reading_other_than_the_registry_default(self):
        registry = REGISTRY.replace('default = "first"', 'default = "second"')
        faults, report = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                                     registry=registry)
        self.assertEqual(faults, ['DEFAULTS.toml [[default]] 1: reading kk:t91-one-point#first is not the '
                                  'registry default kk:t91-one-point#second'])
        self.assertEqual(report['premcheck']['cites'], {})

    def test_reading_other_than_the_entry_default(self):
        faults, _ = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#second'))
        self.assertEqual(faults, [
            'DEFAULTS.toml [[default]] 1: reading kk:t91-one-point#second is not the registry default '
            'kk:t91-one-point#first',
            "DEFAULTS.toml [[default]] 1: reading kk:t91-one-point#second is not the entry's default "
            'kk:t91-one-point#first'])

    def test_without_a_registry_the_entry_decides(self):
        faults, report = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                                     registry=None)
        self.assertEqual(faults, [])
        self.assertEqual(report['premcheck']['decided_without_row'], [])

    def test_form_faults(self):
        cases = {
            cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first', labels=()):
                'labels is no non-empty list of distinct strings',
            cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first', labels=('a', 'a')):
                'labels is no non-empty list of distinct strings',
            cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first', extra='why = "x"\n'):
                'unknown key why',
            cite('kk:t99-absent', 'one-meaning', 'kk:t99-absent#first'):
                'entry kk:t99-absent is no entry of the catalogue',
            cite('kk:t92-several-points', 'right-meaning', 'kk:t92-several-points/right#rest'):
                'kk:t92-several-points is of several points and the row names none',
            cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first', point='left'):
                "kk:t91-one-point is of one point and the row names point 'left'",
            cite('kk:t91-one-point', 'other-meaning', 'kk:t91-one-point#first'):
                '0 registry rows name parameter other-meaning',
            cite('kk:t91-one-point', 'right-meaning', 'kk:t91-one-point#first'):
                'registry parameter right-meaning is of another entry or point',
            cite('kk:t92-several-points', 'right-meaning', 'kk:t92-several-points/left#left-own', point='left'):
                'registry parameter right-meaning is of another entry or point',
            cite('kk:t93-policy', 'pick-meaning', 'kk:t93-policy#low'):
                'registry parameter pick-meaning decides no one reading',
        }
        for defaults, fault in cases.items():
            faults, _ = self.faults(defaults)
            self.assertIn(f'DEFAULTS.toml [[default]] 1: {fault}', faults, defaults)

    def test_a_faulty_row_cites_no_registry_row(self):
        _, report = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#second'))
        self.assertEqual(report['premcheck']['decided_without_row'],
                         ['left-meaning', 'one-meaning', 'pick-meaning', 'pick-rest-meaning', 'right-meaning'])

    def test_two_rows_of_one_point(self):
        one = cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first')
        faults, _ = self.faults(one + one)
        self.assertEqual(faults, ['DEFAULTS.toml [[default]] 2: another row (1) cites the same point'])

    def test_unparsed_file(self):
        faults, _ = self.faults('[[default]\n')
        self.assertTrue(faults and faults[0].startswith('DEFAULTS.toml does not parse'), faults)

    def test_a_fault_fails_the_run(self):
        report, _ = Package([ONE], defaults=cite('kk:t91-one-point', 'one-meaning', 'x')).verdict()
        verdict = {'strict': False, 'faults': [], 'stale': []}
        self.assertTrue(check.readings_fail(report, verdict))
        self.assertTrue(any(line.startswith('premcheck: FAIL ') for line in check.readings_lines(report, verdict)))


class Policy(unittest.TestCase):
    """A policy default covers its picks iff a policy row cites it, every reading it never picks has
    a killed mutant, and each pick has a control in the row (a8, graph v79)."""
    LOW, HIGH = 'kk:t93-policy#low', 'kk:t93-policy#high'
    CONTROLS = {'c9-low': '', 'c9-high': ''}

    def cite(self, controls):
        return cite_policy('kk:t93-policy', 'pick-meaning', 'least-candidate', ['low', 'high'], controls)

    def test_cited_with_a_control_per_pick(self):
        p = Package([POLICY], controls=self.CONTROLS, defaults=self.cite({'low': ['c9-low'], 'high': ['c9-high']}))
        report = p.report()
        rows = {r['id']: r for r in report['ids']}
        self.assertEqual(report['premcheck']['faults'], [])
        self.assertEqual(rows[self.LOW]['status'], 'covered-by-default')
        self.assertEqual(rows[self.HIGH]['status'], 'covered-by-default')
        self.assertEqual(rows[self.HIGH]['pick_controls'], ['c9-high'])
        self.assertEqual(rows[self.LOW]['labels'], ['KORE-NATIVE.choice'])
        self.assertEqual(report['premcheck']['policies']['t93-policy']['controls'],
                         {'low': ['c9-low'], 'high': ['c9-high']})
        self.assertNotIn('pick-meaning', report['premcheck']['decided_without_row'])

    def test_pick_without_control(self):
        for controls in ({'low': ['c9-low']}, {'low': ['c9-low'], 'high': []}):
            p = Package([POLICY], controls=self.CONTROLS, defaults=self.cite(controls))
            self.assertEqual(p.report()['premcheck']['faults'], [])
            for hid in (self.LOW, self.HIGH):
                self.assertEqual(p.status(hid), 'uncovered(pick-without-control: high)')
        p = Package([POLICY], defaults=self.cite(None))
        self.assertEqual(p.status(self.LOW), 'uncovered(pick-without-control: low, high)')

    def test_a_reading_never_picked_needs_a_killed_mutant(self):
        cite = cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate', ['low', 'high'],
                           {'low': ['c9-low'], 'high': ['c9-high']})
        p = Package([POLICY_REST], controls=self.CONTROLS, defaults=cite)
        self.assertEqual(p.status('kk:t94-policy-rest#low'), 'uncovered(readings the policy never picks without '
                                                             'a killed mutant: kk:t94-policy-rest#rest)')
        p = Package([POLICY_REST], controls=self.CONTROLS, defaults=cite,
                    mutations=mutation('t94-rest-taken', 'x'), lock=verdict('t94-rest-taken'))
        self.assertEqual(p.status('kk:t94-policy-rest#high'), 'covered-by-default')
        self.assertEqual(p.status('kk:t94-policy-rest#rest'), 'covered-by-mutant(t94-rest-taken)')

    def test_a_pick_is_never_covered_by_a_mutant_of_its_own(self):
        p = Package([POLICY], mutations=mutation('t93-low-taken', 'x'), lock=verdict('t93-low-taken'))
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertEqual(rows[self.LOW]['killed'], ['t93-low-taken'])
        self.assertEqual(rows[self.LOW]['status'], 'uncovered(no citing rule (native/DEFAULTS.toml))')

    def faults(self, defaults, entries=(ONE, POLICY), registry=REGISTRY):
        return Package(list(entries), controls=self.CONTROLS, defaults=defaults, registry=registry).report()

    def test_row_faults(self):
        both = {'low': ['c9-low'], 'high': ['c9-high']}
        cases = {
            self.cite({'low': ['c9-absent']}):
                "controls of low names 'c9-absent', no directory of native/controls",
            self.cite({'middle': ['c9-low']}): "controls names 'middle', no pick of the row",
            self.cite({'low': ['c9-low', 'c9-low']}): 'controls of low is no list of distinct strings',
            cite_policy('kk:t93-policy', 'pick-meaning', 'least-candidate', ['low', 'low'], both):
                'picks is no non-empty list of distinct strings',
            cite_policy('kk:t93-policy', 'pick-meaning', 'least-candidate', ['low', 'high'], both,
                        extra='reading = "kk:t93-policy#low"\n'): 'the row has both reading and policy',
            cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first', extra='picks = ["first"]\n'):
                'picks stands beside a reading, not a policy',
            cite_policy('kk:t93-policy', 'pick-meaning', 'greatest-candidate', ['low', 'high'], both):
                "policy greatest-candidate over ['high', 'low'] is not the registry's least-candidate over "
                "['high', 'low']",
            cite_policy('kk:t93-policy', 'pick-meaning', 'least-candidate', ['low'], {'low': ['c9-low']}):
                "policy least-candidate over ['low'] is not the entry's least-candidate over ['high', 'low']",
            cite_policy('kk:t91-one-point', 'one-meaning', 'least-candidate', ['first', 'second']):
                'registry parameter one-meaning decides no policy',
        }
        for defaults, fault in cases.items():
            faults = self.faults(defaults)['premcheck']['faults']
            self.assertIn(f'DEFAULTS.toml [[default]] 1: {fault}', faults, defaults)
        faults = self.faults(cite_policy('kk:t91-one-point', 'one-meaning', 'least-candidate',
                                         ['first', 'second']))['premcheck']['faults']
        self.assertIn('DEFAULTS.toml [[default]] 1: kk:t91-one-point has no [default] policy', faults)

    def test_picks_agree_as_a_set(self):
        # the registry writes t94's picks high, low; the entry low, high
        report = self.faults(cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate',
                                         ['high', 'low']), entries=(POLICY_REST,))
        self.assertEqual(report['premcheck']['faults'], [])
        self.assertEqual(list(report['premcheck']['policies']), ['t94-policy-rest'])

    def test_registry_picks_differ(self):
        registry = REGISTRY.replace('picks = ["low", "high"]', 'picks = ["low", "other"]')
        faults = self.faults(self.cite(None), registry=registry)['premcheck']['faults']
        self.assertEqual(faults, ["DEFAULTS.toml [[default]] 1: policy least-candidate over ['high', 'low'] is not "
                                  "the registry's least-candidate over ['low', 'other']"])

    def test_a_policy_of_a_point(self):
        entry = SEVERAL.replace('''[[default]]
point = "right"
parameter = "right-meaning"
reading = "rest"
''', '''[[reading]]
name = "right-own"
points = ["right"]
[[default]]
point = "right"
parameter = "right-meaning"
policy = "least-candidate"
picks = ["rest", "right-own"]
''')
        registry = REGISTRY.replace('default = "rest"\n', 'policy = "least-candidate"\npicks = ["rest", "right-own"]\n')
        cite = cite_policy('kk:t92-several-points', 'right-meaning', 'least-candidate', ['rest', 'right-own'],
                           {'rest': ['c9-low'], 'right-own': ['c9-high']}, extra='point = "right"\n')
        p = Package([entry], controls=self.CONTROLS, defaults=cite, registry=registry)
        report = p.report()
        self.assertEqual(report['premcheck']['faults'], [])
        self.assertEqual(list(report['premcheck']['policies']), ['t92-several-points/right'])
        self.assertEqual(p.status('kk:t92-several-points/right#right-own'), 'covered-by-default')
        self.assertEqual(p.status('kk:t92-several-points/right#rest'), 'covered-by-default')
        # rest at left is no pick of the policy at right
        self.assertEqual(p.status('kk:t92-several-points/left#rest'), 'uncovered(no-mutant)')

    def test_ratchet_names_a_pick_that_was_covered_by_its_own_mutant(self):
        p = Package([POLICY], mutations=mutation('t93-low-taken', 'x'), lock=verdict('t93-low-taken'),
                    baseline='strict = false\n[reading]\n'
                             '"kk:t93-policy#low" = { status = "covered-by-mutant" }\n'
                             '"kk:t93-policy#high" = { status = "uncovered", waits_on = "KDEFAULTS" }\n[evidence]\n')
        _, seen = p.verdict()
        self.assertEqual(seen['faults'], ['kk:t93-policy#low: covered-by-mutant in the baseline, uncovered now'])


class Family(unittest.TestCase):
    """An uncovered id's family: its entry's `family` (a8, graph v81), else unclassified; and, as a
    secondary detail, the PREMISES.toml families of the mutants at its point."""
    PREMISES = ('premises = ["ends", "order", "collections"]\n[mutations]\n'
                't91-second-taken = ["collections", "ends"]\nsecond-wins = ["order"]\n')

    @staticmethod
    def of(text, family):
        """The entry `text` with `family` inserted after its kind line."""
        return text.replace('kind = "text"\n', f'kind = "text"\nfamily = "{family}"\n', 1)

    def test_family_of_the_entry(self):
        p = Package([self.of(ONE, 'collections'), self.of(SEVERAL, 'priority')],
                    mutations=mutation('t91-second-taken', 'x'), premises=self.PREMISES)
        report = p.report()
        rows = {r['id']: r for r in report['ids']}
        self.assertEqual(rows['kk:t91-one-point#first']['family'], 'collections')
        self.assertEqual(rows['kk:t92-several-points/left#rest']['family'], 'priority')
        self.assertEqual(report['families'], {'collections': 3, 'priority': 3})
        lines = check.readings_lines(report, check.ratchet(report, None))
        self.assertIn("readings families of the uncovered ids: collections 3, priority 3 (each entry's family)",
                      lines)

    def test_entry_without_family_is_unclassified(self):
        p = Package([ONE, self.of(SEVERAL, 'priority')], mutations=mutation('t91-second-taken', 'x'))
        report = p.report()
        self.assertEqual(report['families'], {'priority': 3, 'unclassified': 3})

    def test_value_outside_the_list_is_unclassified_in_the_report(self):
        # the schema fault is check.py's run's; the report counts the id as unclassified
        p = Package([self.of(ONE, 'no-such-family')], mutations=mutation('t91-second-taken', 'x'))
        self.assertEqual(p.report()['families'], {'unclassified': 3})

    def test_premise_families_by_the_mutants_at_the_point(self):
        p = Package([ONE, SEVERAL], mutations=mutation('t91-second-taken', 'x'), premises=self.PREMISES)
        report = p.report()
        rows = {r['id']: r for r in report['ids']}
        # the mutant takes second; first and third are of its point
        self.assertEqual(rows['kk:t91-one-point#first']['premise_families'], 'ends+collections')
        self.assertEqual(rows['kk:t91-one-point#third']['premise_families'], 'ends+collections')
        self.assertEqual(rows['kk:t92-several-points/left#rest']['premise_families'], 'unclassified')
        self.assertEqual(report['premise_families'], {'unclassified': 3, 'ends+collections': 3})
        lines = check.readings_lines(report, check.ratchet(report, None))
        self.assertIn('readings premise families of the uncovered ids: ends+collections 3, unclassified 3 '
                      '(native/PREMISES.toml, by the mutants at each point)', lines)

    def test_covered_ids_have_none(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([self.of(ONE, 'collections')], mutations=mutation('second-wins', text),
                    lock=verdict('second-wins'), premises=self.PREMISES)
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertNotIn('family', rows['kk:t91-one-point#second'])
        self.assertNotIn('premise_families', rows['kk:t91-one-point#second'])
        self.assertEqual(rows['kk:t91-one-point#first']['family'], 'collections')
        self.assertEqual(rows['kk:t91-one-point#first']['premise_families'], 'order')

    def test_no_premises_file(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'))
        self.assertEqual(p.report()['premise_families'], {'unclassified': 3})


class Mutant(unittest.TestCase):
    ID = 'kk:t91-one-point#second'

    def test_by_rule_name(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-second-taken)')

    def test_by_claim(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(second-wins)')

    def test_by_short_claim(self):
        text = "(t91's reading second is taken)"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(second-wins)')

    def test_bare_mention_is_no_claim(self):
        text = "t91's reading second, which the ruling leaves open"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')

    def test_short_claim_needs_a_boundary(self):
        # t91's is not inside t191's
        text = "t191's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')

    def test_point_needs_the_point_in_the_claim(self):
        hid = 'kk:t92-several-points/left#rest'
        text = "kk:t92-several-points's reading rest taken as the ruling"
        p = Package([SEVERAL], mutations=mutation('rest-wins', text), lock=verdict('rest-wins'))
        self.assertEqual(p.status(hid), 'uncovered(no-mutant)')
        text = "kk:t92-several-points/left's reading rest taken as the ruling"
        p = Package([SEVERAL], mutations=mutation('rest-wins', text), lock=verdict('rest-wins'))
        self.assertEqual(p.status(hid), 'covered-by-mutant(rest-wins)')

    def test_without_killer(self):
        for lock in ('', verdict('t91-second-taken', status='survived', killer=None),
                     verdict('t91-second-taken', killer=None)):
            p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=lock)
            self.assertEqual(p.status(self.ID), 'uncovered(mutant without killer: t91-second-taken)')

    def test_no_native_directory(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        path = os.path.join(tmp.name, 'texts', 't91-one-point')
        os.makedirs(path)
        with open(os.path.join(path, 'entry.toml'), 'w') as f:
            f.write(ONE)
        report = check.reading_coverage(tmp.name, registry=[])
        self.assertEqual(report['counts'], {'covered-by-default': 0, 'covered-with-recorded': 0, 'covered-by-mutant': 0,
                                            'recorded-no-mutation': 0, 'uncovered': 3})


class ProseRoute(unittest.TestCase):
    """Everything read from a misunderstanding is prose_route's."""
    REFS = [('kk:t91-one-point#second', ['kk:t91-one-point', 't91'], 'second')]

    def test_claims_and_evidence(self):
        claims, evidence = check.prose_route(
            [('a', "kk:t91-one-point's reading second is taken"),
             ('b', 'An evidence mutant of kk:t91-one-point, no reading of its text'),
             ('c', "An evidence mutant of kk:t91-one-point-more; kk:t91-one-point's reading second is taken"),
             ('d', 'nothing')],
            ['t91-one-point'], self.REFS)
        self.assertEqual(claims, {'a': {'kk:t91-one-point#second'}})
        # an evidence mutant claims nothing, and its lead names an entry whole or none
        self.assertEqual(evidence, {'b': 'kk:t91-one-point', 'c': None})


class Evidence(unittest.TestCase):
    TEXT = 'An evidence mutant of kk:t91-one-point, no reading of its text'

    def test_listed_apart_and_covered_iff_killed(self):
        p = Package([ONE], mutations=mutation('t91-library-taken', self.TEXT) + mutation('t91-other-taken', self.TEXT),
                    lock=verdict('t91-library-taken') + verdict('t91-other-taken', status='survived', killer=None))
        report = p.report()
        self.assertEqual(report['evidence_mutants'], {
            't91-library-taken': {'entry': 'kk:t91-one-point', 'killed': True, 'status': 'covered'},
            't91-other-taken': {'entry': 'kk:t91-one-point', 'killed': False, 'status': 'uncovered'}})
        self.assertEqual(report['mismatched_taken_names'], [])

    def test_never_takes_a_reading(self):
        # its id is second's mutant name, and it still takes no reading
        p = Package([ONE], mutations=mutation('t91-second-taken', self.TEXT), lock=verdict('t91-second-taken'))
        self.assertEqual(p.status('kk:t91-one-point#second'), 'uncovered(no-mutant)')


class Ratchet(unittest.TestCase):
    def baseline(self, readings, evidence='', strict=False):
        return f'strict = {"true" if strict else "false"}\n[reading]\n{readings}[evidence]\n{evidence}'

    def test_no_baseline(self):
        _, seen = Package([ONE]).verdict()
        self.assertEqual(seen, {'strict': False, 'faults': [],
                                   'stale': ['no baseline: native/READINGS-BASELINE.toml']})

    def test_written_baseline_has_no_fault_once_nodes_are_given(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x') + mutation('t91-ev-taken', Evidence.TEXT),
                    lock=verdict('t91-second-taken'))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn('2 uncovered with no node', out)
        _, seen = p.verdict()
        self.assertEqual(sorted(seen['faults']), [f'kk:t91-one-point#first: {check.NO_NODE}',
                                                     f'kk:t91-one-point#third: {check.NO_NODE}'])
        code, out = p.main(['--readings-baseline', '--waits-on', 'H24'])
        self.assertIn('0 uncovered with no node', out)
        _, seen = p.verdict()
        self.assertEqual(seen, {'strict': False, 'faults': [], 'stale': []})
        data = check.load_baseline(p.root)
        self.assertEqual(data['reading']['kk:t91-one-point#first'], {'status': 'uncovered', 'waits_on': 'H24'})
        self.assertEqual(data['reading']['kk:t91-one-point#second'], {'status': 'covered-by-mutant'})
        self.assertEqual(data['evidence'], {'t91-ev-taken': {'status': 'uncovered'}})

    def test_writer_keeps_strict_and_nodes(self):
        p = Package([ONE], baseline=self.baseline(
            '"kk:t91-one-point#first" = { status = "uncovered", waits_on = "KDEFAULTS" }\n', strict=True))
        p.main(['--readings-baseline', '--waits-on', 'S2'])
        data = check.load_baseline(p.root)
        self.assertIs(data['strict'], True)
        self.assertEqual(data['reading']['kk:t91-one-point#first']['waits_on'], 'KDEFAULTS')
        self.assertEqual(data['reading']['kk:t91-one-point#third']['waits_on'], 'S2')

    def test_faults_and_stale_rows(self):
        p = Package([ONE], mutations=mutation('t91-third-taken', 'x') + mutation('t91-ev-taken', Evidence.TEXT),
                    lock=verdict('t91-third-taken'), baseline=self.baseline(
                        '"kk:t91-one-point#first" = { status = "covered-by-default" }\n'
                        '"kk:t91-one-point#third" = { status = "uncovered", waits_on = "H24" }\n'
                        '"kk:t91-gone#x" = { status = "uncovered", waits_on = "H24" }\n',
                        '"t91-ev-taken" = { status = "covered" }\n'))
        report, seen = p.verdict()
        self.assertEqual(seen['faults'], [
            'kk:t91-one-point#first: covered-by-default in the baseline, uncovered now',
            'kk:t91-one-point#second: uncovered and not in the baseline (add it with the node it waits on)',
            'evidence mutant t91-ev-taken: covered in the baseline, uncovered now'])
        self.assertEqual(seen['stale'], ['kk:t91-one-point#third: uncovered, covered-by-mutant now',
                                            'kk:t91-gone#x: in the baseline, no reading id of the catalogue'])
        self.assertFalse(seen['strict'])
        self.assertFalse(check.readings_fail(report, seen))
        lines = check.readings_lines(report, seen)
        self.assertIn('readings ratchet: would fail: kk:t91-one-point#first: covered-by-default in the baseline, '
                      'uncovered now', lines)

    def test_strict_fails_the_run(self):
        p = Package([ONE], baseline=self.baseline('', strict=True))
        report, seen = p.verdict()
        self.assertTrue(seen['strict'])
        self.assertEqual(len(seen['faults']), 3)
        self.assertTrue(check.readings_fail(report, seen))
        self.assertTrue(any(line.startswith('readings ratchet: FAIL: ') for line in check.readings_lines(report, seen)))

    def test_nodeless_ids_are_counted_report_only(self):
        p = Package([ONE], baseline=self.baseline(
            ''.join(f'"kk:t91-one-point#{r}" = {{ status = "uncovered", waits_on = "UNASSIGNED" }}\n'
                    for r in ('first', 'second', 'third'))))
        report, seen = p.verdict()
        lines = check.readings_lines(report, seen)
        self.assertFalse(any('would fail' in line for line in lines), lines)
        self.assertIn('3 faults (3 uncovered ids with no node)', lines[-1])


class Mismatch(unittest.TestCase):
    def test_taken_name_on_the_rule_without_a_claim(self):
        # a mutant named by the rule takes its reading by name alone: it is on the rule
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'], [])

    def test_taken_name_off_the_rule(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins-taken', text) + mutation('t91-third-taken', 'x'))
        report = p.report()
        self.assertEqual(report['mismatched_taken_names'],
                         [{'mutant': 'second-wins-taken', 'claims': ['kk:t91-one-point#second'],
                           'rule_names': ['t91-second-taken']}])

    def test_taken_name_claiming_nothing(self):
        p = Package([ONE], mutations=mutation('nothing-taken', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'],
                         [{'mutant': 'nothing-taken', 'claims': [], 'rule_names': []}])

    def test_claimer_without_suffix_is_listed_apart(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text))
        report = p.report()
        self.assertEqual(report['mismatched_taken_names'], [])
        self.assertEqual([c['mutant'] for c in report['claimers_without_taken_suffix']], ['second-wins'])


class Report(unittest.TestCase):
    def test_json_and_no_run_line(self):
        p = Package([ONE, SEVERAL], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1],
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'))
        code, out = p.main(['--readings-report'])
        self.assertEqual(code, 0)
        report = json.loads(out)
        self.assertEqual(report['counts'], {'covered-by-default': 1, 'covered-with-recorded': 0, 'covered-by-mutant': 2,
                                            'recorded-no-mutation': 0, 'uncovered': 3})
        self.assertEqual(len(report['ids']), 6)
        self.assertEqual(report['ratchet']['stale'], ['no baseline: native/READINGS-BASELINE.toml'])
        lines = check.readings_lines(report, report['ratchet'])
        self.assertTrue(lines[0].startswith('readings: 6 reading ids, 1 covered-by-default, '
                                            '0 covered-with-recorded, 2 covered-by-mutant, 0 recorded-no-mutation, 3 uncovered; '
                                            '0 evidence mutants'), lines[0])



def waiver(mid, ticket='NOMODEL'):
    """A FLOW.toml mutation waiver; check.py reads its check, mutation and ticket alone."""
    out = f'[[waiver]]\ncheck = "mutation"\nmutation = "{mid}"\ncites = "kk:t91-one-point"\nreason = "r"\n'
    return out + (f'ticket = "{ticket}"\n' if ticket else '')


def record(reading, argument='no in-place edit expresses it', reopens_if='a rule of its own'):
    return f'[[unmutated]]\nreading = "{reading}"\nargument = "{argument}"\nreopens_if = "{reopens_if}"\n'


class Waived(unittest.TestCase):
    """A mutant a FLOW.toml mutation waiver carries kills nothing (a8)."""
    ID = 'kk:t91-one-point#second'

    def test_waived_survivor_and_waived_kill_stay_uncovered(self):
        for lock in (verdict('t91-second-taken', status='survived', killer=None), verdict('t91-second-taken')):
            p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=lock,
                        flow=waiver('t91-second-taken'))
            report = p.report()
            mine = {r['id']: r for r in report['ids']}[self.ID]
            self.assertEqual(mine['status'], 'uncovered(waived (ticket NOMODEL): t91-second-taken)')
            self.assertEqual(mine['killed'], [])
            self.assertEqual(mine['waived'], {'t91-second-taken': 'NOMODEL'})
            self.assertEqual(report['counts']['covered-by-mutant'], 0)

    def test_waiver_without_ticket(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    flow=waiver('t91-second-taken', ticket=None))
        self.assertEqual(p.status(self.ID), 'uncovered(waived (no ticket): t91-second-taken)')

    def test_other_waivers_waive_no_mutant(self):
        flow = '[[waiver]]\ncheck = "expectation"\nprogram = "t91-second-taken"\nticket = "T"\n'
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'), flow=flow)
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-second-taken)')

    def test_unwaived_survivor_keeps_its_why(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'),
                    lock=verdict('t91-second-taken', status='survived', killer=None), flow=waiver('t91-other'))
        self.assertEqual(p.status(self.ID), 'uncovered(mutant without killer: t91-second-taken)')

    def test_a_default_whose_alternative_is_waived(self):
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1],
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    flow=waiver('t91-third-taken'))
        self.assertEqual(p.status('kk:t91-one-point#first'),
                         'uncovered(alternatives without a killed mutant: kk:t91-one-point#third)')

    def test_a_policy_whose_unpicked_reading_is_waived(self):
        p = Package([POLICY_REST], mutations=mutation('t94-rest-taken', 'x'), lock=verdict('t94-rest-taken'),
                    controls={'c1-low': '', 'c2-high': ''},
                    defaults=cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate',
                                         ['low', 'high'], {'low': ['c1-low'], 'high': ['c2-high']}),
                    flow=waiver('t94-rest-taken'))
        self.assertEqual(p.status('kk:t94-policy-rest#low'),
                         'uncovered(readings the policy never picks without a killed mutant: kk:t94-policy-rest#rest)')
        p.write('native/FLOW.toml', '')
        self.assertEqual(p.status('kk:t94-policy-rest#low'), 'covered-by-default')

    def test_waived_evidence_mutant_is_uncovered(self):
        p = Package([ONE], mutations=mutation('t91-library-taken', Evidence.TEXT), lock=verdict('t91-library-taken'),
                    flow=waiver('t91-library-taken'))
        self.assertEqual(p.report()['evidence_mutants']['t91-library-taken'],
                         {'entry': 'kk:t91-one-point', 'killed': False, 'status': 'uncovered',
                          'waived': 'waived (ticket NOMODEL)'})


class Unmutated(unittest.TestCase):
    """native/UNMUTATED.toml: a reading no in-place edit of kore.k expresses (a8)."""
    ID = 'kk:t91-one-point#second'

    def test_recorded_is_a_status_of_its_own(self):
        p = Package([ONE], unmutated=record(self.ID, 'arg', 'reopen'))
        report = p.report()
        mine = {r['id']: r for r in report['ids']}[self.ID]
        self.assertEqual(mine['status'], 'recorded-no-mutation')
        self.assertEqual((mine['argument'], mine['reopens_if']), ('arg', 'reopen'))
        self.assertNotIn('family', mine)
        self.assertEqual(report['counts'], {'covered-by-default': 0, 'covered-with-recorded': 0, 'covered-by-mutant': 0,
                                            'recorded-no-mutation': 1, 'uncovered': 2})
        self.assertEqual(report['unmutated'], {'records': [self.ID], 'faults': []})
        lines = check.readings_lines(report, check.ratchet(report, None))
        self.assertIn('0 covered-by-mutant, 1 recorded-no-mutation, 2 uncovered;', lines[0])
        self.assertIn('unmutated: 1 readings recorded with no mutation (native/UNMUTATED.toml), 0 faults', lines)

    def test_header_only_file_and_no_file(self):
        for unmutated in (None, '# a header and no rows\n'):
            report = Package([ONE], unmutated=unmutated).report()
            self.assertEqual(report['unmutated'], {'records': [], 'faults': []})

    def test_a_default_covered_with_recorded(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated=record('kk:t91-one-point#third'))
        report = p.report()
        mine = {r['id']: r for r in report['ids']}['kk:t91-one-point#first']
        self.assertEqual(mine['status'], 'covered-with-recorded')
        self.assertEqual(mine['recorded_alternatives'], ['kk:t91-one-point#third'])
        self.assertEqual(mine['labels'], ['KORE-NATIVE.choice'])
        self.assertEqual(report['counts'], {'covered-by-default': 0, 'covered-with-recorded': 1,
                                            'covered-by-mutant': 1, 'recorded-no-mutation': 1, 'uncovered': 0})
        lines = check.readings_lines(report, check.ratchet(report, None))
        self.assertIn('0 covered-by-default, 1 covered-with-recorded, 1 covered-by-mutant, '
                      '1 recorded-no-mutation, 0 uncovered;', lines[0])

    def test_every_alternative_recorded(self):
        p = Package([ONE], defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated=record('kk:t91-one-point#second') + record('kk:t91-one-point#third'))
        mine = {r['id']: r for r in p.report()['ids']}['kk:t91-one-point#first']
        self.assertEqual((mine['status'], mine['recorded_alternatives']),
                         ('covered-with-recorded', ['kk:t91-one-point#second', 'kk:t91-one-point#third']))

    def test_every_alternative_killed_is_covered_by_default(self):
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1],
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated='# no rows\n')
        mine = {r['id']: r for r in p.report()['ids']}['kk:t91-one-point#first']
        self.assertEqual(mine['status'], 'covered-by-default')
        self.assertNotIn('recorded_alternatives', mine)

    def test_an_alternative_neither_killed_nor_recorded(self):
        p = Package([ONE], defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated=record('kk:t91-one-point#third'))
        self.assertEqual(p.status('kk:t91-one-point#first'),
                         'uncovered(alternatives without a killed mutant: kk:t91-one-point#second)')

    def test_with_recorded_still_needs_its_citing_rule(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    unmutated=record('kk:t91-one-point#third'))
        self.assertEqual(p.status('kk:t91-one-point#first'), 'uncovered(no citing rule (native/DEFAULTS.toml))')

    def test_a_policy_covered_with_recorded(self):
        p = Package([POLICY_REST], controls={'c1-low': '', 'c2-high': ''},
                    defaults=cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate',
                                         ['low', 'high'], {'low': ['c1-low'], 'high': ['c2-high']}),
                    unmutated=record('kk:t94-policy-rest#rest'))
        rows = {r['id']: r for r in p.report()['ids']}
        for pick, control in (('low', 'c1-low'), ('high', 'c2-high')):
            mine = rows[f'kk:t94-policy-rest#{pick}']
            self.assertEqual(mine['status'], 'covered-with-recorded')
            self.assertEqual(mine['recorded_alternatives'], ['kk:t94-policy-rest#rest'])
            self.assertEqual(mine['pick_controls'], [control])
        self.assertEqual(rows['kk:t94-policy-rest#rest']['status'], 'recorded-no-mutation')

    def faults(self, unmutated, **kw):
        report = Package([ONE, POLICY], unmutated=unmutated, **kw).report()
        return report, report['unmutated']['faults']

    def test_faults(self):
        where = 'UNMUTATED.toml [[unmutated]] 1: '
        cases = [
            (record('kk:t91-gone#x'), f'{where}kk:t91-gone#x is no reading id of the catalogue '
                                          '(check.py --reading-ids)'),
            (record('kk:t91-one-point#first'), f"{where}kk:t91-one-point#first is its point's default, "
                                                   'covered by a choice rule, never by a mutant'),
            (record('kk:t93-policy#low'), f"{where}kk:t93-policy#low is its point's policy pick, "
                                              'covered by a choice rule, never by a mutant'),
            (record(self.ID, argument=''), f'{where}argument is no non-empty string'),
            ('[[unmutated]]\nreading = "kk:t91-one-point#second"\nargument = "a"\n',
             f'{where}reopens_if is no non-empty string'),
            (record(self.ID) + 'why = "x"\n', f'{where}unknown key why'),
            ('unmutated = 3\n', 'UNMUTATED.toml: unmutated is not an array of tables'),
            ('[other]\n', 'UNMUTATED.toml: unknown key other'),
        ]
        for text, fault in cases:
            report, faults = self.faults(text)
            self.assertEqual(faults, [fault], text)
            self.assertEqual(report['counts']['recorded-no-mutation'], 0)
        _, faults = self.faults('[[unmutated]\n')
        self.assertEqual(len(faults), 1)
        self.assertTrue(faults[0].startswith('UNMUTATED.toml does not parse'))

    def test_recorded_twice(self):
        report, faults = self.faults(record(self.ID) + record(self.ID))
        self.assertEqual(faults, [f'UNMUTATED.toml [[unmutated]] 2: another record (1) records {self.ID}'])
        self.assertEqual(report['counts']['recorded-no-mutation'], 1)

    def test_taken_by_a_mutant(self):
        # its -taken mutant, killed, survived or waived, and a claimer by the prose route
        claim = "kk:t91-one-point's reading second is taken"
        for mutations, lock, flow, mid in (
                (mutation('t91-second-taken', 'x'), verdict('t91-second-taken'), None, 't91-second-taken'),
                (mutation('t91-second-taken', 'x'), '', None, 't91-second-taken'),
                (mutation('t91-second-taken', 'x'), verdict('t91-second-taken'), waiver('t91-second-taken'),
                 't91-second-taken'),
                (mutation('second-wins', claim), '', None, 'second-wins')):
            report, faults = self.faults(record(self.ID), mutations=mutations, lock=lock, flow=flow)
            self.assertEqual(faults, [f'UNMUTATED.toml [[unmutated]] 1: {self.ID} is taken by a mutant: {mid}'])
            self.assertNotEqual({r['id']: r['status'] for r in report['ids']}[self.ID], 'recorded-no-mutation')

    def test_a_fault_fails_the_run(self):
        p = Package([ONE], unmutated=record('kk:t91-gone#x'))
        report, seen = p.verdict()
        self.assertTrue(check.readings_fail(report, seen))
        self.assertIn('unmutated: FAIL UNMUTATED.toml [[unmutated]] 1: kk:t91-gone#x is no reading id of the '
                      'catalogue (check.py --reading-ids)', check.readings_lines(report, seen))
        self.assertFalse(check.readings_fail(*Package([ONE], unmutated=record(self.ID)).verdict()))


class RatchetRecorded(unittest.TestCase):
    """The ratchet holds recorded-no-mutation as a class of its own: a change to or from it is a fault."""
    ID = 'kk:t91-one-point#second'
    REST = ('"kk:t91-one-point#first" = { status = "uncovered", waits_on = "H24" }\n'
            '"kk:t91-one-point#third" = { status = "uncovered", waits_on = "H24" }\n')

    def baseline(self, second):
        return f'strict = false\n[reading]\n{self.REST}{second}[evidence]\n'

    def test_written_and_held(self):
        p = Package([ONE], unmutated=record(self.ID), baseline=self.baseline(''))
        p.main(['--readings-baseline'])
        self.assertEqual(check.load_baseline(p.root)['reading'][self.ID], {'status': 'recorded-no-mutation'})
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': []})

    def test_changes_to_and_from(self):
        held = f'"{self.ID}" = {{ status = "recorded-no-mutation" }}\n'
        cases = [
            # recorded now
            (dict(unmutated=record(self.ID)), '', f'{self.ID}: recorded-no-mutation and not in the baseline'),
            (dict(unmutated=record(self.ID)), f'"{self.ID}" = {{ status = "uncovered", waits_on = "H24" }}\n',
             f'{self.ID}: uncovered in the baseline, recorded-no-mutation now'),
            (dict(unmutated=record(self.ID)), f'"{self.ID}" = {{ status = "covered-by-mutant" }}\n',
             f'{self.ID}: covered-by-mutant in the baseline, recorded-no-mutation now'),
            # recorded in the baseline: its record dropped and its reading not killed, or a mutant
            # that takes it surviving (its record a fault of UNMUTATED.toml then, so no longer applied)
            ({}, held, f'{self.ID}: recorded-no-mutation in the baseline, uncovered now: '
                       'its record is dropped and no mutant kills it'),
            (dict(unmutated=record(self.ID), mutations=mutation('t91-second-taken', 'x'),
                  lock=verdict('t91-second-taken', status='survived', killer=None)), held,
             f'{self.ID}: recorded-no-mutation in the baseline, uncovered now: '
             'a mutant that takes it survives (t91-second-taken)'),
        ]
        for kw, second, fault in cases:
            _, seen = Package([ONE], baseline=self.baseline(second), **kw).verdict()
            self.assertEqual(seen['faults'], [fault], fault)
            self.assertEqual(seen['stale'], [], fault)

    def test_dropped_for_a_kill_is_stale(self):
        held = f'"{self.ID}" = {{ status = "recorded-no-mutation" }}\n'
        _, seen = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                          baseline=self.baseline(held)).verdict()
        self.assertEqual(seen['faults'], [])
        self.assertEqual(seen['stale'], [f'{self.ID}: recorded-no-mutation, covered-by-mutant now'])

    def test_covered_with_recorded_is_a_status_like_any_other(self):
        first = 'kk:t91-one-point#first'
        rec = '"kk:t91-one-point#third" = { status = "recorded-no-mutation" }\n'
        base = lambda cls: (f'strict = false\n[reading]\n"{first}" = {{ status = "{cls}" }}\n'
                            f'"{self.ID}" = {{ status = "covered-by-mutant" }}\n{rec}[evidence]\n')
        kw = dict(mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                  defaults=cite('kk:t91-one-point', 'one-meaning', first))
        # held and unchanged: nothing
        _, seen = Package([ONE], unmutated=record('kk:t91-one-point#third'), baseline=base('covered-with-recorded'),
                          **kw).verdict()
        self.assertEqual(seen, {'strict': False, 'faults': [], 'stale': []})
        # from covered-by-default: a stale row, as between any two covered classes
        _, seen = Package([ONE], unmutated=record('kk:t91-one-point#third'), baseline=base('covered-by-default'),
                          **kw).verdict()
        self.assertEqual(seen['stale'], [f'{first}: covered-by-default, covered-with-recorded now'])
        # the record dropped: the default and the reading are uncovered, each a fault
        _, seen = Package([ONE], baseline=base('covered-with-recorded'), **kw).verdict()
        self.assertEqual(seen['faults'], [
            f'{first}: covered-with-recorded in the baseline, uncovered now',
            'kk:t91-one-point#third: recorded-no-mutation in the baseline, uncovered now: '
            'its record is dropped and no mutant kills it'])

    def test_written_with_recorded(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated=record('kk:t91-one-point#third'))
        p.main(['--readings-baseline'])
        self.assertEqual(check.load_baseline(p.root)['reading']['kk:t91-one-point#first'],
                         {'status': 'covered-with-recorded'})
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': []})


def behind(reading, tickets=('KK-T',), node='SLICE', reason='a ticket answers first'):
    names = ', '.join(f'"{t}"' for t in tickets)
    return (f'"{reading}" = {{ status = "uncovered", waits_on = "{node}", behind_ticket = [{names}], '
            f'reason = "{reason}" }}\n')


class BehindTicket(unittest.TestCase):
    """A reading kore.k never reaches, a construct ticket answering first (a8, 2026-11-28): uncovered,
    counted apart by its node, covered only by a killed mutant or a covered default."""
    ID = 'kk:t91-one-point#second'
    REST = '"kk:t91-one-point#first" = { status = "uncovered", waits_on = "H24" }\n'

    def baseline(self, rows, strict=False):
        return f'strict = {"true" if strict else "false"}\n[reading]\n{rows}[evidence]\n'

    def test_uncovered_and_counted_apart(self):
        rows = self.REST + behind(self.ID, ('KK-A', 'KK-B')) + behind('kk:t91-one-point#third')
        p = Package([ONE], baseline=self.baseline(rows))
        report = p.report()
        mine = {r['id']: r for r in report['ids']}[self.ID]
        self.assertEqual(mine['status'], 'uncovered(behind-ticket SLICE: KK-A, KK-B; no-mutant)')
        self.assertEqual(mine['behind_ticket'], {'node': 'SLICE', 'tickets': ['KK-A', 'KK-B'],
                                                 'reason': 'a ticket answers first'})
        self.assertEqual(report['counts']['uncovered'], 3)
        self.assertEqual(report['behind_ticket'], {'count': 2, 'nodes': {'SLICE': 2}, 'faults': []})
        lines = check.readings_lines(report, check.ratchet(report, check.load_baseline(p.root)))
        self.assertIn('0 recorded-no-mutation, 3 uncovered, of which 2 behind SLICE;', lines[0])
        self.assertIn('behind-ticket: 2 uncovered readings behind a ticket, 2 behind SLICE '
                      '(native/READINGS-BASELINE.toml), 0 faults', lines)
        self.assertNotIn('behind_ticket', {r['id']: r for r in report['ids']}['kk:t91-one-point#first'])
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': []})

    def test_a_killed_mutant_covers_it(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    baseline=self.baseline(self.REST + behind(self.ID)))
        report, seen = p.verdict()
        mine = {r['id']: r for r in report['ids']}[self.ID]
        self.assertEqual(mine['status'], 'covered-by-mutant(t91-second-taken)')
        self.assertNotIn('behind_ticket', mine)
        self.assertEqual(report['behind_ticket']['count'], 0)
        self.assertEqual(seen['stale'], [f'{self.ID}: uncovered, covered-by-mutant now'])

    def test_a_surviving_mutant_keeps_it_behind(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'),
                    lock=verdict('t91-second-taken', status='survived', killer=None),
                    baseline=self.baseline(self.REST + behind(self.ID)))
        self.assertEqual(p.status(self.ID), 'uncovered(behind-ticket SLICE: KK-T; mutant without killer: '
                                            't91-second-taken)')

    def test_never_covered_by_a_record(self):
        p = Package([ONE], unmutated=record(self.ID), baseline=self.baseline(self.REST + behind(self.ID)))
        report, seen = p.verdict()
        self.assertEqual({r['id']: r['status'] for r in report['ids']}[self.ID],
                         'uncovered(behind-ticket SLICE: KK-T; no-mutant)')
        self.assertEqual(report['unmutated'], {'records': [], 'faults': [
            f'UNMUTATED.toml [[unmutated]] 1: {self.ID} is behind a ticket (SLICE: KK-T, '
            'native/READINGS-BASELINE.toml): kore.k never reaches it, so it is covered by a killed mutant '
            'or a covered default, never by a record']})
        self.assertTrue(check.readings_fail(report, seen))

    def test_a_default_whose_alternative_is_behind(self):
        # third recorded would give covered-with-recorded; behind a ticket it counts as no record
        first = 'kk:t91-one-point#first'
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    defaults=cite('kk:t91-one-point', 'one-meaning', first),
                    unmutated=record('kk:t91-one-point#third'),
                    baseline=self.baseline(behind('kk:t91-one-point#third')))
        self.assertEqual(p.status(first), 'uncovered(alternatives without a killed mutant: kk:t91-one-point#third)')
        # a behind-ticket default is covered as any default is, by killed alternatives
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1],
                    defaults=cite('kk:t91-one-point', 'one-meaning', first),
                    baseline=self.baseline(behind(first)))
        self.assertEqual(p.status(first), 'covered-by-default')
        # but never through a recorded alternative
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    defaults=cite('kk:t91-one-point', 'one-meaning', first),
                    unmutated=record('kk:t91-one-point#third'), baseline=self.baseline(behind(first)))
        self.assertEqual(p.status(first), 'uncovered(behind-ticket SLICE: KK-T; alternatives recorded, not killed, '
                                          'at a default behind a ticket: kk:t91-one-point#third)')

    def test_row_faults(self):
        where = f'{self.ID}: behind-ticket row: '
        cases = [
            (f'"{self.ID}" = {{ status = "uncovered", waits_on = "S", behind_ticket = [] , reason = "r" }}\n',
             [f'{where}behind_ticket is no non-empty list of distinct ticket names']),
            (f'"{self.ID}" = {{ status = "uncovered", waits_on = "S", behind_ticket = ["A", "A"], reason = "r" }}\n',
             [f'{where}behind_ticket is no non-empty list of distinct ticket names']),
            (f'"{self.ID}" = {{ status = "uncovered", waits_on = "S", behind_ticket = ["A"] }}\n',
             [f'{where}reason is no non-empty string']),
            (f'"{self.ID}" = {{ status = "covered-by-mutant", waits_on = "S", behind_ticket = ["A"], reason = "r" }}\n',
             [f'{where}status is not uncovered: a reading behind a ticket is uncovered']),
            (f'"{self.ID}" = {{ status = "uncovered", waits_on = "UNASSIGNED", behind_ticket = ["A"], reason = "r" }}\n',
             [f'{where}waits_on names no node']),
            (behind(self.ID)[:-3] + ', why = "x" }\n', [f'{where}unknown key why']),
            (behind('kk:t91-gone#x'), ['kk:t91-gone#x: behind-ticket row: no reading id of the catalogue']),
        ]
        for rows, faults in cases:
            report, seen = Package([ONE], baseline=self.baseline(self.REST + rows)).verdict()
            self.assertEqual(report['behind_ticket']['faults'], faults, rows)
            self.assertTrue(check.readings_fail(report, seen), rows)
            self.assertIn(f'behind-ticket: FAIL {faults[0]}', check.readings_lines(report, seen))

    def test_writer_keeps_tickets_reason_and_node(self):
        p = Package([ONE], baseline=self.baseline(self.REST + behind(self.ID, ('KK-A', 'KK-B'), reason=r'why \"so\"')))
        p.main(['--readings-baseline'])
        self.assertEqual(check.load_baseline(p.root)['reading'][self.ID],
                         {'status': 'uncovered', 'waits_on': 'SLICE', 'behind_ticket': ['KK-A', 'KK-B'],
                          'reason': 'why "so"'})
        # the id the old baseline did not hold is written with UNASSIGNED
        self.assertEqual(p.verdict()[1]['faults'], ['kk:t91-one-point#third: uncovered with no node in the baseline'])


if __name__ == '__main__':
    unittest.main()
