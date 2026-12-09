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
                 registry=REGISTRY, baseline=None, premises=None, flow=None, unmutated=None, pending=None):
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
        env = {check.OPEN_POINTS_ENV: os.path.join(self.root, 'open-points.toml')}
        if pending is not None:
            # krust's pending rows, a JSON array of {"name", "point"} (check.load_pending_rows)
            self.write('pending-rows.json', json.dumps([{'name': n, 'point': f'the point of {n}'} for n in pending]))
            env[check.PENDING_ROWS_ENV] = os.path.join(self.root, 'pending-rows.json')
        self.env = mock.patch.dict(os.environ, env)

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
                             'uncovered(alternatives without every mutant killed: kk:t91-one-point#third)')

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
        self.assertEqual(p.status(left), 'uncovered(alternatives without every mutant killed: '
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


SETTLED = '''id = "t95-settled"
kind = "text"
[ruling]
status = "settled"
'''


def depart_row(evidence='krs/semantics/kore/texts/t95-settled/entry.toml', kind='depart'):
    """A decided registry row of t95-settled, default rest, of `kind` (none where None), whose column of
    source text has `evidence`."""
    out = row('negative-meaning', 'kk:t95-settled', 'rest')
    out += f'kind = "{kind}"\n' if kind else ''
    return out + ('[[parameter.columns]]\nsource = "text"\nrelation = "departs"\noutcome = "a value"\n'
                  f'mutant = "from-start"\nevidence = "{evidence}"\n')


class SettledDeparture(unittest.TestCase):
    """A DEFAULTS.toml row at a settled entry the registry decides by a departure: the entry has no
    [default], and no registry row stands in for it, a departure as any other (a8, 2026-11-30, which
    removed the settled departure of 2026-11-28), so the row needs the entry's [default] as
    everywhere."""
    CITE = cite('kk:t95-settled', 'negative-meaning', 'kk:t95-settled#rest')
    NO_DEFAULT = 'DEFAULTS.toml [[default]] 1: kk:t95-settled has no [default] reading'

    def premcheck(self, registry, entry=SETTLED, defaults=CITE, pending=None):
        return Package([entry], defaults=defaults, registry=registry, pending=pending).report()['premcheck']

    def test_settled_departure_needs_the_entry_default(self):
        self.assertEqual(self.premcheck(depart_row())['faults'], [self.NO_DEFAULT])

    def test_reading_is_still_the_registry_default(self):
        prem = self.premcheck(depart_row(), defaults=cite('kk:t95-settled', 'negative-meaning',
                                                          'kk:t95-settled#from-start'))
        self.assertEqual(prem['faults'], ['DEFAULTS.toml [[default]] 1: reading kk:t95-settled#from-start is '
                                          'not the registry default kk:t95-settled#rest', self.NO_DEFAULT])

    def test_non_departure_row_needs_the_entry_default(self):
        self.assertEqual(self.premcheck(depart_row(kind=None))['faults'], [self.NO_DEFAULT])

    def test_text_column_citing_another_entry_needs_the_entry_default(self):
        prem = self.premcheck(depart_row(evidence='krs/semantics/kore/texts/t97-other/entry.toml'))
        self.assertEqual(prem['faults'], [self.NO_DEFAULT])

    def test_unsettled_entry_needs_its_default(self):
        unsettled = SETTLED.replace('status = "settled"', 'status = "unsettled"')
        self.assertEqual(self.premcheck(depart_row(), entry=unsettled)['faults'], [self.NO_DEFAULT])

    def test_without_a_registry_the_entry_default_is_required(self):
        self.assertEqual(self.premcheck(None)['faults'], [self.NO_DEFAULT])

    def test_a_pending_row_needs_the_entry_default(self):
        prem = self.premcheck(REGISTRY, pending=['negative-meaning'])
        self.assertEqual(prem['faults'], [self.NO_DEFAULT])
        self.assertEqual(prem['pending'], {})


class PendingRow(unittest.TestCase):
    """A DEFAULTS.toml row whose parameter no registry row has and krust's PENDING_ROWS lists is
    pending (a8, 2026-11-28): not a fault, not covered. The pending rows come from the registry
    cause's source ($KORE_IN_K_PENDING_ROWS in a test). A name neither in the registry nor pending is
    a fault; a name in the registry is compared with its row, pending or not."""
    ID = 'kk:t91-one-point#first'
    CITE = cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first')
    # the registry without one-meaning's row
    WITHOUT = REGISTRY.replace(row('one-meaning', 'kk:t91-one-point', 'first'), '')

    def report(self, defaults, pending, registry=None, **extra):
        return Package([ONE, POLICY], defaults=defaults, pending=pending,
                       registry=self.WITHOUT if registry is None else registry, **extra).report()

    def test_pending_row_is_reported_neither_fault_nor_covered(self):
        report = self.report(self.CITE, ['one-meaning'], mutations=KILL_ALTERNATIVES[0], lock=KILL_ALTERNATIVES[1])
        prem = report['premcheck']
        self.assertEqual(prem['faults'], [])
        self.assertEqual(prem['cites'], {})
        self.assertEqual(prem['pending'], {self.ID: 'one-meaning'})
        status = {r['id']: r['status'] for r in report['ids']}[self.ID]
        self.assertEqual(status, "uncovered(its citing rule waits on pending registry row one-meaning "
                                 "(krust's PENDING_ROWS))")
        lines = check.readings_lines(report, {'strict': False, 'faults': [], 'stale': [], 'regressions': []})
        self.assertIn(f"premcheck: pending: {self.ID}: its row waits on pending registry row one-meaning "
                      "(krust's PENDING_ROWS); not a fault, not covered", lines)
        self.assertFalse(check.readings_fail(report, {'strict': True, 'faults': [], 'stale': []}))

    def test_neither_registry_row_nor_pending_is_a_fault(self):
        prem = self.report(self.CITE, ['another-meaning'])['premcheck']
        self.assertEqual(prem['faults'], ["DEFAULTS.toml [[default]] 1: parameter one-meaning is neither a "
                                          "registry row nor pending (krust's PENDING_ROWS)"])
        self.assertEqual(prem['pending'], {})

    def test_a_registry_row_is_compared_though_pending(self):
        prem = self.report(self.CITE, ['one-meaning'], registry=REGISTRY)['premcheck']
        self.assertEqual((prem['faults'], prem['pending']), ([], {}))
        self.assertEqual(prem['cites'], {self.ID: ['KORE-NATIVE.choice']})
        registry = REGISTRY.replace('default = "first"', 'default = "second"')
        prem = self.report(self.CITE, ['one-meaning'], registry=registry)['premcheck']
        self.assertEqual(prem['faults'], ['DEFAULTS.toml [[default]] 1: reading kk:t91-one-point#first is not '
                                          'the registry default kk:t91-one-point#second'])

    def test_a_pending_row_is_still_checked_against_its_entry(self):
        prem = self.report(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#second'),
                           ['one-meaning'])['premcheck']
        self.assertEqual(prem['faults'], ["DEFAULTS.toml [[default]] 1: reading kk:t91-one-point#second is not "
                                          "the entry's default kk:t91-one-point#first"])
        self.assertEqual(prem['pending'], {})

    def test_a_policy_row_waits_too(self):
        registry = self.WITHOUT.replace(row('pick-meaning', 'kk:t93-policy', policy='least-candidate',
                                            picks=('low', 'high')), '')
        report = self.report(cite_policy('kk:t93-policy', 'pick-meaning', 'least-candidate', ['low', 'high']),
                             ['pick-meaning'], registry=registry)
        self.assertEqual(report['premcheck']['faults'], [])
        self.assertEqual(report['premcheck']['policies'], {})
        self.assertEqual(report['premcheck']['pending'], {'t93-policy': 'pick-meaning'})
        self.assertEqual({r['id']: r['status'] for r in report['ids']}['kk:t93-policy#low'],
                         "uncovered(its citing rule waits on pending registry row pick-meaning "
                         "(krust's PENDING_ROWS))")

    def test_without_pending_rows_a_missing_name_keeps_its_fault(self):
        prem = self.report(self.CITE, None)['premcheck']
        self.assertEqual(prem['faults'], ['DEFAULTS.toml [[default]] 1: 0 registry rows name parameter one-meaning'])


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
                                                             'every mutant killed: kk:t94-policy-rest#rest)')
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
        self.assertEqual(seen['regressions'], ['kk:t93-policy#low: covered-by-mutant in the baseline, uncovered now'])
        self.assertEqual(seen['faults'], [])


class Family(unittest.TestCase):
    """An uncovered id's family: its entry's `family` (a8, graph v81), else unclassified; and, as a
    secondary detail, the PREMISES.toml families of the mutants at its point."""
    PREMISES = ('premises = ["ends", "order", "collections"]\n[mutations]\n'
                't91-second-taken = ["collections", "ends"]\nt91-second-taken-site = ["order"]\n')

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
        p = Package([self.of(ONE, 'collections')], mutations=mutation('t91-second-taken-site', 'x'),
                    lock=verdict('t91-second-taken-site'), premises=self.PREMISES)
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

    def test_a_claim_in_prose_takes_nothing(self):
        # a8 (KDINTEG Q1): a mutant claims by its name alone, outside PROSE_ROUTE's one mutant
        for text in ("kk:t91-one-point's reading second taken as the ruling", "(t91's reading second is taken)"):
            p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
            self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')

    def test_by_name_and_site(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x') + mutation('t91-second-taken-equation', 'x'),
                    lock=verdict('t91-second-taken') + verdict('t91-second-taken-equation'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-second-taken, t91-second-taken-equation)')

    def test_a_site_alone(self):
        p = Package([ONE], mutations=mutation('t91-second-taken-apart', 'x'), lock=verdict('t91-second-taken-apart'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-second-taken-apart)')

    def test_every_site_must_be_killed(self):
        # a site left alive is a place kore.k still answers the reading: not covered
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x') + mutation('t91-second-taken-equation', 'x'),
                    lock=verdict('t91-second-taken'))
        self.assertEqual(p.status(self.ID), 'uncovered(mutant without killer: t91-second-taken-equation)')

    def test_a_default_needs_every_site_of_an_alternative_killed(self):
        cited = cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first')
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0] + mutation('t91-third-taken-apart', 'x'),
                    lock=KILL_ALTERNATIVES[1], defaults=cited)
        self.assertEqual(p.status('kk:t91-one-point#first'),
                         'uncovered(alternatives without every mutant killed: kk:t91-one-point#third)')
        p = Package([ONE], mutations=KILL_ALTERNATIVES[0] + mutation('t91-third-taken-apart', 'x'),
                    lock=KILL_ALTERNATIVES[1] + verdict('t91-third-taken-apart'), defaults=cited)
        self.assertEqual(p.status('kk:t91-one-point#first'), 'covered-by-default')

    def test_a_site_is_one_hyphen_free_word(self):
        for mid in ('t91-second-taken-two-words', 't91-second-taken-', 't91-second-takenx'):
            p = Package([ONE], mutations=mutation(mid, 'x'), lock=verdict(mid))
            self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)', mid)

    def test_point_needs_the_point_in_the_name(self):
        hid = 'kk:t92-several-points/left#rest'
        p = Package([SEVERAL], mutations=mutation('t92-rest-taken', 'x'), lock=verdict('t92-rest-taken'))
        self.assertEqual(p.status(hid), 'uncovered(no-mutant)')
        p = Package([SEVERAL], mutations=mutation('t92-left-rest-taken-site', 'x'),
                    lock=verdict('t92-left-rest-taken-site'))
        self.assertEqual(p.status(hid), 'covered-by-mutant(t92-left-rest-taken-site)')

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


T214 = '''id = "t214-eq-nonexec-owise"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "in-order"
[[reading]]
name = "outside-order"
'''


class ProseRoute(unittest.TestCase):
    """The prose route, restricted to eq-nonexec-in-order's claim of kk:t214-eq-nonexec-owise#in-order
    (a8, KDINTEG Q1 (a); the DECIDE4 slice deletes it)."""
    ID = 'kk:t214-eq-nonexec-owise#in-order'
    REFS = [(ID, ['kk:t214-eq-nonexec-owise', 't214'], 'in-order'),
            ('kk:t214-eq-nonexec-owise#outside-order', ['kk:t214-eq-nonexec-owise', 't214'], 'outside-order'),
            ('kk:t91-one-point#second', ['kk:t91-one-point', 't91'], 'second')]
    CLAIM = "kk:t214-eq-nonexec-owise's reading in-order taken as the ruling"

    def test_the_one_mutant_and_id(self):
        claims = check.prose_route(
            [('eq-nonexec-in-order', self.CLAIM + "; kk:t214-eq-nonexec-owise's reading outside-order is taken"),
             ('a', "kk:t91-one-point's reading second is taken"),
             ('b', self.CLAIM)], self.REFS)
        self.assertEqual(claims, {'eq-nonexec-in-order': {self.ID}})

    def test_its_claim_still_needs_its_text(self):
        self.assertEqual(check.prose_route([('eq-nonexec-in-order', 'nothing')], self.REFS), {})
        # t214's is not inside t1214's
        self.assertEqual(check.prose_route([('eq-nonexec-in-order', "t1214's reading in-order is taken")],
                                           self.REFS), {})

    def test_covered_by_its_kill(self):
        p = Package([T214], mutations=mutation('eq-nonexec-in-order', self.CLAIM), lock=verdict('eq-nonexec-in-order'))
        report = p.report()
        self.assertEqual({r['id']: r['status'] for r in report['ids']}[self.ID], 'covered-by-mutant(eq-nonexec-in-order)')
        self.assertEqual([c['mutant'] for c in report['claimers_without_taken_suffix']], ['eq-nonexec-in-order'])


T13 = '''id = "t13-fn-no-equation"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "closure-none"
[[reading]]
name = "rest"
'''

C11 = '''id = "c11-fn-no-equation"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "closure-none+applied-blocks"
[[reading]]
name = "rest"
'''


class ProseRouteC11(unittest.TestCase):
    """t13-closure-none-taken takes c11's closure-none+applied-blocks by its text, beside its own
    reading by its name (a8, NOMUT, option (b))."""
    ID = 'kk:c11-fn-no-equation#closure-none+applied-blocks'
    OWN = 'kk:t13-fn-no-equation#closure-none'
    CLAIM = "kk:t13-fn-no-equation's reading closure-none is taken; kk:c11-fn-no-equation's reading closure-none+applied-blocks is taken"

    def test_both_ids_by_its_kill_and_no_name_off_the_rule(self):
        p = Package([T13, C11], mutations=mutation('t13-closure-none-taken', self.CLAIM),
                    lock=verdict('t13-closure-none-taken'))
        report = p.report()
        status = {r['id']: r['status'] for r in report['ids']}
        self.assertEqual(status[self.ID], 'covered-by-mutant(t13-closure-none-taken)')
        self.assertEqual(status[self.OWN], 'covered-by-mutant(t13-closure-none-taken)')
        self.assertEqual(status['kk:c11-fn-no-equation#rest'], 'uncovered(no-mutant)')
        self.assertEqual(report['mismatched_taken_names'], [])

    def test_its_claim_still_needs_its_text(self):
        p = Package([T13, C11], mutations=mutation('t13-closure-none-taken', 'x'), lock=verdict('t13-closure-none-taken'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')
        # the route is the named mutant's alone
        p = Package([T13, C11], mutations=mutation('t13-other-taken', self.CLAIM), lock=verdict('t13-other-taken'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')


class Evidence(unittest.TestCase):
    """An evidence mutant is named <tNNN>-<what>-evidence (a8, KDINTEG Q1 (b))."""
    TEXT = 'no reading of its text'

    def test_listed_apart_and_covered_iff_killed(self):
        p = Package([ONE], mutations=mutation('t91-library-evidence', self.TEXT) + mutation('t91-other-evidence', self.TEXT),
                    lock=verdict('t91-library-evidence') + verdict('t91-other-evidence', status='survived', killer=None))
        report = p.report()
        self.assertEqual(report['evidence_mutants'], {
            't91-library-evidence': {'entry': 'kk:t91-one-point', 'killed': True, 'status': 'covered'},
            't91-other-evidence': {'entry': 'kk:t91-one-point', 'killed': False, 'status': 'uncovered'}})
        self.assertEqual(report['mismatched_taken_names'], [])
        self.assertEqual(report['claimers_without_taken_suffix'], [])

    def test_never_takes_a_reading(self):
        # its name holds second's mutant name, and it still takes no reading
        p = Package([ONE], mutations=mutation('t91-second-taken-evidence', self.TEXT),
                    lock=verdict('t91-second-taken-evidence'))
        report = p.report()
        self.assertEqual({r['id']: r['status'] for r in report['ids']}['kk:t91-one-point#second'],
                         'uncovered(no-mutant)')
        self.assertIn('t91-second-taken-evidence', report['evidence_mutants'])

    def test_its_entry_is_by_number(self):
        p = Package([ONE], mutations=mutation('t95-library-evidence', self.TEXT) + mutation('t91-evidence', self.TEXT))
        report = p.report()
        self.assertIsNone(report['evidence_mutants']['t95-library-evidence']['entry'])
        self.assertIsNone(report['evidence_mutants']['t91-evidence']['entry'])

    def test_the_old_lead_is_no_evidence_mutant(self):
        p = Package([ONE], mutations=mutation('t91-library-taken', 'An evidence mutant of kk:t91-one-point'))
        self.assertEqual(p.report()['evidence_mutants'], {})


class Ratchet(unittest.TestCase):
    def baseline(self, readings, evidence='', strict=False):
        return f'strict = {"true" if strict else "false"}\n[reading]\n{readings}[evidence]\n{evidence}'

    def test_no_baseline(self):
        _, seen = Package([ONE]).verdict()
        self.assertEqual(seen, {'strict': False, 'faults': [],
                                   'stale': ['no baseline: native/READINGS-BASELINE.toml'], 'regressions': []})

    def test_written_baseline_has_no_fault(self):
        # the writer derives each uncovered id's gap (a8, RBSTATUS): nothing is left for a hand node
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x') + mutation('t91-ev-evidence', Evidence.TEXT),
                    lock=verdict('t91-second-taken'))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn('uncovered by gap: 2 no-mutant', out)
        _, seen = p.verdict()
        self.assertEqual(seen, {'strict': False, 'faults': [], 'stale': [], 'regressions': []})
        data = check.load_baseline(p.root)
        self.assertEqual(data['reading']['kk:t91-one-point#first'],
                         {'status': 'uncovered', 'gap': ['no-mutant', 'no-citing-rule']})
        self.assertEqual(data['reading']['kk:t91-one-point#second'], {'status': 'covered-by-mutant'})
        self.assertEqual(data['evidence'], {'t91-ev-evidence': {'status': 'uncovered'}})
        # --waits-on is gone with the hand nodes
        with self.assertRaises(SystemExit):
            p.main(['--readings-baseline', '--waits-on', 'H24'])

    def test_writer_keeps_strict_and_puts_the_gap_beside_a_node(self):
        p = Package([ONE], baseline=self.baseline(
            '"kk:t91-one-point#first" = { status = "uncovered", waits_on = "KDEFAULTS" }\n', strict=True))
        p.main(['--readings-baseline'])
        data = check.load_baseline(p.root)
        self.assertIs(data['strict'], True)
        # first, the default, is missing its alternatives' mutants and its citing rule: both, a list
        # (a8, RBSTATUS2), one gap a string; its hand node stays beside them (a8, READINGS2 ruling 3)
        self.assertEqual(data['reading']['kk:t91-one-point#first'],
                         {'status': 'uncovered', 'waits_on': 'KDEFAULTS', 'gap': ['no-mutant', 'no-citing-rule']})
        self.assertEqual(data['reading']['kk:t91-one-point#third'], {'status': 'uncovered', 'gap': 'no-mutant'})

    def test_faults_and_stale_rows(self):
        p = Package([ONE], mutations=mutation('t91-third-taken', 'x') + mutation('t91-ev-evidence', Evidence.TEXT),
                    lock=verdict('t91-third-taken'), baseline=self.baseline(
                        '"kk:t91-one-point#first" = { status = "covered-by-default" }\n'
                        '"kk:t91-one-point#third" = { status = "uncovered", waits_on = "H24" }\n'
                        '"kk:t91-gone#x" = { status = "uncovered", waits_on = "H24" }\n',
                        '"t91-ev-evidence" = { status = "covered" }\n'))
        report, seen = p.verdict()
        self.assertEqual(seen['faults'], [
            'kk:t91-one-point#second: uncovered and not in the baseline '
            '(check.py --readings-baseline writes it with its gap, no-mutant)'])
        # covered to uncovered is the regressions check's, apart from the ratchet's faults (RBSTATUS2)
        self.assertEqual(seen['regressions'], [
            'kk:t91-one-point#first: covered-by-default in the baseline, uncovered now',
            'evidence mutant t91-ev-evidence: covered in the baseline, uncovered now'])
        self.assertEqual(seen['stale'], ['kk:t91-one-point#third: uncovered, covered-by-mutant now',
                                            'kk:t91-gone#x: in the baseline, no reading id of the catalogue'])
        self.assertFalse(seen['strict'])
        self.assertFalse(check.readings_fail(report, seen))
        lines = check.readings_lines(report, seen)
        self.assertIn('readings regressions: would fail: kk:t91-one-point#first: covered-by-default in the baseline, '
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
        self.assertIn('3 faults (3 uncovered ids with no gap and no node), 0 stale rows', lines[-1])


class Mismatch(unittest.TestCase):
    def test_taken_name_on_the_rule_without_a_claim(self):
        # a mutant named by the rule takes its reading by name alone: it is on the rule
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'], [])

    def test_a_site_name_on_the_rule(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x') + mutation('t91-second-taken-equation', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'], [])

    def test_taken_name_claiming_nothing(self):
        # a -taken name, with a site or none, that is no reading's mutant name is off the rule
        p = Package([ONE], mutations=mutation('nothing-taken', 'x') + mutation('t91-fourth-taken-apart', 'x')
                    + mutation('t91-second-taken-two-words', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'],
                         [{'mutant': 'nothing-taken', 'claims': [], 'rule_names': []},
                          {'mutant': 't91-fourth-taken-apart', 'claims': [], 'rule_names': []}])

    def test_a_prose_claim_off_the_route_is_no_claimer(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text))
        report = p.report()
        self.assertEqual(report['mismatched_taken_names'], [])
        self.assertEqual(report['claimers_without_taken_suffix'], [])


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
                         'uncovered(alternatives without every mutant killed: kk:t91-one-point#third)')

    def test_a_policy_whose_unpicked_reading_is_waived(self):
        p = Package([POLICY_REST], mutations=mutation('t94-rest-taken', 'x'), lock=verdict('t94-rest-taken'),
                    controls={'c1-low': '', 'c2-high': ''},
                    defaults=cite_policy('kk:t94-policy-rest', 'pick-rest-meaning', 'least-candidate',
                                         ['low', 'high'], {'low': ['c1-low'], 'high': ['c2-high']}),
                    flow=waiver('t94-rest-taken'))
        self.assertEqual(p.status('kk:t94-policy-rest#low'),
                         'uncovered(readings the policy never picks without every mutant killed: kk:t94-policy-rest#rest)')
        p.write('native/FLOW.toml', '')
        self.assertEqual(p.status('kk:t94-policy-rest#low'), 'covered-by-default')

    def test_waived_evidence_mutant_is_uncovered(self):
        p = Package([ONE], mutations=mutation('t91-library-evidence', Evidence.TEXT), lock=verdict('t91-library-evidence'),
                    flow=waiver('t91-library-evidence'))
        self.assertEqual(p.report()['evidence_mutants']['t91-library-evidence'],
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
                         'uncovered(alternatives without every mutant killed: kk:t91-one-point#second)')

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
        # its -taken mutant, killed, survived or waived, and a mutant at a site of its name
        for mutations, lock, flow, mid in (
                (mutation('t91-second-taken', 'x'), verdict('t91-second-taken'), None, 't91-second-taken'),
                (mutation('t91-second-taken', 'x'), '', None, 't91-second-taken'),
                (mutation('t91-second-taken', 'x'), verdict('t91-second-taken'), waiver('t91-second-taken'),
                 't91-second-taken'),
                (mutation('t91-second-taken-site', 'x'), '', None, 't91-second-taken-site')):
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
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': [], 'regressions': []})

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
        self.assertEqual(seen, {'strict': False, 'faults': [], 'stale': [], 'regressions': []})
        # from covered-by-default: a stale row, as between any two covered classes
        _, seen = Package([ONE], unmutated=record('kk:t91-one-point#third'), baseline=base('covered-by-default'),
                          **kw).verdict()
        self.assertEqual(seen['stale'], [f'{first}: covered-by-default, covered-with-recorded now'])
        # the record dropped: the default and the reading are uncovered, each a fault, the default's a
        # regression (its own check, RBSTATUS2)
        _, seen = Package([ONE], baseline=base('covered-with-recorded'), **kw).verdict()
        self.assertEqual(seen['regressions'], [f'{first}: covered-with-recorded in the baseline, uncovered now'])
        self.assertEqual(seen['faults'], [
            'kk:t91-one-point#third: recorded-no-mutation in the baseline, uncovered now: '
            'its record is dropped and no mutant kills it'])

    def test_written_with_recorded(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'),
                    defaults=cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                    unmutated=record('kk:t91-one-point#third'))
        p.main(['--readings-baseline'])
        self.assertEqual(check.load_baseline(p.root)['reading']['kk:t91-one-point#first'],
                         {'status': 'covered-with-recorded'})
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': [], 'regressions': []})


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
        self.assertEqual(p.verdict()[1], {'strict': False, 'faults': [], 'stale': [], 'regressions': []})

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
        self.assertEqual(p.status(first), 'uncovered(alternatives without every mutant killed: kk:t91-one-point#third)')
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
        # the id the old baseline did not hold is written with its gap, no fault
        self.assertEqual(check.load_baseline(p.root)['reading']['kk:t91-one-point#third'],
                         {'status': 'uncovered', 'gap': 'no-mutant'})
        self.assertEqual(p.verdict()[1]['faults'], [])

    def test_writer_keeps_hand_nodes_and_comments(self):
        # a8's ruling 3 on READINGS2: a bare node stays beside the derived gap, and every comment
        # below the header stays in front of its row, a comment whose row is gone where it stood
        rows = ('# about first\n# a second line\n' + self.REST
                + '# about an id the catalogue lost\n"kk:t91-one-point#gone" = { status = "uncovered", waits_on = "X" }\n'
                + '"kk:t91-one-point#second" = { status = "uncovered", waits_on = "H25" }\n# the table ends\n')
        p = Package([ONE], baseline=self.baseline(rows) + '# about the evidence table\n')
        p.main(['--readings-baseline'])
        held = check.load_baseline(p.root)['reading']
        self.assertEqual(held['kk:t91-one-point#first'],
                         {'status': 'uncovered', 'waits_on': 'H24', 'gap': ['no-mutant', 'no-citing-rule']})
        self.assertEqual(held['kk:t91-one-point#second'], {'status': 'uncovered', 'waits_on': 'H25', 'gap': 'no-mutant'})
        self.assertEqual(held['kk:t91-one-point#third'], {'status': 'uncovered', 'gap': 'no-mutant'})
        path = os.path.join(p.root, 'native', 'READINGS-BASELINE.toml')
        with open(path) as f:
            text = f.read()
        lines = text.splitlines()
        first = lines.index('# about first')
        self.assertEqual(lines[first + 1], '# a second line')
        self.assertTrue(lines[first + 2].startswith('"kk:t91-one-point#first"'))
        lost = lines.index('# about an id the catalogue lost')
        self.assertTrue(lines[lost + 1].startswith('"kk:t91-one-point#second"'))
        end = lines.index('# the table ends')
        self.assertTrue(lines[end - 1].startswith('"kk:t91-one-point#third"'))
        self.assertIn('# about the evidence table', lines)
        p.main(['--readings-baseline'])
        with open(path) as f:
            self.assertEqual(f.read(), text)


def frontend(*rows, form='control'):
    """FRONTEND-TESTS.toml's rows of one form, each (reading, test), (reading, test, argument) or a
    dict of its keys."""
    out = ''
    for r in rows:
        if isinstance(r, dict):
            keys = r
        else:
            keys = {'reading': r[0], 'test': r[1]}
            if len(r) > 2:
                keys['argument'] = r[2]
        out += f'[[{form}]]\n' + ''.join(f'{k} = {json.dumps(v)}\n' for k, v in keys.items())
    return out


class CodeMutant(unittest.TestCase):
    """The baseline's [code_mutant] table (a8, 2026-12-01; widened by the audit item (C)): a mutant
    whose only kill today is a ticket answer, no kill by meaning (OVERASK), owed a value killer."""
    MID = 't95-code-taken-back'
    TICKET_KILLER = 'native/controls/c9-x/kore-k.toml'

    def baseline(self, row):
        return f'strict = false\n[reading]\n[evidence]\n[code_mutant]\n"{self.MID}" = {{ {row} }}\n'

    def row(self, tickets=('KK-T',), killers=None, extra=''):
        out = (f'status = "uncovered", behind_ticket = [{", ".join(json.dumps(t) for t in tickets)}], '
               'reason = "its killer answers the ticket"')
        if killers is not None:
            out += f', ticket_killers = [{", ".join(json.dumps(k) for k in killers)}]'
        return out + extra

    def package(self, row, lock='', flow=None, mutations=None):
        p = Package([ONE], mutations=mutation(self.MID, 'x') if mutations is None else mutations, lock=lock,
                    baseline=self.baseline(row), flow=flow)
        p.write(self.TICKET_KILLER, '# a control document\n')
        return p

    def test_no_kill_recorded_holds(self):
        report, seen = self.package(self.row()).verdict()
        code = report['code_mutant']
        self.assertEqual(sorted(code['rows']), [self.MID])
        self.assertEqual((code['droppable'], code['faults'], code['count'], code['killed']), ({}, [], 1, 0))
        self.assertEqual(seen['stale'], [])
        lines = check.readings_lines(report, seen)
        self.assertIn(f'code-mutant: 1 code mutants (no reading taken, no evidence mutant), 0 killed in '
                      f'native/kink.lock; 1 owed a value killer (native/READINGS-BASELINE.toml [code_mutant]): '
                      f'{self.MID} (KK-T); 0 droppable, 0 faults', lines)

    def test_a_ticket_killer_is_no_recorded_fact(self):
        # a8's ruling 1: accepted only where kink.lock holds the mutant's own answer there, which its
        # run rows never record, even where they name the program as the killer
        report, seen = self.package(self.row(killers=[self.TICKET_KILLER]),
                                    lock=verdict(self.MID, killer=self.TICKET_KILLER)).verdict()
        faults = report['code_mutant']['faults']
        self.assertEqual(len(faults), 1)
        self.assertIn(f'ticket_killers: {self.TICKET_KILLER}: native/kink.lock holds no answer of the mutant', faults[0])
        self.assertTrue(check.readings_fail(report, seen))

    def test_a_killer_expected_to_answer_the_ticket_holds(self):
        flow = ('[[waiver]]\ncheck = "expectation"\nprogram = "native/controls/c8-y/kore-k.toml"\n'
                'ticket = "KK-T"\n')
        report, _ = self.package(self.row(), lock=verdict(self.MID, killer='native/controls/c8-y/kore-k.toml'),
                                 flow=flow).verdict()
        self.assertEqual(sorted(report['code_mutant']['rows']), [self.MID])
        self.assertEqual(report['code_mutant']['droppable'], {})

    def test_another_killer_is_droppable_and_the_writer_keeps_it(self):
        other = 'native/controls/c7-z/kore-k.toml'
        flow = (f'[[waiver]]\ncheck = "expectation"\nprogram = "{self.TICKET_KILLER}"\nticket = "KK-T"\n')
        lock = (f'[[run.mutation]]\nid = "{self.MID}"\nstatus = "killed"\nkiller = "{self.TICKET_KILLER}"\n'
                f'projections = [{{ name = "kore-text", status = "killed", killer = "{other}" }}]\n')
        p = self.package(self.row(), lock=lock, flow=flow)
        report, seen = p.verdict()
        self.assertEqual(report['code_mutant']['droppable'], {self.MID: [other]})
        self.assertEqual(report['code_mutant']['rows'], {})
        self.assertEqual(seen['stale'], [f'code mutant {self.MID}: droppable: native/kink.lock records a kill by '
                                         f'no ticket killer of its [code_mutant] row ({other}); drop the row by '
                                         'hand if it is by value'])
        self.assertFalse(check.readings_fail(report, seen))
        code, out = p.main(['--readings-baseline'])
        self.assertEqual(code, 0)
        self.assertIn(f'droppable [code_mutant] rows, kept (a kill recorded by no ticket killer: read it, then '
                      f'drop the row by hand if by value): {self.MID}', out)
        self.assertEqual(sorted(check.load_baseline(p.root)['code_mutant']), [self.MID])

    def test_the_writer_keeps_a_holding_row(self):
        p = self.package(self.row())
        self.assertEqual(p.main(['--readings-baseline'])[0], 0)
        kept = check.load_baseline(p.root)['code_mutant'][self.MID]
        self.assertEqual(kept, {'status': 'uncovered', 'behind_ticket': ['KK-T'],
                                'reason': 'its killer answers the ticket'})
        with open(os.path.join(p.root, 'native', 'READINGS-BASELINE.toml')) as f:
            before = f.read()
        p.main(['--readings-baseline'])
        with open(os.path.join(p.root, 'native', 'READINGS-BASELINE.toml')) as f:
            self.assertEqual(f.read(), before)

    def test_faults(self):
        cases = [
            (self.row(), mutation('t95-other', 'x'), 'no mutation of native/MUTATIONS.toml has the id'),
            (self.row(tickets=()), None, 'behind_ticket is no non-empty list of distinct ticket names'),
            (self.row(extra=', waits_on = "X"'), None, 'unknown key waits_on'),
            (self.row(killers=[self.TICKET_KILLER]), None, 'holds no answer of the mutant there'),
        ]
        for row, mutations, fault in cases:
            with self.subTest(fault=fault):
                p = self.package(row, mutations=mutations)
                report = p.report()
                faults = report['code_mutant']['faults']
                self.assertEqual(len(faults), 1)
                self.assertIn(fault, faults[0])
                self.assertTrue(check.readings_fail(report, check.ratchet(report, check.load_baseline(p.root))))
                code, out = p.main(['--readings-baseline'])
                self.assertEqual(code, 1)
                self.assertIn('not written', out)

    def test_a_mutant_that_takes_a_reading_is_owed_and_covers_nothing(self):
        # the audit item (C): a reading's mutant whose only kill is a ticket is tabled too, and its
        # recorded kill covers its reading no more than a waived mutant's does
        second = 'kk:t91-one-point#second'
        lock = verdict('t91-second-taken-back')
        p = Package([ONE], mutations=mutation('t91-second-taken-back', 'x'), lock=lock)
        self.assertTrue(p.status(second).startswith('covered-by-mutant'))
        p = Package([ONE], mutations=mutation('t91-second-taken-back', 'x'), lock=lock,
                    baseline='[reading]\n[code_mutant]\n"t91-second-taken-back" = { ' + self.row() + ' }\n')
        report = p.report()
        self.assertEqual(report['code_mutant']['faults'], [])
        self.assertEqual(report['code_mutant']['droppable'], {'t91-second-taken-back': ['native/controls/c9-x/kore-k.toml']})
        self.assertTrue(p.status(second).startswith('uncovered'))


def kompile_exit(code):
    """An entry's evidence.json recording kompile's exit code alone."""
    return json.dumps({'kompile': {'exit': code}})


class Frontend(unittest.TestCase):
    """FRONTEND-TESTS.toml (a8, FRONTCOV; corrected 2026-11-28): the reading ids of an entry kompile
    rejects every text of, kore.k unable to speak to it, counted apart from kore.k's coverage and
    from UNMUTATED.toml: a distinguishing control covers nothing, a family's hypotheses are its
    members (FRONTCOV-4), a reading that is a member is a relation with no status of its own, and
    covered needs a decision no row form records yet."""
    TEST = 'krs/crates/krs-exec/tests/frontend_readings.rs::t91_first'
    FIRST, SECOND, THIRD = (f'kk:t91-one-point#{r}' for r in ('first', 'second', 'third'))
    # third is a family of the members a and b; second is the member a
    THIRD_A, THIRD_B = f'{THIRD}[a]', f'{THIRD}[b]'
    SECOND_TEST, A_TEST, B_TEST, FAMILY_TEST, MEMBER_TEST = (
        f'krs/crates/krs-exec/tests/frontend_readings.rs::t91_{t}'
        for t in ('second', 'third_a', 'third_b', 'third_is_a_family', 'second_is_a'))
    LINE_END = ('(FRONTEND-TESTS.toml); {} families of {} members, {} of them a reading; {} evidence mutants, '
                'uncovered (no krs test compiles the text); {} faults')

    def package(self, rows, exit_code=113, **kw):
        p = Package([ONE, SEVERAL], **kw)
        p.write(check.FRONTEND_FILE, rows)
        if exit_code is not None:
            p.write('texts/t91-one-point/evidence.json', kompile_exit(exit_code))
        return p

    def family(self, a=True, b=True, relation=True):
        """third a family of a and b, second the member a (`relation`), with a control on each
        member."""
        rows = frontend({'reading': self.THIRD, 'members': ['a', 'b'], 'argument': 'its choice is a or b',
                         'test': self.FAMILY_TEST}, form='family')
        if relation:
            rows += frontend({'reading': self.SECOND, 'family': self.THIRD, 'member': 'a', 'test': self.MEMBER_TEST,
                              'argument': 'its one behaviour is a'}, form='not_distinguishable')
        if a:
            rows += frontend({'reading': self.THIRD, 'member': 'a', 'test': self.A_TEST})
        if b:
            rows += frontend({'reading': self.THIRD, 'member': 'b', 'test': self.B_TEST})
        return rows

    def test_statuses_are_counted_on_a_line_of_their_own(self):
        p = self.package(frontend((self.FIRST, self.TEST), (self.SECOND, self.SECOND_TEST)))
        report = p.report()
        status = {r['id']: r['status'] for r in report['ids']}
        self.assertEqual(status[self.FIRST], f'distinguishing-control({self.TEST})')
        self.assertEqual(status[self.SECOND], f'distinguishing-control({self.SECOND_TEST})')
        # every reading id of an entry a row names is a frontend id; one no row names is uncovered
        self.assertEqual(status[self.THIRD], f'uncovered({check.NO_KRS_CASE})')
        self.assertEqual(report['frontend']['ids'], [self.FIRST, self.SECOND, self.THIRD])
        self.assertEqual(report['frontend']['tests'], {self.FIRST: self.TEST, self.SECOND: self.SECOND_TEST})
        self.assertEqual(report['frontend']['counts'], {'covered-by-krs-case': 0, 'distinguishing-control': 2,
                                                        'uncovered': 1})
        self.assertEqual(report['frontend']['faults'], [])
        # kore.k's counts and families hold SEVERAL's three ids alone
        self.assertEqual(sum(report['counts'].values()), 3)
        self.assertNotIn('family', {r['id']: r for r in report['ids']}[self.THIRD])
        seen = check.ratchet(report, None)
        lines = check.readings_lines(report, seen)
        self.assertTrue(lines[0].startswith('readings: 3 reading ids, '), lines[0])
        self.assertIn('frontend: 3 frontend ids: 0 covered, 2 with a distinguishing control, 1 with no control '
                      + self.LINE_END.format(0, 0, 0, 0, 0), lines)
        self.assertFalse(check.readings_fail(report, seen))

    def test_a_family_has_its_members_as_hypotheses(self):
        report = self.package(frontend((self.FIRST, self.TEST)) + self.family()).report()
        self.assertEqual(report['frontend']['faults'], [])
        rows = {r['id']: r for r in report['ids']}
        # second is the member a: it has the member's control, and the relation gives it no status
        self.assertEqual(rows[self.SECOND]['status'], f'distinguishing-control({self.A_TEST})')
        self.assertEqual(rows[self.SECOND]['member_of'], self.THIRD_A)
        # the family's status is its members'
        self.assertEqual(rows[self.THIRD]['status'], f'distinguishing-control({self.A_TEST}, {self.B_TEST})')
        self.assertEqual(rows[self.THIRD]['members'], {self.THIRD_A: f'distinguishing-control({self.A_TEST})',
                                                       self.THIRD_B: f'distinguishing-control({self.B_TEST})'})
        front = report['frontend']
        self.assertEqual(front['families'], {self.THIRD: {'members': rows[self.THIRD]['members'],
                                                          'test': self.FAMILY_TEST}})
        self.assertEqual(front['relations'], {self.SECOND: {'member': self.THIRD_A, 'test': self.MEMBER_TEST}})
        self.assertEqual(front['tests'], {self.FIRST: self.TEST})
        self.assertEqual(front['counts'], {'covered-by-krs-case': 0, 'distinguishing-control': 3, 'uncovered': 0})
        self.assertIn('frontend: 3 frontend ids: 0 covered, 3 with a distinguishing control, 0 with no control '
                      + self.LINE_END.format(1, 2, 1, 0, 0), check.readings_lines(report, check.ratchet(report, None)))
        # a member with no control leaves the family uncovered, naming it
        rows = {r['id']: r for r in self.package(self.family(b=False)).report()['ids']}
        self.assertEqual(rows[self.THIRD]['status'],
                         f'uncovered(no krs control of the member {self.THIRD_B}; FRONTEND-TESTS.toml)')
        self.assertEqual(rows[self.THIRD]['members'][self.THIRD_B], f'uncovered({check.NO_KRS_CASE})')
        # with no control of the member, the reading that is it is uncovered: the relation is none
        rows = {r['id']: r for r in self.package(self.family(a=False)).report()['ids']}
        self.assertEqual(rows[self.SECOND]['status'], f'uncovered({check.NO_KRS_CASE})')
        self.assertEqual(rows[self.THIRD]['status'],
                         f'uncovered(no krs control of the member {self.THIRD_A}; FRONTEND-TESTS.toml)')

    def test_an_entry_whose_rows_name_members_alone_is_a_frontend_entry(self):
        # a family and a member's control, no row of a plain reading: t91 is a frontend entry still,
        # out of kore.k's counts
        report = self.package(self.family(a=False, relation=False)).report()
        self.assertEqual(report['frontend']['faults'], [])
        self.assertEqual(report['frontend']['ids'], [self.FIRST, self.SECOND, self.THIRD])
        self.assertEqual(sum(report['counts'].values()), 3)
        status = {r['id']: r['status'] for r in report['ids']}
        self.assertEqual(status[self.FIRST], f'uncovered({check.NO_KRS_CASE})')
        self.assertEqual(status[self.THIRD], f'uncovered(no krs control of the member {self.THIRD_A}; FRONTEND-TESTS.toml)')

    def test_family_row_faults(self):
        fam = {'reading': self.THIRD, 'members': ['a', 'b'], 'argument': 'x', 'test': self.TEST}
        rel = {'reading': self.SECOND, 'family': self.THIRD, 'member': 'a', 'test': self.TEST, 'argument': 'x'}
        p = self.package(frontend(
            fam,
            dict(fam, reading=self.FIRST, members=['a']),
            dict(fam, reading=self.FIRST, members=['a', 'a']),
            dict(fam, reading=self.FIRST, members=['a', 'x/y']),
            dict(fam, reading=self.FIRST, members='a, b'),
            dict(fam), form='family') + frontend(
            rel,
            dict(rel, reading=self.THIRD),
            dict(rel, family=self.FIRST),
            dict(rel, family='kk:t92-several-points#rest'),
            dict(rel, member='c'),
            dict(rel, member='b'),
            dict(rel, reading=self.FIRST), form='not_distinguishable') + frontend(
            (self.THIRD, self.TEST),
            {'reading': self.FIRST, 'member': 'a', 'test': self.TEST},
            {'reading': self.THIRD, 'member': 'c', 'test': self.TEST},
            (self.SECOND, self.TEST),
            {'reading': self.THIRD, 'member': 'b', 'test': self.TEST},
            {'reading': self.THIRD, 'member': 'b', 'test': self.TEST},
            {'reading': self.THIRD, 'member': '', 'test': self.TEST}))
        f, n, c = ('FRONTEND-TESTS.toml [[family]]', 'FRONTEND-TESTS.toml [[not_distinguishable]]',
                   'FRONTEND-TESTS.toml [[control]]')
        members = 'members is no list of two or more distinct names (lowercase words joined by hyphens)'
        self.assertEqual(p.report()['frontend']['faults'], [
            f'{f} 2: {members}', f'{f} 3: {members}', f'{f} 4: {members}', f'{f} 5: {members}',
            f'{f} 6: another row ([[family]] 1) names {self.THIRD}',
            f'{n} 2: {self.THIRD} is a family ([[family]]): its hypotheses are its members '
            f'({self.THIRD_A}, {self.THIRD_B})',
            f'{n} 3: {self.FIRST} is no family ([[family]]) of kk:t91-one-point',
            f'{n} 4: kk:t92-several-points#rest is no family ([[family]]) of kk:t91-one-point',
            f'{n} 5: c is no member of the family {self.THIRD} (a, b)',
            f'{n} 6: another row makes {self.SECOND} a member ({self.THIRD_A})',
            f'{n} 7: {self.THIRD_A} is {self.SECOND} already',
            f'{c} 1: {self.THIRD} is a family ([[family]]): its hypotheses are its members '
            f'({self.THIRD_A}, {self.THIRD_B})',
            f'{c} 2: {self.FIRST} has no [[family]] row, so no member a',
            f'{c} 3: c is no member of the family {self.THIRD} (a, b)',
            f'{c} 4: {self.SECOND} is {self.THIRD_A} ([[not_distinguishable]]): a control names the member',
            f'{c} 6: another row ([[control]] 5) names {self.THIRD_B}',
            f'{c} 7: member is no non-empty string'])

    def test_no_file_and_header_only_file(self):
        for rows in (None, '# a header and no rows\n'):
            p = Package([ONE, SEVERAL]) if rows is None else self.package(rows)
            report = p.report()
            self.assertEqual(report['frontend']['ids'], [])
            self.assertEqual(report['frontend']['faults'], [])
            lines = check.readings_lines(report, check.ratchet(report, None))
            self.assertIn('frontend: 0 frontend ids: 0 covered, 0 with a distinguishing control, 0 with no control '
                          + self.LINE_END.format(0, 0, 0, 0, 0), lines)
            self.assertTrue(lines[0].startswith('readings: 6 reading ids, '), lines[0])

    def test_row_faults_fail_the_run(self):
        p = self.package(frontend(
            {'reading': self.FIRST, 'test': self.TEST, 'status': 'awaits'},
            {'reading': self.FIRST},
            (self.FIRST, 'frontend_readings.rs'),
            (self.FIRST, '/abs/x.rs::t'),
            (self.FIRST, 'krs/x.rs::not-an-ident'),
            ('kk:t91-gone#x', self.TEST),
            (self.SECOND, self.TEST),
            (self.THIRD, self.TEST)) + frontend(
            (self.SECOND, self.TEST, 'x'),
            (self.FIRST, self.TEST), form='not_distinguishable'), mutations=mutation('t91-third-taken', 'x'))
        report = p.report()
        c, n = 'FRONTEND-TESTS.toml [[control]]', 'FRONTEND-TESTS.toml [[not_distinguishable]]'
        # the relations are read before the controls (check.FRONTEND_FORMS)
        self.assertEqual(report['frontend']['faults'], [
            f'{n} 1: family is no non-empty string',
            f'{n} 1: member is no non-empty string',
            f'{n} 2: family is no non-empty string',
            f'{n} 2: member is no non-empty string',
            f'{n} 2: argument is no non-empty string',
            f'{c} 1: unknown key status',
            f'{c} 2: test is no non-empty string',
            f"{c} 3: test 'frontend_readings.rs' is not <path>.rs::<test name>",
            f"{c} 4: test '/abs/x.rs::t' is not <path>.rs::<test name>",
            f"{c} 5: test 'krs/x.rs::not-an-ident' is not <path>.rs::<test name>",
            f'{c} 6: kk:t91-gone#x is no reading id of the catalogue (check.py --reading-ids)',
            f'{c} 8: {self.THIRD} is taken by a mutant: t91-third-taken'])
        # the one row without a fault makes t91 a frontend entry
        self.assertEqual(report['frontend']['tests'], {self.SECOND: self.TEST})
        seen = check.ratchet(report, None)
        self.assertTrue(check.readings_fail(report, seen))
        lines = check.readings_lines(report, seen)
        self.assertIn(f'frontend: FAIL {c} 1: unknown key status', lines)
        self.assertIn('frontend: 3 frontend ids: 0 covered, 1 with a distinguishing control, 2 with no control '
                      + self.LINE_END.format(0, 0, 0, 0, 12), lines)

    def test_file_faults(self):
        for text, fault in (('[[control]\n', 'FRONTEND-TESTS.toml does not parse: '),
                            ('frontend = 1\n', 'FRONTEND-TESTS.toml: unknown key frontend'),
                            ('control = 1\n', 'FRONTEND-TESTS.toml: control is not an array of tables'),
                            ('not_distinguishable = 1\n',
                             'FRONTEND-TESTS.toml: not_distinguishable is not an array of tables'),
                            ('family = 1\n', 'FRONTEND-TESTS.toml: family is not an array of tables')):
            faults = self.package(text).report()['frontend']['faults']
            self.assertEqual(len(faults), 1, faults)
            self.assertTrue(faults[0].startswith(fault), faults)

    def test_the_entry_must_be_frontend_only(self):
        # kompile's exit, from evidence.json, is the property: an accepted text, or none recorded, faults
        for code, fault in ((0, 'FRONTEND-TESTS.toml: kk:t91-one-point: kompile accepted its text (evidence.json, '
                                'exit 0); it is no frontend entry'),
                            (None, "FRONTEND-TESTS.toml: kk:t91-one-point: evidence.json records no kompile exit; "
                                   "a frontend entry needs kompile's rejection of its text")):
            report = self.package(frontend((self.FIRST, self.TEST)), exit_code=code).report()
            self.assertEqual(report['frontend']['faults'], [fault])
            self.assertTrue(check.readings_fail(report, check.ratchet(report, None)))

    def test_an_evidence_row_records_an_uncovered_evidence_mutant(self):
        row = {'mutant': 't91-refused-evidence', 'kompile_exit': 113, 'test': self.TEST, 'argument': 'kompile refuses it'}
        p = self.package(frontend(row, form='evidence'))
        report = p.report()
        self.assertEqual(report['frontend']['faults'], [])
        self.assertEqual(report['frontend']['ids'], [])
        self.assertEqual(report['frontend']['evidence'], ['t91-refused-evidence'])
        self.assertEqual(report['evidence_mutants']['t91-refused-evidence'],
                         {'entry': 'kk:t91-one-point', 'killed': False, 'status': 'uncovered', 'frontend': True,
                          'kompile_exit': 113, 'test': self.TEST, 'why': check.NO_KRS_KILL})
        seen = check.ratchet(report, {'strict': False})
        self.assertIn('evidence mutant t91-refused-evidence: uncovered and not in the baseline', seen['faults'])
        self.assertIn('frontend: 0 frontend ids: 0 covered, 0 with a distinguishing control, 0 with no control '
                      + self.LINE_END.format(0, 0, 0, 1, 0), check.readings_lines(report, seen))

    def test_evidence_row_faults(self):
        good = {'mutant': 't91-refused-evidence', 'kompile_exit': 113, 'test': self.TEST, 'argument': 'x'}
        p = self.package(frontend(
            dict(good, kompile_exit=0),
            dict(good, mutant='t99-refused-evidence'),
            dict(good, mutant='t91-refused'),
            dict(good, mutant='t91-kore-evidence'),
            dict(good, kompile_exit=1),
            dict(good, kompile_exit=1), form='evidence'), mutations=mutation('t91-kore-evidence', 'x'))
        e = 'FRONTEND-TESTS.toml [[evidence]]'
        self.assertEqual(p.report()['frontend']['faults'], [
            f'{e} 1: kompile_exit is no nonzero integer',
            f'{e} 2: t99-refused-evidence is no evidence mutant of one entry (<tNNN>-<what>-evidence)',
            f'{e} 3: t91-refused is no evidence mutant of one entry (<tNNN>-<what>-evidence)',
            f'{e} 4: t91-kore-evidence is a mutant of native/MUTATIONS.toml, an edit of kore.k',
            f'{e} 6: another row names t91-refused-evidence',
            'FRONTEND-TESTS.toml: kk:t91-one-point: an [[evidence]] row states kompile exit 1, evidence.json records 113'])

    def test_a_record_of_a_frontend_id_is_a_fault(self):
        p = self.package(frontend((self.FIRST, self.TEST)), unmutated=record(self.SECOND))
        report = p.report()
        self.assertEqual(report['unmutated'], {'records': [], 'faults': [
            f'UNMUTATED.toml [[unmutated]] 1: {self.SECOND} is a frontend id (FRONTEND-TESTS.toml): kore.k does '
            'not speak to its point, FRONTEND-TESTS.toml names it']})
        self.assertEqual({r['id']: r['status'] for r in report['ids']}[self.SECOND], f'uncovered({check.NO_KRS_CASE})')
        self.assertTrue(check.readings_fail(report, check.ratchet(report, None)))

    def test_ratchet(self):
        held = Ratchet.baseline(None, ''.join(
            f'"{i}" = {{ status = "uncovered", waits_on = "FRONTCOV" }}\n' for i in (self.FIRST, self.SECOND, self.THIRD)))
        p = self.package(frontend((self.FIRST, self.TEST)) + self.family(), baseline=held)
        _, seen = p.verdict()
        # uncovered to distinguishing-control is a stale row, never a fault, for a family and a
        # reading that is a member as for any reading
        for i in (self.FIRST, self.SECOND, self.THIRD):
            self.assertIn(f'{i}: uncovered, distinguishing-control now', seen['stale'])
        self.assertFalse([f for f in seen['faults'] if f.startswith('kk:t91')], seen['faults'])
        p.main(['--readings-baseline'])
        reading = check.load_baseline(p.root)['reading']
        for i in (self.FIRST, self.SECOND, self.THIRD):
            self.assertEqual(reading[i], {'status': 'distinguishing-control'})
        # no member id is a reading id the baseline holds
        self.assertNotIn(self.THIRD_A, reading)
        self.assertEqual([f for f in p.verdict()[1]['faults'] if f.startswith('kk:t91')], [])
        # a dropped control is uncovered now: a fault, for the family whose member it controlled too
        p.write(check.FRONTEND_FILE, frontend((self.FIRST, self.TEST)) + self.family(b=False))
        _, seen = p.verdict()
        self.assertIn(f'{self.THIRD}: distinguishing-control in the baseline, uncovered now', seen['faults'])
        p.write(check.FRONTEND_FILE, frontend((self.SECOND, self.TEST)))
        _, seen = p.verdict()
        self.assertIn(f'{self.FIRST}: distinguishing-control in the baseline, uncovered now', seen['faults'])

    def test_a_baseline_not_distinguishable_is_held_like_any_class(self):
        # not-distinguishable is no status since FRONTCOV-4: a baseline that holds it is stale where
        # a control is found, and uncovered now is a fault
        held = Ratchet.baseline(None, ''.join(
            f'"{i}" = {{ status = "{s}" }}\n' for i, s in ((self.FIRST, 'not-distinguishable'),
                                                          (self.SECOND, 'not-distinguishable'),
                                                          (self.THIRD, 'uncovered'))))
        _, seen = self.package(frontend((self.FIRST, self.TEST)), baseline=held).verdict()
        self.assertIn(f'{self.FIRST}: not-distinguishable, distinguishing-control now', seen['stale'])
        self.assertIn(f'{self.SECOND}: not-distinguishable in the baseline, uncovered now', seen['faults'])
        self.assertFalse([f for f in seen['faults'] if f.startswith(self.FIRST)], seen['faults'])

    def test_a_covered_id_that_becomes_a_control_is_a_fault(self):
        held = Ratchet.baseline(None, ''.join(
            f'"{i}" = {{ status = "covered-by-krs-case" }}\n' for i in (self.FIRST, self.SECOND, self.THIRD)))
        p = self.package(frontend((self.FIRST, self.TEST)) + self.family(), baseline=held)
        _, seen = p.verdict()
        for i in (self.FIRST, self.SECOND, self.THIRD):
            self.assertIn(f'{i}: covered-by-krs-case in the baseline, distinguishing-control now', seen['faults'])


if __name__ == '__main__':
    unittest.main()
