#!/usr/bin/env python3
"""Tests of check.py's readings report (MUTCHECK, MUTCHECK-2, PREMCHECK):
python3 tools/test_check_readings.py.

Each test writes a package of TOML files only: texts/<id>/entry.toml (an entry's id, readings and
default), native/READINGS.toml, native/controls/<c>/end.toml (blocks and the hypotheses they name),
native/MUTATIONS.toml (a mutant's id and misunderstanding), native/kink.lock (its verdict),
native/DEFAULTS.toml (the choice rules' citations), native/READINGS-BASELINE.toml (the ratchet) and
a registry (open-points.toml). No file here holds KORE or K text: a block's end is a placeholder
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


def row(name, entry, default=None, point=None, status='decided', policy=None):
    out = f'[[parameter]]\nname = "{name}"\nentry = "{entry}"\nstatus = "{status}"\n'
    out += f'default = "{default}"\n' if default else ''
    out += f'policy = "{policy}"\n' if policy else ''
    return out + (f'point = "{point}"\n' if point else '')


# the registry of the fixtures: ONE, SEVERAL's two points and POLICY, as their [default]s say
REGISTRY = (row('one-meaning', 'kk:t91-one-point', 'first')
            + row('left-meaning', 'kk:t92-several-points', 'left-own', point='left')
            + row('right-meaning', 'kk:t92-several-points', 'rest', point='right')
            + row('pick-meaning', 'kk:t93-policy', policy='least-candidate'))
KILL_ALTERNATIVES = (mutation('t91-second-taken', 'x') + mutation('t91-third-taken', 'x'),
                     verdict('t91-second-taken') + verdict('t91-third-taken'))


class Package:
    def __init__(self, entries, readings='', controls=None, mutations='', lock='', defaults=None,
                 registry=REGISTRY, baseline=None):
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
        self.assertEqual(rows['kk:t93-policy#low']['status'], 'uncovered(no-mutant)')


class Premcheck(unittest.TestCase):
    """native/DEFAULTS.toml's rows against the registry and the entries."""

    def faults(self, defaults, entries=(ONE, SEVERAL, POLICY), registry=REGISTRY):
        report = Package(list(entries), defaults=defaults, registry=registry).report()
        return report['premcheck']['faults'], report

    def test_agreeing_row(self):
        faults, report = self.faults(cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'))
        self.assertEqual(faults, [])
        self.assertEqual(report['premcheck']['cites'], {'kk:t91-one-point#first': ['KORE-NATIVE.choice']})
        self.assertEqual(report['premcheck']['decided_without_row'], ['left-meaning', 'right-meaning'])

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
        self.assertEqual(report['premcheck']['decided_without_row'], ['left-meaning', 'one-meaning', 'right-meaning'])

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
        self.assertEqual(report['counts'], {'covered-by-default': 0, 'covered-by-mutant': 0, 'uncovered': 3})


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
        self.assertEqual(report['counts'], {'covered-by-default': 1, 'covered-by-mutant': 2, 'uncovered': 3})
        self.assertEqual(len(report['ids']), 6)
        self.assertEqual(report['ratchet']['stale'], ['no baseline: native/READINGS-BASELINE.toml'])
        lines = check.readings_lines(report, report['ratchet'])
        self.assertTrue(lines[0].startswith('readings: 6 reading ids, 1 covered-by-default, '
                                            '2 covered-by-mutant, 3 uncovered; 0 evidence mutants'), lines[0])


if __name__ == '__main__':
    unittest.main()
