"""check.py's equivalent class (native/EQUIVALENT.toml) and point-ticket rows (READINGS-BASELINE.toml):
counted apart, faulted where malformed, and kept by the baseline writer. Run: python3 -I
tools/test_check_equivalent.py. Reads no KORE or K: rows are built here as structured data."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def row(hid, point, default=False, mutants=()):
    return {'id': hid, 'point': point, 'default': default, 'mutants': list(mutants)}


IDS = [row('kk:t9-x#a', 't9-x'), row('kk:t9-x#b', 't9-x'), row('kk:t8-y#d', 't8-y', default=True),
       row('kk:t8-y#e', 't8-y'), row('kk:t7-z#f', 't7-z', mutants=['t7-f-taken']), row('kk:t7-z#g', 't7-z')]


class Equivalent(unittest.TestCase):
    def test_whole_point_recorded(self):
        rows = [{'reading': 'kk:t9-x#a', 'argument': 'w'}, {'reading': 'kk:t9-x#b', 'argument': 'w'},
                {'reading': 'kk:t8-y#e', 'argument': 'w'}]
        records, faults = check.equivalent_check(rows, IDS, {})
        self.assertEqual(faults, [])
        self.assertEqual(sorted(records), ['kk:t8-y#e', 'kk:t9-x#a', 'kk:t9-x#b'])

    def test_part_of_a_point_is_a_fault(self):
        records, faults = check.equivalent_check([{'reading': 'kk:t9-x#a', 'argument': 'w'}], IDS, {})
        self.assertEqual(records, {})
        self.assertEqual(len(faults), 1)
        self.assertIn('recorded in part', faults[0])

    def test_refusals(self):
        rows = [{'reading': 'kk:t8-y#d', 'argument': 'w'}, {'reading': 'kk:t7-z#f', 'argument': 'w'},
                {'reading': 'kk:t7-z#g', 'argument': 'w'}, {'reading': 'kk:t0-none#q', 'argument': 'w'},
                {'reading': 'kk:t9-x#a'}, {'reading': 'kk:t9-x#b', 'argument': 'w', 'extra': 'x'}]
        _, faults = check.equivalent_check(rows, IDS, {'kk:t7-z#g': 'point-ticket'})
        text = '\n'.join(faults)
        for part in ("point's default", 'taken by a mutant', 'is point-ticket', 'no reading id',
                     'argument is no non-empty string', 'unknown key extra'):
            self.assertIn(part, text)

    def test_catalogue_report(self):
        report = check.reading_coverage(PACKAGE)
        eq = report['equivalent']
        self.assertEqual(eq['faults'], [])
        # counted apart: in no class of `counts`, covered or uncovered
        self.assertNotIn(check.EQUIVALENT, report['counts'])
        self.assertEqual(sum(report['counts'].values()) + len(eq['ids']),
                         len(report['ids']) - len(report['frontend']['ids']))
        # t491's default takes the class from its point, recorded whole by its other reading
        self.assertIn('kk:t491-anywhere-production-value#is-value', eq['ids'])
        self.assertNotIn('kk:t491-anywhere-production-value#is-value', eq['records'])
        for h in eq['ids']:
            self.assertNotIn(h, report['point_ticket']['ids'])


class PointTicket(unittest.TestCase):
    GOOD = {'status': 'uncovered', 'waits_on': check.DEFAULTS_GAP, check.POINT_TICKET: ['KK-T'], 'reason': 'r'}

    def test_good_row_is_no_behind_row(self):
        base = {'reading': {'kk:t9-x#a': dict(self.GOOD)}}
        points, faults = check.point_rows(base)
        self.assertEqual(faults, [])
        self.assertEqual(points['kk:t9-x#a']['tickets'], ['KK-T'])
        behind, bfaults = check.behind_rows(base)
        self.assertEqual((behind, bfaults), ({}, []))

    def test_bad_rows(self):
        base = {'reading': {'kk:t9-x#a': dict(self.GOOD, waits_on='STRSLICE'),
                            'kk:t9-x#b': dict(self.GOOD, behind_ticket=['KK-U']),
                            'kk:t8-y#e': dict(self.GOOD, status='covered-by-mutant', point_ticket=[])}}
        points, faults = check.point_rows(base)
        self.assertEqual(points, {})
        text = '\n'.join(faults)
        for part in ('waits_on is not', 'behind_ticket beside point_ticket', 'status is not uncovered',
                     'no non-empty list'):
            self.assertIn(part, text)

    def test_catalogue_report_and_round_trip(self):
        report = check.reading_coverage(PACKAGE)
        pt = report['point_ticket']
        self.assertEqual(pt['faults'], [])
        # Since KDSTR4 kore.k answers no decided point by a ticket, so the catalogue may hold no
        # point-ticket row; the rows' form is pinned by the synthetic tests above.
        by_id = {r['id']: r for r in report['ids']}
        for h in pt['ids']:
            self.assertEqual(check.status_class(by_id[h]['status']), check.UNCOVERED)
            self.assertNotIn(check.BEHIND_TICKET, by_id[h])
        # the writer keeps each point-ticket row whole: what it writes reads back as the same rows
        import tomllib
        old = check.load_baseline(PACKAGE)
        written = tomllib.loads(check.baseline_text(report, old))
        self.assertEqual(check.point_rows(written)[0], check.point_rows(old)[0])

    def test_ratchet_holds_equivalent_by_hand(self):
        report = {'ids': [{'id': 'kk:t9-x#a', 'status': 'uncovered(no-mutant)', 'mutants': []},
                          {'id': 'kk:t9-x#b', 'status': check.EQUIVALENT, 'mutants': []}],
                  'evidence_mutants': {}}
        base = {'reading': {'kk:t9-x#a': {'status': check.EQUIVALENT},
                            'kk:t9-x#b': {'status': 'uncovered', 'waits_on': 'N'}}}
        faults = check.ratchet(report, base)['faults']
        self.assertEqual(len(faults), 2)


if __name__ == '__main__':
    unittest.main()
