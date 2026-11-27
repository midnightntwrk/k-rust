#!/usr/bin/env python3
"""Tests of check.py's pending registry rows (a8's ruling, 2026-11-27; SCHEMA.md section 5, cause 4):
python3 tools/test_check_pending.py.

A [default] whose parameter no row of kcore/open-points.toml names passes the registry rule where
krust's PENDING_ROWS lists the name, read as data from crates/k-rust-backend/registry-pending-rows.json
(or $KORE_IN_K_PENDING_ROWS); the run reports it on a line of its own and counts it. Once the row is
in the registry, the default is compared with it as usual, pending or not. A name that is neither a
registry row nor pending fails. The fixtures are TOML (entry.toml, kcore/open-points.toml) and JSON
(the pending rows) written to a temporary directory; no test here holds KORE or K text."""
import contextlib
import io
import json
import os
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't01-own'
OTHER = 't02-other'
WAITING = 'waiting-row'

ENTRY = """\
id = "{id}"
kind = "text"

[ruling]
status = "unsettled"

[[reading]]
name = "smaller"

[[reading]]
name = "larger"

[default]
parameter = "{parameter}"
reading = "smaller"
decided_by = "KCore"
reason = "KCore's reason."
"""

SEVERAL = """\
id = "t01-own"
kind = "text"

[ruling]
status = "unsettled"

[[reading]]
name = "smaller"

[[reading]]
name = "larger"

[[default]]
point = "first"
parameter = "waiting-row"
reading = "smaller"
decided_by = "KCore"
reason = "KCore's reason."

[[default]]
point = "second"
parameter = "decided-row"
reading = "larger"
decided_by = "KCore"
reason = "KCore's reason."
"""

DEFAULT_END = ENTRY + """
[ruling.kore.default_end]
refused = "kk:t02-other"

[ruling.kore.default_end.readings]
{parameter} = "smaller"
"""

ROW = """\
[[parameter]]
name = "{name}"
entry = "kk:{entry}"
status = "decided"
default = "{default}"
reason = "KCore's reason."
"""

POINT_ROW = ROW + 'point = "{point}"\n'


def pending_rows(*names):
    return [{'name': n, 'point': f'the open point of {n}'} for n in names]


class Files(unittest.TestCase):
    """A temporary directory for the fixtures, and both paths' variables pointed into it."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = self.tmp.name
        self.saved = {k: os.environ.get(k) for k in (check.OPEN_POINTS_ENV, check.PENDING_ROWS_ENV)}
        self.registry_path = os.path.join(self.dir, 'open-points.toml')
        self.pending_path = os.path.join(self.dir, 'registry-pending-rows.json')
        os.environ[check.OPEN_POINTS_ENV] = self.registry_path
        os.environ[check.PENDING_ROWS_ENV] = self.pending_path

    def tearDown(self):
        for k, v in self.saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        self.tmp.cleanup()

    def registry(self, *rows):
        with open(self.registry_path, 'w') as f:
            f.write('# KCore\'s registry, as fixture\n' + '\n'.join(rows))
        rows, fault = check.load_open_points(self.registry_path)
        self.assertIsNone(fault)
        return rows

    def pending(self, value):
        """The pending rows file, written from `value` (JSON) or as given (text), and as check reads it."""
        with open(self.pending_path, 'w') as f:
            f.write(value if isinstance(value, str) else json.dumps(value))
        return check.load_pending_rows(self.pending_path)

    def names(self, *names):
        loaded, fault = self.pending(pending_rows(*names))
        self.assertIsNone(fault)
        return set(loaded)


def entry(text=ENTRY, eid=OWN, parameter=WAITING):
    return tomllib.loads(text.format(id=eid, parameter=parameter))


class Registry(Files):
    def faults(self, e, rows, pending):
        return check.open_point_faults(e, rows, pending) + check.default_end_registry_faults(e, rows, pending)

    def test_pending_passes_and_is_reported(self):
        rows = self.registry(ROW.format(name='other-row', entry=OTHER, default='larger'))
        pending = self.names('first-pending', WAITING)
        self.assertEqual(self.faults(entry(), rows, pending), [])
        self.assertEqual(check.pending_parameters(entry(), rows, pending), [WAITING])

    def test_not_pending_fails(self):
        rows = self.registry(ROW.format(name='other-row', entry=OTHER, default='larger'))
        faults = self.faults(entry(), rows, self.names('first-pending'))
        self.assertEqual(faults, ['[default] stands where no registry parameter names this entry without '
                                  "a point; its parameter 'waiting-row' is not in the registry and not "
                                  "pending (krust's PENDING_ROWS)"])
        self.assertEqual(check.pending_parameters(entry(), rows, self.names('first-pending')), [])

    def test_row_present_with_another_default_fails_though_pending(self):
        rows = self.registry(ROW.format(name=WAITING, entry=OWN, default='larger'))
        pending = self.names(WAITING)
        self.assertEqual(self.faults(entry(), rows, pending),
                         ["default.reading is 'smaller' where the registry's default is 'larger'"])
        self.assertEqual(check.pending_parameters(entry(), rows, pending), [])

    def test_row_present_with_another_default_fails_once_not_pending(self):
        rows = self.registry(ROW.format(name=WAITING, entry=OWN, default='larger'))
        self.assertEqual(self.faults(entry(), rows, self.names()),
                         ["default.reading is 'smaller' where the registry's default is 'larger'"])

    def test_row_present_and_pending_with_the_same_default_passes_unreported(self):
        rows = self.registry(ROW.format(name=WAITING, entry=OWN, default='smaller'))
        pending = self.names(WAITING)
        self.assertEqual(self.faults(entry(), rows, pending), [])
        self.assertEqual(check.pending_parameters(entry(), rows, pending), [])

    def test_a_pending_name_that_is_a_row_of_another_entry_is_not_waiting(self):
        # the name is in the registry, so the entry's default is judged against the registry
        rows = self.registry(ROW.format(name=WAITING, entry=OTHER, default='smaller'))
        pending = self.names(WAITING)
        self.assertEqual(check.pending_parameters(entry(), rows, pending), [])
        self.assertEqual(self.faults(entry(), rows, pending),
                         ['[default] stands where no registry parameter names this entry without a point'])

    def test_absent_file_is_todays_behaviour(self):
        rows = self.registry(ROW.format(name='other-row', entry=OTHER, default='larger'))
        self.assertEqual(check.load_pending_rows(self.pending_path), (None, None))
        self.assertEqual(self.faults(entry(), rows, None),
                         ['[default] stands where no registry parameter names this entry without a point'])
        self.assertEqual(check.pending_parameters(entry(), rows, None), [])

    def test_malformed_file_fails(self):
        for value in ('[{"name": "waiting-row", "point": ', {'name': WAITING, 'point': 'a point'},
                      [{'name': WAITING}], [{'name': 1, 'point': 'a point'}], ['waiting-row'],
                      pending_rows(WAITING, WAITING)):
            with self.subTest(value=value):
                loaded, fault = self.pending(value)
                self.assertIsNone(loaded)
                self.assertIsNotNone(fault)

    def test_a_table_of_several_points_waits_on_its_pending_row(self):
        rows = self.registry(POINT_ROW.format(name='decided-row', entry=OWN, default='larger', point='second'))
        e = entry(SEVERAL)
        self.assertEqual(self.faults(e, rows, self.names(WAITING)), [])
        self.assertEqual(check.pending_parameters(e, rows, self.names(WAITING)), [WAITING])
        self.assertEqual(self.faults(e, rows, self.names()),
                         ["[[default]] table of point first stands where no registry parameter names this "
                          "entry with point = 'first'; its parameter 'waiting-row' is not in the registry "
                          "and not pending (krust's PENDING_ROWS)"])

    def test_default_end_reading_of_a_pending_parameter(self):
        rows = self.registry(ROW.format(name='other-row', entry=OTHER, default='larger'))
        e = entry(DEFAULT_END)
        self.assertEqual(self.faults(e, rows, self.names(WAITING)), [])
        self.assertEqual(check.default_end_registry_faults(e, rows, None),
                         ['default_end.readings: the registry decides no parameter waiting-row'])
        self.assertEqual(check.default_end_registry_faults(e, rows, self.names()),
                         ['default_end.readings: the registry decides no parameter waiting-row, which is '
                          "not in the registry and not pending (krust's PENDING_ROWS)"])


class Command(Files):
    """check.main over a package of one entry: the lines and the summary's count."""

    def setUp(self):
        super().setUp()
        self.package = os.path.join(self.dir, 'package')
        directory = os.path.join(self.package, check.KIND_DIR['text'], OWN)
        os.makedirs(directory)
        with open(os.path.join(directory, 'entry.toml'), 'w') as f:
            f.write(ENTRY.format(id=OWN, parameter=WAITING))
        self.registry()

    def run_main(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check.main(['--no-run'], package=self.package)
        return code, out.getvalue().splitlines()

    def test_pending_line_and_count(self):
        self.names(WAITING)
        _, lines = self.run_main()
        self.assertIn(f"{OWN}: pending registry row {WAITING} (krust's PENDING_ROWS)", lines)
        self.assertIn(f'; pending registry row at 1 (1 names pending at {self.pending_path})', lines[-1])

    def test_not_pending_counts_none(self):
        self.names('first-pending')
        _, lines = self.run_main()
        self.assertFalse([line for line in lines if 'pending registry row waiting-row' in line])
        self.assertIn('; pending registry row at 0 (1 names pending at', lines[-1])

    def test_absent_file_says_so(self):
        _, lines = self.run_main()
        self.assertIn(f'open points: no pending rows at {self.pending_path}; a [default] whose parameter '
                      f'no registry row names fails (set {check.PENDING_ROWS_ENV} to read another file)', lines)
        self.assertIn('; pending registry row at 0 (no pending rows read)', lines[-1])

    def judge(self, *names):
        """check_entry's line for the fixture entry, its schema taken as sound (the fixture writes the
        fields the registry cause reads, not a whole record), against an empty registry."""
        directory = os.path.join(self.package, check.KIND_DIR['text'], OWN)
        with mock.patch.object(check, 'schema_faults', return_value=[]):
            _, line, _, _ = check.check_entry(directory, {OWN: 'unsettled'}, None, [], None, self.names(*names))
        return line

    def test_check_entry_passes_the_registry_cause_where_pending(self):
        # past the registry cause, the entry has no evidence: the next cause in order
        self.assertTrue(self.judge(WAITING).startswith(f'{OWN}: FAIL stale: no evidence.json'))

    def test_check_entry_fails_the_registry_cause_where_not_pending(self):
        line = self.judge('first-pending')
        self.assertTrue(line.startswith(f'{OWN}: FAIL registry: '), line)
        self.assertIn('not in the registry and not pending', line)

    def test_malformed_file_fails_the_run(self):
        self.pending({'name': WAITING})
        code, lines = self.run_main()
        self.assertEqual(code, 1)
        self.assertTrue([line for line in lines if line.startswith(
            f'open points: FAIL registry: pending rows {self.pending_path} ')], lines)
        self.assertTrue(lines[-1].startswith('FAIL kore-in-k:'), lines[-1])


if __name__ == '__main__':
    unittest.main()
