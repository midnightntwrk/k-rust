#!/usr/bin/env python3
"""Tests of check.py's structural rules on [ruling.kore.default_end] (SCHEMA.md 2.3, "The
default-mode end"; a8's ruling (D)): python3 tools/test_check_default_end.py.

check.py checks structure only. Where a decided entry (one with a [default] or [[default]]) has an
open [ruling.kore].end and no default_end, it reports the entry as pending (default_end_absent);
and of a default_end it checks which reading or picks it claims to restate: each parameter of its
readings is the [default] of the entry or of one it rests on, with that default's reading, one of
its policy's picks, or the policy's own name (k-rust-a8, 2026-11-30). That default_end equals the end of the reading it restates is compared by
native/tools/expect.ts through the binding (DEFAULT_END_RESTATES), never here; that the reading
it restates states that end, [reading.kore.end], is checked here (reading_end_faults), and so is the
form of a reading's own default-mode end, [reading.kore.default_end] (ReadingDefaultEnd). The entries
are built as dicts, the tables an entry.toml parses to, and the end forms used are refused and open,
which name entries, so that no test here holds KORE or K text. Only ReadingDefaultEnd reads files: a
scratch package holding the entry.toml of another entry with a [default] (TOML, no KORE) and an empty
start.kore, whose presence alone an open end at a text needs."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't95-decided'
SETTLED = 't96-settled'
INDEX = {OWN: 'unsettled', SETTLED: 'settled'}
READINGS = ['smaller', 'larger']


def default(**fields):
    out = {'parameter': 'two-numbers', 'decided_by': 'KCore', 'reason': 'KCore\'s reason.'}
    out.update(fields)
    return out


SINGLE = default(reading='smaller')
POLICY = default(policy='least-candidate', picks=['smaller', 'larger'])
SEVERAL = [default(reading='smaller', point='first'),
           default(parameter='other-numbers', reading='larger', point='second')]


def entry(end=None, default_end=None, dflt=None):
    """A decided text entry of one open point, its own: its strict end, default_end and default."""
    kore = {}
    if end is not None:
        kore['end'] = end
    if default_end is not None:
        kore['default_end'] = default_end
    out = {'id': OWN, 'kind': 'text', 'rests_on': [f'kk:{SETTLED}'],
           'text': {'files': [f'{OWN}.kore'], 'kompile': 'not-run'},
           'ruling': {'status': 'unsettled', 'kore': kore},
           'reading': [{'name': n} for n in READINGS]}
    if dflt is not None:
        out['default'] = dflt
    return out


OPEN = {'open': f'kk:{OWN}'}


def under(**readings):
    """A default_end of the refused form under the readings named."""
    return {'refused': f'kk:{SETTLED}', 'readings': readings}


class Absent(unittest.TestCase):
    def test_decided_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=SINGLE)))

    def test_several_points_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=SEVERAL)))

    def test_a_policy_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=POLICY)))

    def test_decided_with_a_default_end(self):
        self.assertFalse(check.default_end_absent(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE)))

    def test_not_decided(self):
        self.assertFalse(check.default_end_absent(entry(OPEN)))

    def test_decided_with_an_exact_end(self):
        # where the strict end is exact it is the default-mode end too, and is not repeated
        self.assertFalse(check.default_end_absent(entry({'refused': f'kk:{SETTLED}'}, dflt=SINGLE)))

    def test_decided_with_no_end(self):
        # a text with no run states no end, and so no default-mode end
        self.assertFalse(check.default_end_absent(entry(dflt=SINGLE)))

    def test_no_ruling_kore(self):
        e = entry(dflt=SINGLE)
        del e['ruling']['kore']
        self.assertFalse(check.default_end_absent(e))


class Restates(unittest.TestCase):
    """Which reading or picks a default_end claims to restate (default_end_faults)."""

    def faults(self, default_end, dflt):
        return check.default_end_faults(entry(OPEN, default_end, dflt), '/nonexistent/texts/' + OWN, INDEX)

    def test_the_default_reading(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'smaller'}), SINGLE), [])

    def test_another_reading_than_the_default(self):
        faults = self.faults(under(**{'two-numbers': 'larger'}), SINGLE)
        self.assertTrue(any("where the default of kk:t95-decided is 'smaller'" in f for f in faults), faults)

    def test_a_pick_of_the_policy(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'larger'}), POLICY), [])

    def test_no_pick_of_the_policy(self):
        faults = self.faults(under(**{'two-numbers': 'rest'}), POLICY)
        self.assertTrue(any('a pick of' in f for f in faults), faults)

    def test_a_parameter_of_no_default(self):
        faults = self.faults(under(**{'no-such-parameter': 'smaller'}), SINGLE)
        self.assertTrue(any('is the [default] parameter of no entry' in f for f in faults), faults)

    def test_no_reading_for_the_decided_id(self):
        faults = self.faults({'refused': f'kk:{SETTLED}', 'readings': {}}, SINGLE)
        self.assertTrue(any('non-empty table' in f for f in faults), faults)
        self.assertTrue(any('names no reading for kk:t95-decided' in f for f in faults), faults)

    def test_one_point_of_several(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'smaller'}), SEVERAL), [])

    def test_beside_an_exact_end(self):
        e = entry({'refused': f'kk:{SETTLED}'}, under(**{'two-numbers': 'smaller'}), SINGLE)
        faults = check.default_end_faults(e, '/nonexistent/texts/' + OWN, INDEX)
        self.assertTrue(any('beside an open ruling.kore.end only' in f for f in faults), faults)


class PolicyName(unittest.TestCase):
    """A policy's own name in default_end's readings (k-rust-a8, 2026-11-30): the registry decided
    the policy, not one pick, so the end under it is the decided default's, whichever pick each
    instance takes. Admitted at its own parameter only; no one reading's end restates it."""

    def faults(self, default_end, dflt):
        return check.default_end_faults(entry(OPEN, default_end, dflt), '/nonexistent/texts/' + OWN, INDEX)

    def test_the_policy_name_at_its_parameter(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'least-candidate'}), POLICY), [])

    def test_another_name_at_the_policy(self):
        faults = self.faults(under(**{'two-numbers': 'rest'}), POLICY)
        self.assertTrue(any("a pick of ['smaller', 'larger'] or its policy 'least-candidate'" in f
                            for f in faults), faults)

    def test_a_policy_name_at_a_default_of_one_reading(self):
        faults = self.faults(under(**{'two-numbers': 'least-candidate'}), SINGLE)
        self.assertTrue(any("where the default of kk:t95-decided is 'smaller'" in f and 'policy' not in f
                            for f in faults), faults)

    def test_the_registry_admits_the_policy_name(self):
        e = entry(OPEN, under(**{'two-numbers': 'least-candidate'}), POLICY)
        row = {'name': 'two-numbers', 'entry': f'kk:{OWN}', 'policy': 'least-candidate',
               'picks': ['smaller', 'larger'], 'status': 'decided'}
        self.assertEqual(check.default_end_registry_faults(e, [row]), [])
        faults = check.default_end_registry_faults(entry(OPEN, under(**{'two-numbers': 'rest'}), POLICY), [row])
        self.assertTrue(any("picks are ['smaller', 'larger'] and its policy 'least-candidate'" in f
                            for f in faults), faults)

    def test_the_registry_refuses_a_policy_name_at_a_row_of_one_default(self):
        e = entry(OPEN, under(**{'two-numbers': 'least-candidate'}), SINGLE)
        row = {'name': 'two-numbers', 'entry': f'kk:{OWN}', 'default': 'smaller', 'policy': 'least-candidate',
               'status': 'decided'}
        faults = check.default_end_registry_faults(e, [row])
        self.assertTrue(any("where the registry's default is 'smaller'" in f and 'policy' not in f
                            for f in faults), faults)

    def test_the_policy_name_restates_no_reading(self):
        e = entry(OPEN, under(**{'two-numbers': 'least-candidate'}), POLICY)
        self.assertEqual(check.restated_readings(e), [])
        self.assertEqual(check.reading_end_faults(e, '/nonexistent/texts/' + OWN, INDEX), [])
        # a pick still restates its reading
        self.assertEqual(check.restated_readings(entry(OPEN, under(**{'two-numbers': 'larger'}), POLICY)),
                         ['larger'])


# The default-mode refused case (SCHEMA.md 2.3, the refused row's last case; k-rust-a8's ruling,
# KDRULESITE): an entry whose decided default leaves the request with no end the same in every
# model, its interpretations' classes ending apart, is refused naming that entry, which is unsettled.
# UNSTATED is such an entry, its own strict end open, its default-mode end refused naming itself
# under its default; OTHER is an unsettled entry with no default (its entry.toml is read from the
# package and is absent here, so it has none).
OTHER = 't97-undecided'
INDEX_OTHER = dict(INDEX, **{OTHER: 'unsettled'})
UNSTATED = entry(OPEN, {'refused': f'kk:{OWN}', 'readings': {'two-numbers': 'smaller'}}, SINGLE)


class RefusedByDefault(unittest.TestCase):
    """Whether a default-mode refused end may name an unsettled entry (end_form_faults, refuse_at):
    exactly an id of the open strict end whose entry has a default the end is read under."""

    def faults(self, e, index=INDEX):
        return check.default_end_faults(e, '/nonexistent/texts/' + OWN, index)

    def test_the_fixture_names_its_own_decided_entry(self):
        # the case: unsettled, in the open end, its default read; no self-naming fault either
        self.assertEqual(self.faults(UNSTATED), [])

    def test_the_rule_runs_on_default_end(self):
        # the settledness rule of refused is applied to default_end: an unsettled entry that is no
        # id of the open end is refused as at the strict end
        e = entry(OPEN, {'refused': f'kk:{OTHER}', 'readings': {'two-numbers': 'smaller'}}, SINGLE)
        faults = self.faults(e, INDEX_OTHER)
        self.assertTrue(any(f'kk:{OTHER} is not settled, nor an id of ruling.kore.end' in f
                            for f in faults), faults)

    def test_an_id_of_the_open_end_with_no_default(self):
        e = entry({'open': [f'kk:{OWN}', f'kk:{OTHER}']},
                  {'refused': f'kk:{OTHER}', 'readings': {'two-numbers': 'smaller'}}, SINGLE)
        e['rests_on'].append(f'kk:{OTHER}')
        faults = self.faults(e, INDEX_OTHER)
        self.assertTrue(any(f'kk:{OTHER} is not settled' in f for f in faults), faults)

    def test_a_decided_entry_outside_the_open_end(self):
        # the entry decides a default, but the strict end is open on another id only: its point
        # parts no end here, so the default-mode end may not be refused naming it
        e = entry({'open': f'kk:{OTHER}'},
                  {'refused': f'kk:{OWN}', 'readings': {'two-numbers': 'smaller'}}, SINGLE)
        e['rests_on'].append(f'kk:{OTHER}')
        faults = self.faults(e, INDEX_OTHER)
        self.assertTrue(any(f'kk:{OWN} is not settled' in f for f in faults), faults)

    def test_the_fixture_needs_its_default_decided_by_the_registry(self):
        # the registry half: the parameter the end is read under is a decided registry row
        faults = check.default_end_registry_faults(UNSTATED, [])
        self.assertTrue(any('the registry decides no parameter two-numbers' in f for f in faults), faults)
        row = {'name': 'two-numbers', 'entry': f'kk:{OWN}', 'default': 'smaller', 'status': 'decided'}
        self.assertEqual(check.default_end_registry_faults(UNSTATED, [row]), [])

    def test_never_at_the_strict_end(self):
        e = entry({'refused': f'kk:{OWN}'}, dflt=SINGLE)
        faults = check.end_faults(e, '/nonexistent/texts/' + OWN, INDEX)
        self.assertEqual(faults, [f'ruling.kore.end.refused: kk:{OWN} is not settled'])


REFUSED = {'refused': f'kk:{SETTLED}'}


def with_reading_ends(e, **ends):
    """The entry with [reading.kore.end] set on the readings named: name = end table."""
    for r in e['reading']:
        if r['name'] in ends:
            r['kore'] = {'end': ends[r['name']]}
    return e


class ReadingEnd(unittest.TestCase):
    """[reading.kore.end] (SCHEMA.md 2.3, "The end under a reading"; reading_end_faults)."""

    def faults(self, e):
        return check.reading_end_faults(e, '/nonexistent/texts/' + OWN, INDEX)

    def test_restated_reading_with_an_end(self):
        e = with_reading_ends(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE), smaller=REFUSED)
        self.assertEqual(self.faults(e), [])

    def test_restated_reading_without_an_end(self):
        # expect.ts's DEFAULT_END_RESTATES would answer unchecked: a fault
        faults = self.faults(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE))
        self.assertTrue(any('reading smaller, which ruling.kore.default_end restates, has no '
                            '[reading.kore.end]' in f for f in faults), faults)

    def test_only_the_restated_reading_is_required(self):
        e = with_reading_ends(entry(OPEN, under(**{'two-numbers': 'larger'}), POLICY), larger=REFUSED)
        self.assertEqual(self.faults(e), [])

    def test_the_policy_pick_without_an_end(self):
        e = with_reading_ends(entry(OPEN, under(**{'two-numbers': 'larger'}), POLICY), smaller=REFUSED)
        faults = self.faults(e)
        self.assertTrue(any('reading larger, which' in f for f in faults), faults)

    def test_no_own_default_requires_none(self):
        # a case's default_end under the defaults of entries it rests on restates no reading of its own
        self.assertEqual(self.faults(entry(OPEN, under(**{'two-numbers': 'smaller'}))), [])

    def test_under_several_readings_requires_none(self):
        e = entry(OPEN, under(**{'two-numbers': 'smaller', 'other-numbers': 'larger'}), SINGLE)
        self.assertEqual(check.restated_readings(e), [])
        self.assertEqual(self.faults(e), [])

    def test_no_default_end_requires_none(self):
        self.assertEqual(self.faults(entry(OPEN, dflt=SINGLE)), [])

    def test_kore_holds_end_alone(self):
        e = entry(OPEN, dflt=SINGLE)
        e['reading'][0]['kore'] = {'end': REFUSED, 'statement': 'x'}
        self.assertTrue(any('a table holding end alone' in f for f in self.faults(e)))
        e['reading'][0]['kore'] = REFUSED
        self.assertTrue(any('a table holding end alone' in f for f in self.faults(e)))

    def test_beside_an_exact_strict_end(self):
        e = with_reading_ends(entry(REFUSED, dflt=SINGLE), smaller=REFUSED)
        self.assertTrue(any('beside an open ruling.kore.end that names the entry only' in f
                            for f in self.faults(e)))

    def test_beside_no_strict_end(self):
        e = with_reading_ends(entry(dflt=SINGLE), smaller=REFUSED)
        self.assertTrue(any('beside an open ruling.kore.end' in f for f in self.faults(e)))

    def test_open_on_the_entry_itself(self):
        # the reading fixes the entry's own point, so its end is not open on it
        e = with_reading_ends(entry(OPEN, dflt=SINGLE), smaller=OPEN)
        self.assertTrue(any('is not an id of ruling.kore.end other than the entry' in f
                            for f in self.faults(e)))

    def test_one_end_key(self):
        e = with_reading_ends(entry(OPEN, dflt=SINGLE), smaller={'refused': f'kk:{SETTLED}', 'open': f'kk:{OWN}'})
        self.assertTrue(any('has exactly one of' in f for f in self.faults(e)))

    def test_refused_names_a_settled_entry(self):
        e = with_reading_ends(entry(OPEN, dflt=SINGLE), smaller={'refused': f'kk:{OWN}'})
        self.assertTrue(any('is not settled' in f for f in self.faults(e)))

    def test_a_reading_key(self):
        self.assertIn('kore', check.READING_KEYS)


# [reading.kore.default_end] (SCHEMA.md 2.3, "The default-mode end under a reading"; k-rust-a8's
# ruling, 2026-11-30): the entry-level rule one level down. OWN's strict end is open on itself and on
# DECIDED, an unsettled entry with a [default] of its own (parameter other-count, reading one), whose
# entry.toml is written to a scratch package, so that defaults_of_id reads it as it reads any other.
DECIDED = 't98-decided-other'
INDEX_DECIDED = dict(INDEX, **{DECIDED: 'unsettled'})
DECIDED_TOML = '''id = "t98-decided-other"
kind = "text"

[[reading]]
name = "one"

[[reading]]
name = "several"

[default]
parameter = "other-count"
reading = "one"
decided_by = "KCore"
reason = "KCore's reason."
'''
OPEN_BOTH = {'open': [f'kk:{OWN}', f'kk:{DECIDED}']}
OPEN_DECIDED = {'open': f'kk:{DECIDED}'}


def under_both():
    """An entry-level default_end under OWN's default and DECIDED's."""
    return under(**{'two-numbers': 'smaller', 'other-count': 'one'})


def with_reading_kore(e, name, kore):
    for r in e['reading']:
        if r['name'] == name:
            r['kore'] = kore
    return e


class ReadingDefaultEnd(unittest.TestCase):
    """[reading.kore.default_end] (reading_default_end_faults, inside reading_end_faults)."""

    @classmethod
    def setUpClass(cls):
        import tempfile
        cls.tmp = tempfile.TemporaryDirectory()
        os.makedirs(os.path.join(cls.tmp.name, 'texts', DECIDED))
        os.makedirs(os.path.join(cls.tmp.name, 'texts', OWN))
        with open(os.path.join(cls.tmp.name, 'texts', DECIDED, 'entry.toml'), 'w') as f:
            f.write(DECIDED_TOML)
        cls.directory = os.path.join(cls.tmp.name, 'texts', OWN)
        # an open end of a text needs its start beside it; only the file's presence is read, so it
        # is left empty and holds no KORE
        open(os.path.join(cls.directory, check.START), 'w').close()

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def entry(self, kore):
        e = entry(OPEN_BOTH, under_both(), SINGLE)
        e['rests_on'].append(f'kk:{DECIDED}')
        return with_reading_kore(e, 'smaller', kore)

    def faults(self, e):
        return check.reading_end_faults(e, self.directory, INDEX_DECIDED)

    def test_under_the_open_ids_default(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'one'})})
        self.assertEqual(self.faults(e), [])

    def test_carrying_none_is_no_fault(self):
        self.assertEqual(self.faults(self.entry({'end': OPEN_DECIDED})), [])

    def test_beside_an_exact_reading_end(self):
        e = self.entry({'end': REFUSED, 'default_end': under(**{'other-count': 'one'})})
        self.assertTrue(any('beside an open [reading.kore.end] only' in f for f in self.faults(e)),
                        self.faults(e))

    def test_the_entrys_own_default_is_no_parameter(self):
        # the reading fixes the entry's own point
        e = self.entry({'end': OPEN_DECIDED,
                        'default_end': under(**{'two-numbers': 'smaller', 'other-count': 'one'})})
        faults = self.faults(e)
        self.assertTrue(any("two-numbers is the entry's own default" in f for f in faults), faults)

    def test_another_reading_than_the_open_ids_default(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'several'})})
        faults = self.faults(e)
        self.assertTrue(any(f"where the default of kk:{DECIDED} is 'one'" in f for f in faults), faults)

    def test_no_reading_for_the_open_decided_id(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'no-such-parameter': 'x'})})
        faults = self.faults(e)
        self.assertTrue(any('is the [default] parameter of no entry' in f for f in faults), faults)
        self.assertTrue(any(f'names no reading for kk:{DECIDED}, which reading[0].kore.end names' in f
                            for f in faults), faults)

    def test_no_readings_table(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': dict(REFUSED)})
        self.assertTrue(any('non-empty table' in f for f in self.faults(e)))

    def test_an_open_end_on_a_decided_id(self):
        # as at the entry level: an open default-mode end names only ids whose entry has no default
        e = self.entry({'end': OPEN_DECIDED,
                        'default_end': {'open': f'kk:{DECIDED}', 'readings': {'other-count': 'one'}}})
        faults = self.faults(e)
        self.assertTrue(any('is not an id of reading[0].kore.end whose entry decides no default' in f
                            for f in faults), faults)

    def test_refused_naming_the_decided_id(self):
        # the default-mode refused case one level down: an id of the reading's open end with a default
        e = self.entry({'end': OPEN_DECIDED,
                        'default_end': {'refused': f'kk:{DECIDED}', 'readings': {'other-count': 'one'}}})
        self.assertEqual(self.faults(e), [])

    def test_kore_holds_end_and_default_end_only(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'one'}), 'statement': 'x'})
        self.assertTrue(any('a table holding end alone, or end and default_end' in f for f in self.faults(e)))
        e = self.entry({'default_end': under(**{'other-count': 'one'})})
        self.assertTrue(any('a table holding end alone, or end and default_end' in f for f in self.faults(e)))

    def test_the_registry_reads_it(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'several'})})
        rows = [{'name': 'two-numbers', 'entry': f'kk:{OWN}', 'default': 'smaller', 'status': 'decided'},
                {'name': 'other-count', 'entry': f'kk:{DECIDED}', 'default': 'one', 'status': 'decided'}]
        faults = check.default_end_registry_faults(e, rows)
        self.assertEqual(faults, ["reading smaller.kore.default_end.readings: other-count = 'several', "
                                  "where the registry's default is 'one'"])
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'one'})})
        self.assertEqual(check.default_end_registry_faults(e, rows), [])

    def test_the_entry_level_check_is_unchanged(self):
        e = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'one'})})
        self.assertEqual(check.default_end_faults(e, self.directory, INDEX_DECIDED), [])

    def test_it_moves_the_ruling_hash(self):
        a = self.entry({'end': OPEN_DECIDED, 'default_end': under(**{'other-count': 'one'})})
        b = self.entry({'end': OPEN_DECIDED})
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))
        self.assertEqual(check.answer_hash(a), check.answer_hash(b))


class RulingHash(unittest.TestCase):
    """[reading.kore.end] is inside the ruling hash, as the whole [[reading]] is; [default] is not."""

    def test_the_reading_end_moves_the_ruling_hash(self):
        a = with_reading_ends(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE), smaller=REFUSED)
        b = with_reading_ends(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE),
                              smaller={'refused': f'kk:{OWN}'})
        c = entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE)
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(c))

    def test_the_reading_end_leaves_the_answer_hash(self):
        a = with_reading_ends(entry(OPEN, dflt=SINGLE), smaller=REFUSED)
        self.assertEqual(check.answer_hash(a), check.answer_hash(entry(OPEN, dflt=SINGLE)))

    def test_the_default_leaves_the_ruling_hash(self):
        a = with_reading_ends(entry(OPEN, dflt=SINGLE), smaller=REFUSED)
        b = with_reading_ends(entry(OPEN, dflt=POLICY), smaller=REFUSED)
        self.assertEqual(check.ruling_hash(a), check.ruling_hash(b))


if __name__ == '__main__':
    unittest.main()
