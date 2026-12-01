#!/usr/bin/env python3
"""Tests of check.py's two nomodel rules of k-rust-a8 (2026-11-29; SCHEMA.md 2.4, "A reading's
value" and "A reading alias"): python3 -I tools/test_check_nomodel.py.

(a) A reading's `value` may be nomodel: under the reading the text has no model, so the reading
gives no finals and its end is no model (kk:t764-array-sort's maps). A value outside the closed set
stays a fault.
(b) A case alias may state, in place of its finals, [reading.kore.end] nomodel naming its target's
entry, unsettled as it is: a nomodel end names the entry whose ruling yields the no model, and
under the target's reading the case's text has none. It names no other entry, the case's own
included, and a strict end still names a settled entry only.

The entries are built as dicts, the tables an entry.toml parses to, in the shape of
cases/c1343-array-value-identity: a case resting on two unsettled texts, its strict end open on both
and not on the case, its readings aliases of one target's readings. check.load is patched to give
them (as test_check_case_alias.py does). The finals are opaque placeholder texts; no test here holds
KORE or K text."""
import copy
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

TARGET = 't90-target'
OTHER = 't91-other'
CASE = 'c90-aliasing'
FINAL = 'final-one'
BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]


def head(eid, kind):
    files = ['def.k', 'pgm'] if kind == 'case' else [eid + '.k']
    return {'id': eid, 'kind': kind, 'subject': 'A hand-built entry.',
            'text': {'files': files, 'kompile': 'accepts'}}


def reading(name, value=None):
    out = {'name': name, 'statement': 'A statement.', 'answer': 'An answer.',
           'consequence': 'A consequence.'}
    if value is not None:
        out['value'] = value
    return out


def text_entry(eid, first='some', second='some'):
    """An unsettled text entry of two readings, first and second, of the values given."""
    return dict(head(eid, 'text'),
                ruling={'status': 'unsettled', 'basis': copy.deepcopy(BASIS),
                        'reason': 'The sentence quoted leaves the point open.'},
                reading=[reading('first', first), reading('second', second)])


def case_entry(first_alias, end=None):
    """The case: its readings alias the target's first and second; `first_alias` holds the first
    alias's keys beside name and same_as; `end` is its strict [ruling.kore].end."""
    end = {'open': [f'kk:{TARGET}', f'kk:{OTHER}']} if end is None else end
    return dict(head(CASE, 'case'),
                rests_on=[f'kk:{TARGET}', f'kk:{OTHER}'],
                ruling={'status': 'unsettled', 'interpreter': 'passes', 'basis': copy.deepcopy(BASIS),
                        'reason': f"The readings are kk:{TARGET}'s, by alias (same_as).",
                        'kore': {'statement': f'The end turns on kk:{TARGET} and kk:{OTHER}.',
                                 'basis': copy.deepcopy(BASIS), 'end': end}},
                reading=[dict({'name': 'blocks', 'same_as': f'kk:{TARGET}#first'}, **first_alias),
                         {'name': 'passes', 'same_as': f'kk:{TARGET}#second', 'finals': [FINAL]}])


def nomodel(eid):
    return {'kore': {'end': {'nomodel': [f'kk:{eid}']}}}


class Package:
    """A package of hand-built entries, their placeholder files and evidence.json; check.load is
    patched to give each entry's dict."""

    def __init__(self, root):
        self.root = root
        self.entries = {}

    def load(self, directory):
        e = self.entries.get(os.path.basename(directory))
        if e is None or os.path.dirname(directory) != os.path.join(self.root, check.KIND_DIR[e['kind']]):
            return None, 'no entry.toml'
        return copy.deepcopy(e), None

    def entry(self, e):
        d = os.path.join(self.root, check.KIND_DIR[e['kind']], e['id'])
        os.makedirs(d)
        for n in e['text']['files']:
            with open(os.path.join(d, n), 'w') as f:
                f.write(f'placeholder {n} of {e["id"]}\n')
        self.entries[e['id']] = copy.deepcopy(e)
        inputs = {n: check.sha(os.path.join(d, n)) for n in e['text']['files']}
        inputs['answer'] = check.answer_hash(e)
        canon = {'readings': {r['name']: sorted(r['finals']) for r in e.get('reading', []) if 'finals' in r}}
        ev = {'inputs': inputs,
              'kompile': {'release': 'K', 'command': 'kompile', 'exit': 0, 'message': None},
              'ruling_canonical': canon, 'implementations': {}}
        with open(os.path.join(d, 'evidence.json'), 'w') as f:
            json.dump(ev, f)
        return d

    def check(self, d):
        ok, line, _, _ = check.check_entry(d, check.index_of(self.root), None)
        return ok, line


class Value(unittest.TestCase):
    """(a): nomodel is one of the closed set of a reading's value (value_form_faults)."""

    def faults(self, value):
        e = text_entry(TARGET, value, 'some')
        return check.value_form_faults(e, 0, e['reading'][0])

    def test_nomodel_is_a_value(self):
        self.assertIn('nomodel', check.READING_VALUES)
        self.assertEqual(self.faults('nomodel'), [])

    def test_an_unknown_value_is_refused(self):
        faults = self.faults('no-model')
        self.assertEqual(len(faults), 1, faults)
        self.assertIn("reading[0].value 'no-model' is not one of", faults[0])
        self.assertIn('nomodel', faults[0])


class AliasEnd(unittest.TestCase):
    """(b): a case alias's [reading.kore.end] nomodel names its target's entry, and no other."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.p = Package(tmp.name)
        patcher = mock.patch.object(check, 'load', side_effect=self.p.load)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.p.entry(text_entry(TARGET, 'nomodel', 'some'))
        self.p.entry(text_entry(OTHER))

    def passes(self, e):
        ok, line = self.p.check(self.p.entry(e))
        self.assertTrue(ok, line)

    def fails(self, e, text):
        ok, line = self.p.check(self.p.entry(e))
        self.assertFalse(ok, line)
        self.assertIn('FAIL schema: ', line)
        self.assertIn(text, line)

    def test_an_alias_naming_its_unsettled_target_entry_passes(self):
        self.passes(case_entry(nomodel(TARGET)))

    def test_an_alias_naming_its_own_case_is_refused(self):
        # the case is the entry the end is of, not the one whose ruling yields the no model
        self.fails(case_entry(nomodel(CASE)),
                   f"reading[0].kore.end.nomodel: kk:{CASE} is not the alias's target entry, kk:{TARGET}")

    def test_an_alias_naming_another_entry_is_refused(self):
        # unsettled, in rests_on and in the strict open set, but not the target's entry
        self.fails(case_entry(nomodel(OTHER)),
                   f"reading[0].kore.end.nomodel: kk:{OTHER} is not the alias's target entry, kk:{TARGET}")

    def test_an_alias_whose_end_is_no_model_holds_no_finals(self):
        self.fails(case_entry(dict(nomodel(TARGET), finals=[FINAL])),
                   'reading[0]: a case alias whose end is no model holds no finals (finals)')

    def test_an_alias_states_no_other_end(self):
        self.fails(case_entry({'kore': {'end': {'open': f'kk:{OTHER}'}}}),
                   "reading[0].kore: a case alias's kore holds end alone, whose one key is nomodel")

    def test_its_target_entry_is_in_the_strict_open_set(self):
        self.fails(case_entry(nomodel(TARGET), end={'open': f'kk:{OTHER}'}),
                   f'reading[0].kore.end stands beside an open ruling.kore.end that names the '
                   f"alias's target entry, kk:{TARGET}")

    def test_an_alias_at_a_text_entry_holds_no_end(self):
        e = dict(head('t92-text-alias', 'text'),
                 ruling={'status': 'unsettled', 'reason': 'r', 'basis': copy.deepcopy(BASIS)},
                 reading=[dict({'name': 'one', 'same_as': f'kk:{TARGET}#first'}, **nomodel(TARGET)),
                          {'name': 'two', 'same_as': f'kk:{TARGET}#second'}])
        self.fails(e, 'reading[0]: an alias holds name and same_as only, not kore')

    def test_a_strict_end_naming_an_unsettled_entry_is_still_refused(self):
        self.fails(case_entry({'finals': [FINAL]}, end={'nomodel': [f'kk:{CASE}']}),
                   f'ruling.kore.end.nomodel: kk:{CASE} is not settled')

    def test_an_ordinary_reading_end_keeps_the_settled_rule(self):
        # a reading that is no alias, at a text whose strict end is open on itself: its nomodel
        # still names a settled entry only
        e = text_entry(TARGET)
        e['ruling']['kore'] = {'end': {'open': f'kk:{TARGET}'}}
        e['reading'][0]['kore'] = {'end': {'nomodel': [f'kk:{TARGET}']}}
        faults = check.reading_end_faults(e, '/nonexistent/texts/' + TARGET, {TARGET: 'unsettled'})
        self.assertIn(f'reading[0].kore.end.nomodel: kk:{TARGET} is not settled', faults)


if __name__ == '__main__':
    unittest.main()
