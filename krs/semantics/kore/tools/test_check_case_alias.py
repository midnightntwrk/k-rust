#!/usr/bin/env python3
"""Tests of check.py's case alias (k-rust-a8, COVSPLIT ruling 1, 2026-11-28; SCHEMA.md 2.4, "A reading
alias"): python3 -I tools/test_check_case_alias.py.

An alias at a case holds `name`, `same_as` and its finals (`finals` or `finals_canonical`), and must
hold the finals: they are the final configurations of the case's program under the target's
reading, which the target, a reading of another text, does not state. ruling_canonical has them by
the alias's name, and each implementation's result is matched against them as against any reading's
finals. The mark of a result that is an alias's finals names the target's full reading id, the
alias's name after via (`reading:kk:<id>#<reading>:via:<name>`). An alias at a text entry still
holds name and same_as only.

The entries are built here as dicts, the TOML tables an entry.toml would parse to, and check.load
is patched to give them (as test_check_implalt.py's CheckEntry does); evidence.json is written from
dicts too. The finals are opaque placeholder texts: the rules tested read their presence, their
types and the names they are recorded by, never what they spell. No test here holds KORE or K text."""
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
CASE = 'c90-aliasing'
ONE, TWO = 'final-one', 'final-two'
# the reading marks of the case's aliases: the target's reading id, the alias after via
BLOCKS = f'reading:kk:{TARGET}#applied:via:blocks'
PASSES = f'reading:kk:{TARGET}#failed:via:passes'
BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]


def files_of(eid, kind):
    return ['def.k', 'pgm'] if kind == 'case' else [eid + '.k']


def head(eid, kind):
    return {'id': eid, 'kind': kind, 'subject': 'A hand-built entry.',
            'text': {'files': files_of(eid, kind), 'kompile': 'accepts'}}


def target_entry():
    """The text entry whose two readings the case aliases."""
    return dict(head(TARGET, 'text'),
                ruling={'status': 'unsettled', 'basis': copy.deepcopy(BASIS),
                        'reason': 'The sentence quoted does not say whether an empty result is an application.'},
                reading=[{'name': 'applied', 'statement': 'An empty result is an application.',
                          'answer': 'The rule applies and gives nothing.',
                          'consequence': 'The configuration has no successor.'},
                         {'name': 'failed', 'statement': 'An empty result is a failure.',
                          'answer': 'The next rule is tried.',
                          'consequence': 'The configuration steps by the next rule.'}])


def alias(name, target, **extra):
    return dict({'name': name, 'same_as': f'kk:{TARGET}#{target}'}, **extra)


def case_entry(first=None, second=None, interpreter='blocks'):
    """The case whose readings blocks and passes are aliases of the target's applied and failed, with
    the finals `first` and `second` give them (a table of the alias's keys beside name and same_as)."""
    first = {'finals': [ONE]} if first is None else first
    second = {'finals': [ONE, TWO]} if second is None else second
    return dict(head(CASE, 'case'),
                ruling={'status': 'unsettled', 'interpreter': interpreter, 'basis': copy.deepcopy(BASIS),
                        'reason': "The readings are kk:t90-target's, by alias (same_as), with the finals "
                                  'each gives here.'},
                reading=[alias('blocks', 'applied', **first), alias('passes', 'failed', **second)])


def finals(*fs):
    return {'finals': sorted(fs)}


class Package:
    """A package directory of hand-built entries: each entry's directory holds its placeholder text
    files and evidence.json, and its entry.toml is the dict `check.load` is patched to give."""

    def __init__(self, root):
        self.root = root
        self.entries = {}

    def load(self, directory):
        e = self.entries.get(os.path.basename(directory))
        if e is None or os.path.dirname(directory) != os.path.join(self.root, check.KIND_DIR[e['kind']]):
            return None, 'no entry.toml'
        return copy.deepcopy(e), None

    def entry(self, e, implementations=None, evidence=True, canon=None):
        d = os.path.join(self.root, check.KIND_DIR[e['kind']], e['id'])
        os.makedirs(d)
        for n in e['text']['files']:
            with open(os.path.join(d, n), 'w') as f:
                f.write(f'placeholder {n} of {e["id"]}\n')
        self.entries[e['id']] = copy.deepcopy(e)
        if evidence:
            self.evidence(d, e, implementations or {}, canon)
        return d

    def evidence(self, d, e, implementations, canon=None):
        """evidence.json as tools/case.py is to write it: the present hashes, and each reading's finals
        as their own canonical text. Its kompile record names no kore.txt, so none is read."""
        inputs = {n: check.sha(os.path.join(d, n)) for n in e['text']['files']}
        inputs['answer'] = check.answer_hash(e)
        if canon is None:
            canon = {'readings': {r['name']: sorted(r['finals']) for r in e['reading'] if 'finals' in r}}
        ev = {'inputs': inputs,
              'kompile': {'release': 'K', 'command': 'kompile', 'exit': 0, 'message': None},
              'ruling_canonical': canon, 'implementations': implementations}
        with open(os.path.join(d, 'evidence.json'), 'w') as f:
            json.dump(ev, f)

    def check(self, d, live=None):
        ok, line, _, differing = check.check_entry(d, check.index_of(self.root), live)
        return ok, line, differing


class CaseAlias(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.p = Package(tmp.name)
        patcher = mock.patch.object(check, 'load', side_effect=self.p.load)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.p.entry(target_entry())

    def passes(self, d, text, live=None):
        ok, line, _ = self.p.check(d, live)
        self.assertTrue(ok, line)
        self.assertIn(text, line)

    def fails(self, d, cause, text, live=None):
        ok, line, _ = self.p.check(d, live)
        self.assertFalse(ok, line)
        self.assertIn(f'FAIL {cause}: ', line)
        self.assertIn(text, line)

    def test_a_case_alias_with_its_finals_passes_and_matches_by_its_name(self):
        d = self.p.entry(case_entry(), {'haskell': finals(ONE, TWO), 'llvm': finals(ONE)})
        self.passes(d, f'{CASE}: ok unsettled haskell:{PASSES} kore.k:{BLOCKS} llvm:{BLOCKS}', live=finals(ONE))

    def test_its_mark_names_the_target_reading_id_via_the_alias(self):
        # a reading is cited by its full id, so the mark names the target's, the alias after via; the
        # alias's own name is no reading mark of its own
        d = self.p.entry(case_entry(), {'haskell': finals(ONE, TWO)})
        ok, line, _ = self.p.check(d, live=finals(ONE))
        self.assertTrue(ok, line)
        marks = line.split()[3:]
        self.assertEqual(marks, [f'haskell:reading:kk:{TARGET}#failed:via:passes',
                                 f'kore.k:reading:kk:{TARGET}#applied:via:blocks'])
        self.assertNotIn('haskell:reading:passes', marks)

    def test_its_finals_are_what_kore_k_is_held_to(self):
        d = self.p.entry(case_entry(), {})
        self.fails(d, 'differs', 'is not the reading blocks, which interpreter names', live=finals(ONE, TWO))

    def test_a_result_of_no_alias_finals_is_no_reading(self):
        d = self.p.entry(case_entry(), {'haskell': finals(TWO)})
        self.fails(d, 'differs', f'haskell=["{TWO}"] is no reading and no disposition names haskell')

    def test_finals_canonical_stands_for_finals(self):
        d = self.p.entry(case_entry(first={'finals_canonical': [ONE]}), {'haskell': finals(ONE)},
                         canon={'readings': {'blocks': [ONE], 'passes': [ONE, TWO]}})
        self.passes(d, f'haskell:{BLOCKS}')

    def test_a_case_alias_needs_its_finals(self):
        d = self.p.entry(case_entry(first={}), {})
        self.fails(d, 'schema', 'reading[0]: a case alias needs its finals (finals or finals_canonical)')

    def test_a_case_alias_holds_nothing_else(self):
        d = self.p.entry(case_entry(first={'finals': [ONE], 'consequence': 'c'}), {})
        self.fails(d, 'schema', 'reading[0]: a case alias holds name, same_as and its finals '
                                '(finals or finals_canonical) only, not consequence')

    def test_its_finals_are_a_list_of_texts(self):
        d = self.p.entry(case_entry(first={'finals': ONE}), {}, evidence=False)
        self.fails(d, 'schema', 'reading[0].finals is a list of texts')

    def test_its_canonical_text_is_recorded(self):
        d = self.p.entry(case_entry(), {}, canon={'readings': {'blocks': [ONE]}})
        self.fails(d, 'stale', 'evidence.json has no canonical text of reading passes')

    def test_an_alias_at_a_text_entry_holds_no_finals(self):
        e = dict(head('t91-text-alias', 'text'),
                 ruling={'status': 'unsettled', 'reason': 'r', 'basis': copy.deepcopy(BASIS)},
                 reading=[alias('one', 'applied', finals=[ONE]), alias('two', 'failed')])
        d = self.p.entry(e)
        self.fails(d, 'schema', 'reading[0]: an alias holds name and same_as only, not finals')

    def test_the_finals_are_inside_both_hashes(self):
        a, b = case_entry(), case_entry(second={'finals': [TWO]})
        self.assertNotEqual(check.answer_hash(a), check.answer_hash(b))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))


if __name__ == '__main__':
    unittest.main()
