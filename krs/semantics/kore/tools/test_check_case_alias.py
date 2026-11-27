#!/usr/bin/env python3
"""Tests of check.py's case alias (k-rust-a8, COVSPLIT ruling 1, 2026-11-28; SCHEMA.md 2.4, "A reading
alias"): python3 tools/test_check_case_alias.py.

An alias at a case holds `name`, `same_as` and its finals (`finals` or `finals_canonical`), and must
hold the finals: they are the final configurations of the case's program under the target's
reading, which the target, a reading of another text, does not state. ruling_canonical has them by
the alias's name, and each implementation's result is matched against them as against any reading's
finals. An alias at a text entry still holds name and same_as only.

The fixtures are test_check.py's hand-built package (its Package, HEAD and BASIS), whose finals are
the placeholder texts b(1) and c(0) of that file; no K or KORE is read or written here."""
import os
import sys
import tempfile
import tomllib
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
import test_check as tc  # noqa: E402

TARGET = 't90-target'
CASE = 'c90-aliasing'

TARGET_BODY = '''
[ruling]
status = "unsettled"
reason = "The sentence quoted does not say whether an empty result is an application."
''' + tc.BASIS + '''
[[reading]]
name = "applied"
statement = "An empty result is an application."
answer = "The rule applies and gives nothing."
consequence = "The configuration has no successor."

[[reading]]
name = "failed"
statement = "An empty result is a failure."
answer = "The next rule is tried."
consequence = "The configuration steps by the next rule."
'''


def alias(name, target, extra=''):
    return f'\n[[reading]]\nname = "{name}"\nsame_as = "kk:{TARGET}#{target}"\n{extra}'


def case_body(first='finals = ["b(1)"]\n', second='finals = ["b(1)", "c(0)"]\n', interpreter='blocks'):
    return ('''
[ruling]
status = "unsettled"
reason = "The readings are kk:t90-target's, by alias (same_as), with the finals each gives here."
interpreter = "''' + interpreter + '"\n' + tc.BASIS
            + alias('blocks', 'applied', first) + alias('passes', 'failed', second))


class CaseAlias(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.p = tc.Package(tmp.name)
        self.p.entry(TARGET, TARGET_BODY, kind='text')

    def check(self, d, live=None):
        return self.p.check(d, live)

    def passes(self, d, text, live=None):
        ok, line, _ = self.check(d, live)
        self.assertTrue(ok, line)
        self.assertIn(text, line)

    def fails(self, d, cause, text, live=None):
        ok, line, _ = self.check(d, live)
        self.assertFalse(ok, line)
        self.assertIn(f'FAIL {cause}: ', line)
        self.assertIn(text, line)

    def test_a_case_alias_with_its_finals_passes_and_matches_by_its_name(self):
        d = self.p.entry(CASE, case_body(), {'haskell': tc.finals(tc.B1, tc.C0), 'llvm': tc.finals(tc.B1)})
        self.passes(d, f'{CASE}: ok unsettled haskell:reading:passes kore.k:reading:blocks llvm:reading:blocks',
                    live=tc.finals(tc.B1))

    def test_its_finals_are_what_kore_k_is_held_to(self):
        d = self.p.entry(CASE, case_body(), {})
        self.fails(d, 'differs', 'is not the reading blocks, which interpreter names', live=tc.finals(tc.B1, tc.C0))

    def test_a_result_of_no_alias_finals_is_no_reading(self):
        d = self.p.entry(CASE, case_body(), {'haskell': tc.finals(tc.C0)})
        self.fails(d, 'differs', 'haskell=["c(0)"] is no reading and no disposition names haskell')

    def test_finals_canonical_stands_for_finals(self):
        d = self.p.entry(CASE, case_body(first='finals_canonical = ["b(1)"]\n'), {'haskell': tc.finals(tc.B1)},
                         canon={'readings': {'blocks': [tc.B1], 'passes': [tc.B1, tc.C0]}})
        self.passes(d, 'haskell:reading:blocks')

    def test_a_case_alias_needs_its_finals(self):
        d = self.p.entry(CASE, case_body(first=''), {})
        self.fails(d, 'schema', 'reading[0]: a case alias needs its finals (finals or finals_canonical)')

    def test_a_case_alias_holds_nothing_else(self):
        d = self.p.entry(CASE, case_body(first='finals = ["b(1)"]\nconsequence = "c"\n'), {})
        self.fails(d, 'schema', 'reading[0]: a case alias holds name, same_as and its finals '
                                '(finals or finals_canonical) only, not consequence')

    def test_its_finals_are_a_list_of_texts(self):
        d = self.p.entry(CASE, case_body(first='finals = "b(1)"\n'), {}, evidence=False)
        self.fails(d, 'schema', 'reading[0].finals is a list of texts')

    def test_its_canonical_text_is_recorded(self):
        d = self.p.entry(CASE, case_body(), {}, canon={'readings': {'blocks': [tc.B1]}})
        self.fails(d, 'stale', 'evidence.json has no canonical text of reading passes')

    def test_an_alias_at_a_text_entry_holds_no_finals(self):
        d = self.p.entry('t91-text-alias', ('''
[ruling]
status = "unsettled"
reason = "r"
''' + tc.BASIS + alias('one', 'applied', 'finals = ["b(1)"]\n') + alias('two', 'failed')), kind='text')
        self.fails(d, 'schema', 'reading[0]: an alias holds name and same_as only, not finals')

    def test_the_finals_are_inside_both_hashes(self):
        a = tomllib.loads(tc.HEAD.format(id=CASE, kind='case', rests='', files='"def.k", "pgm"') + case_body())
        b = tomllib.loads(tc.HEAD.format(id=CASE, kind='case', rests='', files='"def.k", "pgm"')
                          + case_body(second='finals = ["c(0)"]\n'))
        self.assertNotEqual(check.answer_hash(a), check.answer_hash(b))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))


if __name__ == '__main__':
    unittest.main()
