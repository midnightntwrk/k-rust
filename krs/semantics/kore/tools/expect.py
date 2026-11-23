#!/usr/bin/env python3
"""Write each case's kink case document, cases/<id>/case.toml, from the case's ruling.

  expect.py [--check] [cases/<id> ...]      (relative to the package directory, or absolute;
                                            default: every case under cases/)

A case document is what FLOW.toml's `[[program]] cases` reads: the case's program, its kore.pgm
(`[inputs] PGM`, start sort Pgm), and `[expect] ends`, the ends of kore.k's run that the
catalogue's ruling admits, as K patterns over kore.k's configuration (kink-flow README,
"Expectations of a K flow"). kink-flow's `coverage` then judges kore.k's end against the ruling:
met, unmet (kore.k disagrees with a ruling) or inconclusive.

What a pattern states. A run of kore.k on a case ends at <k> done(Fs) </k>, Fs the final
configurations of the case's object definition (kore.k's header). The ruling of a case is a set of
final configurations: a settled case's `finals`, and at an unsettled case each reading's. Each is
taken from evidence.json's `ruling_canonical`, the ruling in the canonical text of tools/korek.py,
which tools/case.py writes from entry.toml and which changes no word of it; an evidence.json whose
`inputs.answer` is not the present answer hash of entry.toml (check.answer_hash) is stale, and the
case is refused here. Each canonical term is written as the Term of kore.k's syntax that denotes it,
by the case's symbols.json, the encoder's numbering of symbols and sorts:
  name(args)            ap(N, args ; .Ts), N the symbol's number
  an integer, a Bool    iv(I), bv(B)
  #token("t",SortX)     tk(N, "t"), N the sort's number
  inj{A,B}(v)           ij(A, B, v), by the sorts' numbers
  SortX{...}, SortX[...] co(Kind, N, elements), the collection's kind and sort's number, with
                        kv(K, V) and el(X) elements
kore.k writes a collection value and the list Fs in one order, that of its `cmp`, without repetition
(kore.k's header and its "a total order on values" section): a map's entries by key, a set's
elements by value, Fs by value; a list keeps its order. The canonical text orders a map's or set's
elements by their texts, so the elements and the finals are put in kore.k's order here (`order`,
the order kore.k states). The pattern of a set of finals is then the one term <k> done(F1 ; ... ;
.Ts) </k>, matched exactly.

  settled    `ends` is the ruling's pattern;
  unsettled  `ends` lists one pattern per reading (readings of equal finals give one pattern): the
             expectation is met when kore.k's end is some reading's, whichever. A refusal of
             kore.k whose reason names the open point of an unsettled entry the case rests on
             (tools/korek.py, REFUSALS) says that the text leaves that point open, which is what
             the ruling says, so `ends` also lists <k> refused(W) </k> for each such reason W.
A reading whose answer is prose has no finals in the ruling, so no list of ends states what it
admits; a case with one has no `[expect]` (a list without it would call a run at that reading
unmet). Its document names the readings a pattern states, each with finals and each prose reading
PATTERNS.toml writes as one (its note `<case id>, reading <name>: ...`, for example c11's any-member,
b(N) with N a variable), and the readings none states, whose answer is no one end (`rest`: a final
configuration per interpretation); `query` asks the patterns (README.md, "The kink corpus").

--check   writes nothing: exit 1 when some case's document is not the one this script writes.
"""
import json
import os
import re
import sys
import tomllib

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(PACKAGE, 'tools'))
from check import answer_hash, index_of, refusal_reasons  # noqa: E402

DOCUMENT = 'case.toml'
PATTERNS = 'PATTERNS.toml'
NOTE = re.compile(r'(c\d\d+-[a-z0-9-]+), reading ([^:\s]+):')
HEADER = """\
# The kink case document of this case (FLOW.toml, `[[program]] cases`), written by tools/expect.py
# from entry.toml's ruling (evidence.json's ruling_canonical) and symbols.json. Do not edit: rerun
# `python3 tools/expect.py` after case.py.
"""


# ------------------------------------------------------------------ the canonical text

def tokens(text):
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith('#token(', i):
            j = i + len('#token(')
            if text[j] != '"':
                raise ValueError(f'canonical text: a #token without a string at {text[i:i + 40]!r}')
            k = j + 1
            while text[k] != '"':
                k += 2 if text[k] == '\\' else 1
            s = json.loads(text[j:k + 1])
            if text[k + 1] != ',':
                raise ValueError(f'canonical text: #token without its sort at {text[i:i + 40]!r}')
            e = text.index(')', k + 2)
            out.append(('token', s, text[k + 2:e]))
            i = e + 1
        elif text.startswith('|->', i):
            out.append(('|->',))
            i += 3
        elif c in '(){}[],':
            out.append((c,))
            i += 1
        else:
            j = i
            while j < n and (text[j].isalnum() or text[j] in "'-_"):
                j += 1
            if j == i:
                raise ValueError(f'canonical text: cannot read at {text[i:i + 40]!r}')
            out.append(('word', text[i:j]))
            i = j
    return out


class Reader:
    """A canonical term as a kore.k Term: ('iv', I), ('bv', B), ('tk', S, X), ('ap', F, args),
    ('ij', A, B, T), ('co', kind, S, elements), ('kv', K, V), ('el', X)."""

    def __init__(self, text, syms):
        self.toks, self.i = tokens(text), 0
        self.symbols, self.sorts = syms['symbols'], syms['sorts']
        self.colls = syms.get('collections') or {}

    def next(self):
        if self.i >= len(self.toks):
            raise ValueError('canonical text: unexpected end')
        self.i += 1
        return self.toks[self.i - 1]

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def expect(self, t):
        got = self.next()
        if got != (t,):
            raise ValueError(f'canonical text: expected {t}, got {got}')

    def sort(self, name):
        if name not in self.sorts:
            raise ValueError(f'canonical text: the sort {name} has no number in symbols.json')
        return self.sorts[name]

    def args(self, close):
        out = []
        if self.peek() == (close,):
            self.next()
            return out
        while True:
            out.append(self.term())
            t = self.next()
            if t == (close,):
                return out
            if t != (',',):
                raise ValueError(f'canonical text: expected , or {close}, got {t}')

    def term(self):
        t = self.next()
        if t[0] == 'token':
            return ('tk', self.sort(t[2]), t[1])
        if t[0] != 'word':
            raise ValueError(f'canonical text: a term cannot start with {t}')
        w = t[1]
        if w.lstrip('-').isdigit():
            return ('iv', int(w))
        if w in ('true', 'false'):
            return ('bv', w == 'true')
        if w == 'inj':
            self.expect('{')
            a = self.next()
            self.expect(',')
            b = self.next()
            self.expect('}')
            self.expect('(')
            (v,) = self.args(')')
            return ('ij', self.sort(a[1]), self.sort(b[1]), v)
        if w in self.colls and self.peek() in (('{',), ('[',)):
            kind = self.colls[w]['kind']
            close = '}' if self.next() == ('{',) else ']'
            elems = []
            if self.peek() == (close,):
                self.next()
            else:
                while True:
                    k = self.term()
                    if kind == 'map':
                        self.expect('|->')
                        elems.append(('kv', k, self.term()))
                    else:
                        elems.append(('el', k))
                    s = self.next()
                    if s == (close,):
                        break
                    if s != (',',):
                        raise ValueError(f'canonical text: expected , or {close}, got {s}')
            if kind != 'list':
                elems = order(elems, key=lambda e: e[1])
            return ('co', kind, self.sort(w), elems)
        if w not in self.symbols:
            raise ValueError(f'canonical text: the symbol {w} has no number in symbols.json')
        self.expect('(')
        return ('ap', self.symbols[w], self.args(')'))

    def whole(self):
        v = self.term()
        if self.peek() is not None:
            raise ValueError(f'canonical text: trailing {self.toks[self.i:][:5]}')
        return v


# ------------------------------------------------------------------ kore.k's order of values

TAG = {'iv': 0, 'bv': 1, 'ap': 2, 'ij': 3, 'co': 4, 'tk': 5}


def sign(a, b):
    return (a > b) - (a < b)


def cmp(t, u):
    """The order kore.k states on values (kore.k, "a total order on values")."""
    if t[0] != u[0] or t[0] not in ('iv', 'bv', 'tk', 'ap', 'ij', 'co', 'kv', 'el'):
        return sign(TAG.get(t[0], 6), TAG.get(u[0], 6))
    if t[0] in ('iv', 'bv'):
        return sign(int(t[1]), int(u[1]))
    if t[0] == 'tk':
        return sign(t[1], u[1]) or sign(t[2], u[2])
    if t[0] == 'ap':
        return sign(t[1], u[1]) or cmp_list(t[2], u[2])
    if t[0] == 'ij':
        return sign(t[1], u[1]) or sign(t[2], u[2]) or cmp(t[3], u[3])
    if t[0] == 'co':
        return sign(t[2], u[2]) or cmp_list(t[3], u[3])
    if t[0] == 'kv':
        return cmp(t[1], u[1]) or cmp(t[2], u[2])
    return cmp(t[1], u[1])


def cmp_list(ts, us):
    for t, u in zip(ts, us):
        c = cmp(t, u)
        if c:
            return c
    return sign(len(ts), len(us))


def order(xs, key=lambda x: x):
    """xs in kore.k's order, without two of one key."""
    out = []
    for x in xs:
        at = len(out)
        for i, y in enumerate(out):
            c = cmp(key(x), key(y))
            if c == 0:
                raise ValueError('canonical text: two elements of one key in a collection value')
            if c < 0:
                at = i
                break
        out.insert(at, x)
    return out


# ------------------------------------------------------------------ kore.k's text of a Term

def k_string(s):
    out = []
    for ch in s:
        o = ord(ch)
        if ch == '"' or ch == '\\':
            out.append('\\' + ch)
        elif 0x20 <= o < 0x7f:
            out.append(ch)
        elif o < 0x100:
            out.append(f'\\x{o:02x}')
        elif o < 0x10000:
            out.append(f'\\u{o:04x}')
        else:
            out.append(f'\\U{o:08x}')
    return '"' + ''.join(out) + '"'


def ts_text(ts):
    return ' ; '.join([text(t) for t in ts] + ['.Ts'])


def text(t):
    tag = t[0]
    if tag == 'iv':
        return f'iv({t[1]})'
    if tag == 'bv':
        return f'bv({"true" if t[1] else "false"})'
    if tag == 'tk':
        return f'tk({t[1]}, {k_string(t[2])})'
    if tag == 'ap':
        return f'ap({t[1]}, {ts_text(t[2])})'
    if tag == 'ij':
        return f'ij({t[1]}, {t[2]}, {text(t[3])})'
    if tag == 'co':
        return f'co({t[1]}, {t[2]}, {ts_text(t[3])})'
    if tag == 'kv':
        return f'kv({text(t[1])}, {text(t[2])})'
    return f'el({text(t[1])})'


def pattern(finals, syms):
    """The pattern of kore.k's end at a set of finals (canonical texts)."""
    terms = []
    for f in finals:
        t = Reader(f, syms).whole()
        if not any(cmp(t, u) == 0 for u in terms):
            terms.append(t)
    return f'<k> done({ts_text(order(terms))}) </k>'


# ------------------------------------------------------------------ the document

def wrap(text, width=100):
    """text as comment lines of at most `width` characters."""
    out, line = [], '#'
    for w in text.split():
        if len(line) + 1 + len(w) > width and line != '#':
            out.append(line)
            line = '#'
        line += ' ' + w
    return out + [line]


def toml_string(s):
    return json.dumps(s, ensure_ascii=False)


def patterned():
    """{(case id, reading)} of the readings PATTERNS.toml states, by each pattern's note."""
    path = os.path.join(PACKAGE, PATTERNS)
    if not os.path.exists(path):
        return set()
    out = set()
    for p in tomllib.load(open(path, 'rb')).get('pattern', []):
        m = NOTE.match(p.get('note') or '')
        if not m:
            raise ValueError(f'{PATTERNS}: pattern {p.get("id")!r}: its note does not start `<case id>, reading <name>:`')
        out.add((m.group(1), m.group(2)))
    return out


def listed(ns):
    return ns[0] if len(ns) == 1 else ', '.join(ns[:-1]) + ' and ' + ns[-1]


def document(directory, index=None):
    """The text of the case's document, or raises ValueError naming why the case has none.
    `index` is check.index_of's status of every entry (computed here when not given)."""
    entry = tomllib.load(open(os.path.join(directory, 'entry.toml'), 'rb'))
    ev = json.load(open(os.path.join(directory, 'evidence.json')))
    if (ev.get('inputs') or {}).get('answer') != answer_hash(entry):
        raise ValueError("evidence.json is stale (its inputs.answer is not entry.toml's answer hash): run case.py")
    syms = json.load(open(os.path.join(directory, 'symbols.json')))
    canon = ev.get('ruling_canonical') or {}
    status = entry['ruling']['status']
    lines = [HEADER, 'start_sort = "Pgm"', '', '[inputs]', 'PGM = { "$file" = "kore.pgm" }', '']
    if status == 'settled':
        lines += ['# The ruling is settled: kore.k\'s end is done(Fs), Fs its finals.',
                  '[expect]', f'ends = [{toml_string(pattern(canon["settled"], syms))}]']
    else:
        readings = [r['name'] for r in entry.get('reading', [])]
        prose = [n for n in readings if n not in (canon.get('readings') or {})]
        if prose:
            cid = os.path.basename(os.path.normpath(directory))
            stated = patterned()
            some = [n for n in readings if n not in prose or (cid, n) in stated]
            none = [n for n in prose if (cid, n) not in stated]
            one = len(prose) == 1
            text = ('The ruling is unsettled, and the answer' + ('' if one else 's') + ' of the reading' + ('' if one else 's')
                    + ' ' + listed(prose) + (' is' if one else ' are') + ' prose: no list of ends states every end the ruling'
                    ' admits, so the case states no expectation.')
            if some:
                text += (' A pattern of ' + PATTERNS + ' states ' + ('the reading ' if len(some) == 1 else 'each of the readings ')
                         + listed(some) + ', which `kink-flow query` asks.')
            if none:
                text += (' No pattern states ' + listed(none) + (', whose answer is' if len(none) == 1 else ', whose answers are')
                         + ' no one end.')
            lines += wrap(text)
        else:
            pats, names = [], {}
            for n in readings:
                p = pattern(canon['readings'][n], syms)
                if p not in names:
                    pats.append(p)
                    names[p] = []
                names[p].append(n)
            refusals = refusal_reasons(entry, index_of(PACKAGE) if index is None else index)
            lines += ['# The ruling is unsettled: kore.k\'s end is done(Fs), Fs the finals of one of its readings,',
                      '# whichever (' + '; '.join(f'pattern {i + 1}: {", ".join(names[p])}' for i, p in enumerate(pats)) + ')'
                      + ('.' if not refusals else ',')]
            if refusals:
                lines += ['# or its refusal, by a reason that names the open point of an entry the case rests on ('
                          + '; '.join(f'pattern {len(pats) + i + 1}: {w}' for i, w in enumerate(refusals)) + ').']
            lines += ['[expect]', 'ends = [']
            lines += [f'  {toml_string(p)},' for p in pats]
            lines += [f'  {toml_string(f"<k> refused({w}) </k>")},' for w in refusals]
            lines += [']']
    return '\n'.join(lines) + '\n'


def main(args):
    check = '--check' in args
    names = [a for a in args if a != '--check']
    if not names:
        names = sorted(os.path.join('cases', d) for d in os.listdir(os.path.join(PACKAGE, 'cases'))
                       if os.path.isfile(os.path.join(PACKAGE, 'cases', d, 'kore.pgm')))
    bad = 0
    index = index_of(PACKAGE)
    for name in names:
        directory = name if os.path.isabs(name) else os.path.join(PACKAGE, name)
        cid = os.path.basename(os.path.normpath(directory))
        out = os.path.join(directory, DOCUMENT)
        try:
            doc = document(directory, index)
        except (ValueError, KeyError, OSError) as err:
            print(f'{cid}: no document: {err}')
            bad += 1
            continue
        old = open(out).read() if os.path.exists(out) else None
        if check:
            if old != doc:
                print(f'{cid}: {DOCUMENT} is not current: run tools/expect.py')
                bad += 1
        elif old != doc:
            with open(out, 'w') as f:
                f.write(doc)
            print(f'{cid}: wrote {DOCUMENT}')
    if check and not bad:
        print(f'{len(names)} case documents current')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
