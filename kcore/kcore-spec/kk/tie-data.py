"""The data of kore.k's tie (test/TieKk*.lean and the other files kk-tie.toml names), from the text.

Usage (from anywhere; the library and `kcore` built first):
  python3 -I kk/tie-data.py --check     the generated blocks of the tie files against the text, and the rows'
                                        citations of the tie's theorems (--check-rows; exit 1 on drift or a
                                        failing citation)
  python3 -I kk/tie-data.py --check-rows
                                        the citations only, with no probe: every `KCore.TieKk*` theorem
                                        test/constructs/rows.toml names is declared, and every e6_tie item on
                                        the text cites an axiom at the row key's Location (rows_check)
  python3 -I kk/tie-data.py --write     rewrite the generated blocks
  python3 -I kk/tie-data.py --remap OLD.kore [--write]
                                        renumber the sentence indices written by hand in the tie files
                                        (outside the generated blocks) from the text OLD.kore to this one
  python3 -I kk/tie-data.py --remap-rows OLD.kore [--write]
                                        the same of test/constructs/rows.toml's e6_tie items on the text: the
                                        axiom N and the indices in the theorem's name (no probe; exit 1 when a
                                        cited sentence has no counterpart, each reported with its row)
  python3 -I kk/tie-data.py --dump FILE.json [--text KORE]
                                        write the probe's data (of KORE, by default the pinned text) as JSON;
                                        `--probe-json FILE.json` with --check, --write or --remap reads it
                                        instead of running the probe (the run takes about two minutes)

After a pin moves (a new examples/ref-kk/RefKk/definition.kore): --remap and --remap-rows with the
previous text, then --write; then test/constructs/e6map.py --check (its computed e6_tie must be the
remapped one), then the files' kernel runs (the test/X rows, kk-tie-atvalues), and test/kk-tie.toml's counts
(test/kk-tie.sh checks them against the files) and its `text_sha256`.

The text is examples/ref-kk/RefKk/definition.kore, the one the tie files read (test/kk-kompile.toml
records its SHA-256, and test/kk-tie.toml the same). Its data come from two runs of the Lean
definitions on it, each reading the text as `definition_of` does:
  - the probe of test/constructs/tiegen.py (`probe`, with `classify`): the class of each sentence of the
    user module KORE (the account of test/TieKk.lean), and per position of Γ's function items the
    sentence tiegen pairs with it and whether the two are one pattern up to `TiePair.sameB` or up to
    `TieAlpha.acEqB`, per rule its sentence, per no-junk sentence its form;
  - lines this script adds to that probe (X...): the lengths of the lists the files decide by ranges,
    the registry names the text does not declare, the equation heads, the hooked functionals' symbols.
Each datum is written into a block of a tie file between the lines
    -- kk/tie-data.py: BEGIN NAME
    -- kk/tie-data.py: END NAME
and nothing outside the blocks is written (but by --remap). The kernel decisions of each file check
every datum against the text: a wrong one fails the file, it does not weaken a theorem.

--remap: a sentence index written by hand outside the blocks (`U.axN`, a theorem named after its
sentence, `sentence N` in a comment) is mapped to the index of the sentence of this text with the same
text up to `Location`, `Source` and `UNIQUE'Unds'ID` attributes; an index of a sentence with no such
counterpart is reported and left as it is.
"""
import hashlib, importlib.util, json, os, re, subprocess, sys, tempfile, tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
KS = os.path.dirname(HERE)
TEXT = os.path.join(KS, 'examples', 'ref-kk', 'RefKk', 'definition.kore')
TEXT_REL = 'examples/ref-kk/RefKk/definition.kore'
MOD = 'KORE'
BEGIN = '-- kk/tie-data.py: BEGIN '
END = '-- kk/tie-data.py: END '
FILES = ['TieKk', 'TieKkFns', 'TieKkOwise', 'TieKkRules', 'TieKkW2', 'TieKkCons', 'TieKkNoJunk', 'TieKkSig',
         'TieKkDecls', 'TieKkAttrs', 'TotalsAgreeKk', 'TieKkRegistry', 'TieKkAtValues', 'TieKkRefuted',
         'TieKkCountEmpty']


def tiegen():
    spec = importlib.util.spec_from_file_location('tiegen', os.path.join(KS, 'test', 'constructs', 'tiegen.py'))
    tg = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tg)
    return tg


# Lines added to tiegen's probe, in the scope of its `#eval` (k, c, d, si, tsig, ks).
EXTRA = r'''
  let uax := k.axiomDecls.filter (·.module == "@MOD@")
  IO.println s!"X user {uax.length} {(uax.head?.map (·.index)).getD 0}"
  IO.println s!"X kernelSyms {ks.length}"
  IO.println s!"X sig {si.length} {tsig.length}"
  for it in si do
    IO.println s!"XS {tsig.any (·.pat == it.pat)}"
  IO.println s!"X decls {k.sortDecls.length} {k.symbolDecls.length}"
  for sd in k.symbolDecls do
    IO.println s!"XD {sd.params.isEmpty && !(symFindCD c sd.name).isSome}"
  IO.println s!"X sortParams {(k.sortDecls.filter fun sd => !sd.params.isEmpty).map (·.name)}"
  IO.println s!"X symParams {(k.symbolDecls.filter fun sd => !sd.params.isEmpty).map (·.name)}"
  IO.println s!"X names {c.symNames.length} {(AttrsAgree.symDecls k).length} {c.fns.length}"
  let ssv := (List.range nRegSorts).filter fun s =>
    !(k.sortDecls.any fun sd => sd.name == "Sort" ++ regSortNames.getD s "" && sd.params.isEmpty)
  let ksv := (hookSigs.map (·.name)).filter fun h =>
    !(k.symbolDecls.any fun sd => sd.name == regSymNames.getD h "" && sd.params.isEmpty)
  IO.println s!"X ss {ssv}"
  IO.println s!"X ks {ksv}"
  let hd : Kore.Pattern → Option String := fun p => match p with
    | .exist _ _ (.equals _ _ _ (.app h _ _)) => some h.ident.name
    | _ => none
  for ad in uax do
    let fk := (hd ad.ax.pattern).bind fun n => hookSigs.find? fun h => regSymNames.getD h.name "" == n
    let silent := match fk with | some h => totalSilentKeys.contains h.name | none => false
    IO.println s!"XE {ad.index}\t{(AttrsAgree.eqnHead ad.ax.pattern).getD ""}\t{silent}"
'''


def probe():
    """tiegen's probe and classes, with the X lines; data as a dict."""
    tg = tiegen()
    out = {}
    run0 = tg.run
    def run(cmd, **kw):
        r = run0(cmd, **kw)
        out['stdout'] = r.stdout
        return r
    tg.run = run
    tg.PROBE = tg.PROBE.replace('@READINGS@', EXTRA.replace('@MOD@', MOD) + '\n@READINGS@')
    text = open(TEXT).read()
    order = open(os.path.join(KS, 'examples', 'ref-kk', 'RefKk', 'FnHyp', 'Order.lean')).read()
    m = re.search(r'callOrder : List Nat := \[(.*?)\]', order, re.S)
    order_list = '[' + ', '.join(re.findall(r'\d+', m.group(1))) + ']'
    um0, ua = tg.user_axioms(text)
    head, sents = tg.probe('ref-kk', TEXT, um0, order_list)
    laws, open_laws = tg.nested(head['lawIx']), tg.nested(head['openLawIx'])
    law_set, open_set = {l[0] for l in laws}, {l[0] for l in open_laws}
    names_of = lambda k: set(re.findall(r'[^\s\[\],]+', head.get(k, '')))
    _, cls, _, _ = tg.classify('ref-kk', text, sents, law_set, open_set, {k['name'] for k in head['raw']},
                               (), names_of('totalParams'), names_of('noImplParams'), (), set(head.get('fq', {})))
    x = {'XS': [], 'XD': [], 'XE': []}
    for l in out['stdout'].split('\n'):
        if l.startswith('X '):
            k, _, v = l[2:].partition(' ')
            x[k] = v
        elif l.startswith('XS '):
            x['XS'].append(l[3:].strip() == 'true')
        elif l.startswith('XD '):
            x['XD'].append(l[3:].strip() == 'true')
        elif l.startswith('XE '):
            f = l[3:].split('\t')
            x['XE'].append((int(f[0]), f[1], f[2].strip() == 'true'))
    return dict(head=head, sents=sents, cls=cls, x=x, sha=hashlib.sha256(open(TEXT, 'rb').read()).hexdigest())


# ------------------------------------------------------------------------------------------------
# Writing Lean

def wrap(items, indent, width=104, first=0):
    """Items joined by ', ', wrapped at `width` columns, continuation lines indented by `indent`."""
    lines, cur, col = [], '', first
    for i, it in enumerate(items):
        piece = it + (', ' if i + 1 < len(items) else '')
        if cur and col + len(piece.rstrip()) > width:
            lines.append(cur.rstrip())
            cur, col = '', indent
        cur += piece
        col += len(piece)
    lines.append(cur.rstrip())
    return ('\n' + ' ' * indent).join(lines)


def nums(ns, indent, first=0):
    return '[' + wrap([str(n) for n in ns], indent, first=first + 1) + ']'


def axs(ns, indent, first=0):
    return '[' + wrap([f'U.ax{n}' for n in ns], indent, first=first + 1) + ']'


def starts(n, chunk, first=None):
    """The range starts covering 0..n: a first range of `first` (or `chunk`), then ranges of `chunk`."""
    out, a = [0], first or chunk
    while a < n:
        out.append(a)
        a += chunk
    return out


def range_block(name, lst, pred, ss, join, decide='decide +kernel', stmt=None, last_take=False):
    """One theorem per range of `lst` from each start of `ss` (`NAME_A : ((lst.drop A).take N).all
    pred = true`, the last `(lst.drop A).all pred = true`), and their join `JOIN`: a list of lines.
    `stmt(a, n)` overrides the statement (n None for the last range)."""
    ths, chain = [], []
    for i, a in enumerate(ss):
        n = ss[i + 1] - a if i + 1 < len(ss) else None
        st = stmt(a, n) if stmt else (f'((({lst}).drop {a}).take {n}).all {pred} = true' if n is not None
                                      else f'(({lst}).drop {a}).all {pred} = true')
        ths.append(f'theorem {name}_{a} : {st} := by {decide}')
    return ths, ss


def tie_chain(name, ss, comb='tieAll_range', wrap_whole=None, proj='{}'):
    """`comb (a := A) (n := N) NAME_A <| ... <| NAME_LAST`, one line per range."""
    lines = []
    for i, a in enumerate(ss):
        if i + 1 < len(ss):
            lines.append(f'    {comb} (a := {a}) (n := {ss[i + 1] - a}) {proj.format(f"{name}_{a}")} <|')
        else:
            lines.append(f'    {proj.format(f"{name}_{a}")}')
    return lines


def tie_classes():
    t = open(os.path.join(KS, 'KcoreSpec', 'TieDefs.lean')).read()
    m = re.search(r'def tieClasses : List \(String × TieDir\) :=\s*\[(.*?)\]\n', t, re.S)
    return re.findall(r'\("([^"]+)"', m.group(1))


# ------------------------------------------------------------------------------------------------
# The data

class Data:
    def __init__(self, d):
        self.d = d
        self.head, self.x = d['head'], d['x']
        self.cls = {int(k): v for k, v in d['cls'].items()}
        self.sents = {int(k): v for k, v in d['sents'].items()}
        self.n, self.first = map(int, self.x['user'].split())
        self.order = tie_classes()
        self.by = {c: sorted(i for i, k in self.cls.items() if k == c) for c in self.order}
        extra = set(self.cls.values()) - set(self.order)
        if extra:
            sys.exit(f'tie-data: classes outside tieClasses: {sorted(extra)}')
        self.heads = {i: (h, silent) for i, h, silent in self.x['XE']}
        w = self.head['fnW']
        self.fnW = [w[str(j)] if str(j) in w else w[j] for j in range(len(w))]

    def of(self, c):
        return self.by[c]


# ------------------------------------------------------------------------------------------------
# The blocks of each file: a dict NAME -> text (the lines between BEGIN NAME and END NAME)

# account_absent's sentences per kernel decision (TieKk's `absent` block): one decision over every
# sentence of kore.k's text peaks at 12.3 GiB of RSS, above the 12 GiB scope.
ABSENT_PART = 200


def blocks_TieKk(D):
    b = {}
    b['length'] = f'theorem userAxioms_length : U.all.length = {D.n} := by decide +kernel'
    rows = []
    for i, c in enumerate(D.order):
        ns = D.of(c)
        pre = '  [' if i == 0 else '   '
        end = '])]' if i + 1 == len(D.order) else ']),'
        body = '' if not ns else wrap([str(n) for n in ns], 6, first=len(pre) + len(c) + 6)
        rows.append(f'{pre}("{c}", [{body}{end}')
    b['classes'] = 'def classes : List (String × List Nat) :=\n' + '\n'.join(rows)
    b['indices'] = (f'/-- The sentences\' indices are {D.first} to {D.first + D.n - 1}. -/\n'
                    f'theorem indices_eq : U.all.map (·.index) = List.range\' {D.first} {D.n} := by decide +kernel')
    sizes = ', '.join(f'("{c}", {len(D.of(c))})' for c in D.order)
    b['sizes'] = ('theorem account_sizes : classes.map (fun cl => (cl.1, cl.2.length)) =\n'
                  f'    [{sizes}] := by\n  decide +kernel')
    nk = int(D.x['kernelSyms'])
    parts = max(1, -(-nk // 50))
    sub = lambda j: '(kernelSyms c)' if j == 0 else '(' * 1 + ''.join('(' for _ in range(j - 1)) + '(kernelSyms c)' + ').drop 50' * j
    lines = []
    names = []
    for j in range(parts):
        base = '(kernelSyms c)'
        for _ in range(j):
            base = f'({base}.drop 50)'
        nm = f'noIte{"₀₁₂₃₄₅₆₇₈₉"[j + 1] if j + 1 < 10 else j + 1}'
        names.append(nm)
        st = f'({base}.take 50).all plainName = true' if j + 1 < parts else f'{base}.all plainName = true'
        lines.append(f'theorem {nm} : {st} := by decide +kernel')
    comp = 'theorem noIte : (kernelSyms c).all plainName = true :=\n'
    expr = names[-1]
    for nm in reversed(names[:-1]):
        expr = f'(all_of_take_drop_heads _ _ 50 {nm}\n    {expr})'
    comp += '  ' + (expr[1:-1] if expr.startswith('(') else expr)
    b['noIte'] = '\n'.join(lines) + '\n' + comp
    ss = starts(D.n, ABSENT_PART)
    ths, _ = range_block('absent', 'U.all', 'absentOK', ss, None)
    ths = [t.replace('(((U.all).drop', '((U.all.drop').replace('((U.all).drop', '(U.all.drop') for t in ths]
    b['absent'] = ('\n'.join(ths) + '\n\n'
                   'theorem absent_all : U.all.all absentOK = true :=\n  tieAll_whole (p := absentOK) <|\n' +
                   '\n'.join(tie_chain('absent', ss)))
    nod = set(D.of('no direction'))
    proj = [(i, D.heads[i][0][len("Lblproject'Coln'"):]) for i in sorted(nod)
            if D.heads.get(i, ('',))[0].startswith("Lblproject'Coln'")]
    b['absentProj'] = ('def absentProj : List (Nat × String) :=\n  [' +
                       wrap([f'({i}, "{x}")' for i, x in proj], 3, first=3) + ']')
    return b


def fn_positions(D):
    """Γ's function items: the sentence at each position, the positions one pattern up to `sameB`
    (`good`) and the others, each one up to `acEqB` (`ow`)."""
    w = D.fnW
    bad = [j for j, v in enumerate(w) if v['idx'] in (None, 'none') or (not v['same'] and not v['ac'])]
    if bad:
        sys.exit(f'tie-data: function items at positions {bad} are paired with no sentence, or are one '
                 f'pattern with theirs neither up to sameB nor up to acEqB: no datum is written for them')
    good = [j for j, v in enumerate(w) if v['same']]
    ow = [j for j, v in enumerate(w) if not v['same']]
    return [int(v['idx']) for v in w], good, ow


def blocks_TieKkFns(D):
    b = {}
    text, good, ow = fn_positions(D)
    n = len(text)
    b['fnText'] = ('noncomputable def fnText : List AxiomDecl :=\n  ' + axs(text, 3, first=2) + '\n\n'
                   f'theorem fnText_length : fnText.length = {n} ∧ (TiePair.gammaPats c).length = {n} := by decide +kernel')
    ss = starts(len(good), 20)
    ths, _ = range_block('fns', 'goodPos', 'fnSame', ss, None)
    ths = [t.replace('(((goodPos).drop', '((goodPos.drop').replace('((goodPos).drop', '(goodPos.drop') for t in ths]
    b['goodPos'] = ('def goodPos : List Nat :=\n  ' + nums(good, 4, first=2) + '\n\n' + '\n'.join(ths) + '\n\n'
                    'theorem fns_same : goodPos.all fnSame = true :=\n  tieAll_whole (p := fnSame) <|\n' +
                    '\n'.join(tie_chain('fns', ss)))
    b['shown'] = ('/-- The positions the tie shows: those of `goodPos`; the others are tied in test/TieKkOwise.lean. -/\n'
                  'def shownPos : List Nat := goodPos\n\n'
                  'theorem shown_good {j : Nat} (hj : j ∈ shownPos) : j ∈ goodPos := hj')
    b['positions'] = (f'/-- The shown and the open positions are all {n}. -/\n'
                      f'theorem fns_positions : (({nums(ow, 4, first=28)} ++ shownPos).isPerm (List.range {n})) = true := by\n'
                      '  decide +kernel')
    return b


def blocks_TieKkOwise(D):
    b = {}
    text, good, ow = fn_positions(D)
    pairs = [f'({j}, U.ax{text[j]})' for j in ow]
    b['owAt'] = 'noncomputable def owAt : List (Nat × AxiomDecl) :=\n  [' + wrap(pairs, 3, first=3) + ']'
    ths = [f'theorem ow_{j} : owSame ({j}, U.ax{text[j]}) = true := by decide +kernel' for j in ow]
    pf = ['', 'theorem ow_same : ∀ p ∈ owAt, owSame p = true := by', '  intro p hp',
          '  simp only [owAt, List.mem_cons, List.not_mem_nil, or_false] at hp',
          '  rcases hp with ' + ' | '.join(['rfl'] * len(ow))] + [f'  · exact ow_{j}' for j in ow]
    b['owSame'] = '\n'.join(ths + pf)
    return b


def rule_text(D):
    rs = D.head['rules']
    bad = [r[0] for r in rs if not r[1] or len(r[2]) != 1]
    if bad:
        sys.exit(f'tie-data: the rules at {bad} are not each Γ\'s axiom of one rewrite sentence with a third conjunct')
    return [r[2][0] for r in rs]


def blocks_ruleText(D):
    return {'ruleText': 'noncomputable def ruleText : List AxiomDecl :=\n  ' + axs(rule_text(D), 3, first=2)}


CONS_CLASSES = ('constructor functional', 'subsort', 'injectivity', 'distinctness')


def blocks_TieKkCons(D):
    idx = sorted(i for c in CONS_CLASSES for i in D.of(c))
    n = len(idx)
    ss = starts(n, 15)
    out = [f'theorem consText_length : consText.length = {n} := by decide +kernel', '']
    for i, a in enumerate(ss):
        for nm, p in (('cons', 'consP'), ('consT', 'consTP')):
            if i + 1 < len(ss):
                out.append(f'theorem {nm}_{a} : ((consText.drop {a}).take {ss[i + 1] - a}).all {p} = true := by decide +kernel')
            else:
                out.append(f'theorem {nm}_{a} : (consText.drop {a}).all {p} = true := by decide +kernel')
    out += ['', f'/-- Each of the {n} is a constructor sentence Γ\'s constructor items entail (`tieConsB`). -/',
            'theorem cons_checked : consText.all consP = true :=', '  tieAll_whole (p := consP) <|']
    out += tie_chain('cons', ss)
    out += ['', f'/-- None of the {n} reads a declaration or an alias: its translation with the text\'s declarations',
            'is its translation with none. -/', 'theorem cons_trS : consText.all consTP = true :=',
            '  tieAll_whole (p := consTP) <|']
    out += tie_chain('consT', ss)
    return {'consIdx': 'def consIdx : List Nat :=\n  ' + nums(idx, 4, first=2), 'ranges': '\n'.join(out)}


def blocks_TieKkNoJunk(D):
    nj = D.of('no junk')
    items = [i for i in nj if D.sents[i]['consItem']]
    triv = [(i, D.sents[i]['triv'][0]) for i in nj if D.sents[i]['triv']]
    kit = [i for i in nj if D.sents[i]['kitem']]
    rest = sorted(set(nj) - set(items) - {i for i, _ in triv} - set(kit))
    if rest or len(kit) != 1:
        sys.exit(f'tie-data: no-junk sentences of no form the tie reads: {rest}, KItem\'s: {kit}')
    b = {'njItems': 'noncomputable def njItems : List AxiomDecl :=\n    ' + axs(items, 5, first=4)}
    ths = [f'theorem nj{i} : (trS U.ax{i}).pat = orTopBot (sym (.sort "{srt}")) := by decide +kernel' for i, srt in triv]
    pf = ['', '/-- **E for the sorts without constructors**: entailed by Γ (by any theory with definedness), for',
          'every H. -/', 'theorem nojunk_trivial_entailed (H : HookParams) :',
          f'    ∀ ad ∈ {axs([i for i, _ in triv], 8, first=11)}, Γ (cH H) ⊧ (trS ad).pat := by',
          '  intro ad had M _ I hI', '  have hD := defOK hI', '  simp only [List.mem_cons, List.not_mem_nil, or_false] at had',
          '  rcases had with ' + ' | '.join(['rfl'] * len(triv))] + [f'  · rw [nj{i}]; exact orTopBot_valid hD rfl' for i, _ in triv]
    b['trivial'] = '\n'.join(ths + pf)
    b['kitem'] = f'noncomputable abbrev njKItem : AxiomDecl := U.ax{kit[0]}'
    return b


def sig_ranges(D, cap=25):
    """Ranges of `sigItems c`: a declared item costs 1, a surplus one 2 (`surplusItem` searches the
    registry), at most `cap` a range."""
    decl = D.x['XS']
    ss, cost = [0], 0
    for j, dcl in enumerate(decl):
        w = 1 if dcl else 2
        if cost + w > cap:
            ss.append(j)
            cost = 0
        cost += w
    return ss


def split_ranges(ss, n, most=16):
    """Each range of more than `most` items cut in two, the first the longer."""
    out = []
    for i, a in enumerate(ss):
        e = ss[i + 1] if i + 1 < len(ss) else n
        out.append(a)
        if e - a > most:
            out.append(a + (e - a + 1) // 2)
    return out


def sig_theorems(name, ss, pred):
    out = []
    for i, a in enumerate(ss):
        if i + 1 < len(ss):
            out.append(f'theorem {name}_{a} : (((sigItems c).drop {a}).take {ss[i + 1] - a}).all {pred} = true := by decide +kernel')
        else:
            out.append(f'theorem {name}_{a} : ((sigItems c).drop {a}).all {pred} = true := by decide +kernel')
    return out


def blocks_TieKkSig(D):
    nsig, ntsig = map(int, D.x['sig'].split())
    ss = sig_ranges(D)
    return {'ranges': '\n'.join(sig_theorems('sig', ss, 'sigFrom')),
            'chain': '\n'.join(tie_chain('sig', ss)),
            'sizes': (f'/-- The counts: Γ\'s signature has {nsig} items, the text\'s {ntsig}. -/\n'
                      f'theorem sig_sizes : (sigItems c).length = {nsig} ∧ (Theory.ofDefinition kore).signature.length = {ntsig} := by\n'
                      '  decide +kernel')}


def blocks_TieKkRegistry(D):
    ss = sig_ranges(D)
    nsig = int(D.x['sig'].split()[0])
    se = split_ranges(ss, nsig)
    ssl, ksl = D.x['ss'], D.x['ks']
    b = {'ssks': ('def ssL : List Srt := ' + ssl + '\n\n/-- `ks`, written out. -/\ndef ksL : List Sym := ' +
                  nums([int(v) for v in re.findall(r'\d+', ksl)], 2, first=22))}
    b['sigCE'] = '\n'.join(sig_theorems('sigCE', ss, 'sigC') + ['', 'theorem sigCE : (sigItems c).all sigC = true :='] +
                           tie_chain('sigCE', ss, comb='regAllE_range'))
    b['sigSE'] = '\n'.join(sig_theorems('sigSE', se, 'sigS') + ['', 'theorem sigSE : (sigItems c).all sigS = true :='] +
                           tie_chain('sigSE', se, comb='regAllE_range'))
    return b


def lean_names(v):
    """`[a, b]` as printed by Lean's `toString` of a List String, as Lean string literals."""
    v = v.strip()[1:-1]
    return [x.strip() for x in v.split(', ')] if v.strip() else []


def blocks_TieKkDecls(D):
    nsort, nsym = map(int, D.x['decls'].split())
    nosym = D.x['XD']
    ss = starts(nsym, 50)
    b = {'lengths': f'theorem decl_lengths : kore.sortDecls.length = {nsort} ∧ kore.symbolDecls.length = {nsym} := by decide +kernel'}
    sp, yp = lean_names(D.x['sortParams']), lean_names(D.x['symParams'])
    q = lambda xs: '[' + ', '.join(f'"{x}"' for x in xs) + ']'
    b['params'] = (f'theorem decl_params : (kore.sortDecls.filter fun sd => !sd.params.isEmpty).map (·.name) = {q(sp)} ∧\n'
                   f'    (kore.symbolDecls.filter fun sd => !sd.params.isEmpty).map (·.name) =\n      {q(yp)} := by decide +kernel')
    out = []
    for i, a in enumerate(ss):
        e = ss[i + 1] if i + 1 < len(ss) else nsym
        k = sum(nosym[a:e])
        if i + 1 < len(ss):
            l = f'((kore.symbolDecls.drop {a}).take {e - a})'
        else:
            l = f'(kore.symbolDecls.drop {a})'
        out.append(f'theorem syms_{a} : ({l}.all symOK, {l}.countP noSymP) = (true, {k}) := by\n  decide +kernel')
    total = sum(nosym)
    out += ['', 'theorem syms_in_sig : kore.symbolDecls.all symOK = true :=', '  tieAll_whole (p := symOK) <|']
    out += tie_chain('syms', ss, proj='(Prod.mk.inj {}).1')
    out += ['', f'/-- **The account of the symbol declarations**: {total} have no sort parameter and name no symbol of Γ;',
            f'with the {len(yp)} with sort parameters (`decl_params`), the other {nsym - total - len(yp)} have their item in Γ',
            '(`syms_in_sig`). -/', f'theorem noSym_count : kore.symbolDecls.countP noSymP = {total} := by',
            '  have h : (kore.symbolDecls.drop 0).countP noSymP = _ :=']
    out += ['  ' + l for l in tie_chain('syms', ss, comb='declCount_range', proj='(Prod.mk.inj {}).2')]
    out += ['  rw [List.drop_zero] at h', '  rw [h]']
    b['syms'] = '\n'.join(out)
    return b


def all_ranges(name, lst, pred, n, chunk, whole, paren=True):
    """Range theorems over `lst` (of `n` members) by `chunk`, and `whole` joined from them."""
    ss = starts(n, chunk)
    L = f'({lst})' if paren else lst
    out = []
    for i, a in enumerate(ss):
        if i + 1 < len(ss):
            out.append(f'theorem {name}_{a} : (({L}.drop {a}).take {ss[i + 1] - a}).all {pred} = true := by decide +kernel')
        else:
            out.append(f'theorem {name}_{a} : ({L}.drop {a}).all {pred} = true := by decide +kernel')
    out += ['', f'theorem {whole} : {L if paren else lst}.all {pred} = true :=', f'  tieAll_whole (p := {pred.strip("()") if pred.startswith("(fun") else pred}) <|']
    out += tie_chain(name, ss)
    return '\n'.join(out)


INSTP = '(fun m => (AttrsAgree.instBase m).isNone)'


def names_block(D):
    nn = int(D.x['names'].split()[0])
    t = all_ranges('namesR', 'defn.sem.symNames', INSTP, nn, 50, 'namesR_all')
    return t.replace('tieAll_whole (p := fun m => (AttrsAgree.instBase m).isNone) <|',
                     'tieAll_whole (p := fun m => (AttrsAgree.instBase m).isNone) <|')


def blocks_TieKkAttrs(D):
    nd = int(D.x['names'].split()[1])
    return {'namesR': names_block(D),
            'ctorsR': all_ranges('ctorsR', 'AttrsAgree.symDecls kore', '(ctorP defn.sem)', nd, 50, 'ctorsR_all')
                .replace('(p := (ctorP defn.sem))', '(p := ctorP defn.sem)'),
            'fnsR': all_ranges('fnsR', 'AttrsAgree.symDecls kore', '(fnsP kore defn.sem)', nd, 25, 'fnsR_all')
                .replace('(p := (fnsP kore defn.sem))', '(p := fnsP kore defn.sem)'),
            'hooksR': all_ranges('hooksR', 'AttrsAgree.symDecls kore', '(hooksP kore defn.sem)', nd, 50, 'hooksR_all')
                .replace('(p := (hooksP kore defn.sem))', '(p := hooksP kore defn.sem)')}


def blocks_TotalsAgreeKk(D):
    nf = int(D.x['names'].split()[2])
    t = all_ranges('totR', 'defn.sem.fns', '(totP hsK (AttrsAgree.symDecls kore) defn.sem)', nf, 24, 'totR_all', paren=False)
    return {'namesR': names_block(D),
            'totR': t.replace('(p := (totP hsK (AttrsAgree.symDecls kore) defn.sem))', '(p := totP hsK (AttrsAgree.symDecls kore) defn.sem)')}


def blocks_TieKkAtValues(D):
    ff = D.of('function functional')
    hf = D.of('hooked functional')
    fs = [i for i in hf if D.heads[i][1]]
    fn = [i for i in hf if not D.heads[i][1]]
    return {'fnFunIdx': 'def fnFunIdx : List Nat :=\n  ' + nums(ff, 3, first=2),
            'fnFunIndices': 'theorem fnFun_indices : fnFunText.map (·.index) =\n    ' + nums(ff, 5, first=4) + ' := by\n  decide +kernel',
            'funIdx': 'def funIdx : List Nat :=\n  ' + nums(fn, 3, first=2),
            'funIndices': 'theorem fun_indices : funText.map (·.index) =\n    ' + nums(fn, 5, first=4) + ' := by\n  decide +kernel',
            'funSIdx': 'def funSIdx : List Nat := ' + nums(fs, 4, first=25),
            'funSIndices': f'theorem funS_indices : funSText.map (·.index) = {nums(fs, 4, first=50)} := by decide +kernel'}


GENERATORS = {'TieKkAtValues': blocks_TieKkAtValues, 'TieKkAttrs': blocks_TieKkAttrs, 'TotalsAgreeKk': blocks_TotalsAgreeKk, 'TieKkDecls': blocks_TieKkDecls, 'TieKkSig': blocks_TieKkSig, 'TieKkRegistry': blocks_TieKkRegistry, 'TieKkNoJunk': blocks_TieKkNoJunk, 'TieKkCons': blocks_TieKkCons, 'TieKkRules': blocks_ruleText, 'TieKkW2': blocks_ruleText, 'TieKk': blocks_TieKk, 'TieKkFns': blocks_TieKkFns, 'TieKkOwise': blocks_TieKkOwise}


def split_blocks(text, f):
    """{NAME: (start, end)} of the block bodies of a file."""
    out, pos = {}, 0
    for m in re.finditer(r'^' + re.escape(BEGIN) + r'(\S+)\n', text, re.M):
        name = m.group(1)
        e = text.find('\n' + END + name + '\n', m.end() - 1)
        if e < 0:
            sys.exit(f'tie-data: {f}: block {name} has no END')
        out[name] = (m.end(), e + 1)
    return out


def apply(D, write):
    drift = []
    for fn in FILES:
        gen = GENERATORS.get(fn)
        if gen is None:
            continue
        f = os.path.join(KS, 'test', fn + '.lean')
        t = open(f).read()
        bl = split_blocks(t, f)
        want = gen(D)
        missing = sorted(set(want) - set(bl))
        if missing:
            sys.exit(f'tie-data: test/{fn}.lean has no block {", ".join(missing)}')
        for name in sorted(bl, key=lambda k: -bl[k][0]):
            if name not in want:
                sys.exit(f'tie-data: test/{fn}.lean: block {name} is no datum of the generator')
            a, e = bl[name]
            new = want[name].rstrip('\n') + '\n'
            if t[a:e] != new:
                drift.append(f'test/{fn}.lean: {name}')
                t = t[:a] + new + t[e:]
        if write:
            open(f, 'w').write(t)
    return drift


# ------------------------------------------------------------------------------------------------
# --remap: the indices written by hand

def kore_axioms(path):
    """The axioms of the module MOD, in text order, as texts."""
    t = open(path).read()
    m = re.search(r'^module ' + re.escape(MOD) + r'\n(.*?)^endmodule', t, re.M | re.S)
    parts = re.split(r'\n(?=\s*(?:axiom|symbol|hooked-symbol|sort|hooked-sort|import|alias|claim)\b)', '\n' + m.group(1))
    return [p.strip() for p in parts if p.strip().startswith('axiom')]


def norm(p):
    p = re.sub(r"org'Stop'kframework'Stop'attributes'Stop'(Location|Source)\{\}\(\"[^\"]*\"\)", '', p)
    p = re.sub(r"UNIQUE'Unds'ID\{\}\(\"[^\"]*\"\)", '', p)
    p = re.sub(r'//[^\n]*', '', p)
    return re.sub(r'\s+', ' ', p)


def index_map(old, base):
    """Old index -> index of this text's axiom with the same text (up to Location, Source,
    UNIQUE'Unds'ID); the axioms of MOD are indexed from `base` in both texts."""
    o, n = kore_axioms(old), kore_axioms(TEXT)
    pool = {}
    for j, p in enumerate(n):
        pool.setdefault(norm(p), []).append(j)
    mp = {}
    for i, p in enumerate(o):
        k = norm(p)
        if pool.get(k):
            mp[i + base] = pool[k].pop(0) + base
    return mp, len(o)


# identifiers named after a sentence: `ev418`, `law96`, `nj352`, `s379_refuted`, `s521_202_refuted`, `σ202`
IDENT = re.compile(r'(?<![\w])(U\.ax|ev|law|nj|s|σ|count|pattern|text|lib|t|h)(\d+)((?:_\d+)*)(?=[^\w]|_[A-Za-z]|$)')
# the index lists written by hand: `def ...Idx : List Nat := [...]`, `theorem ..._indices : ... = [...]`
LISTS = re.compile(r'((?:Idx : List Nat :=|\(·\.index\) =)\s*\[)([\d,\s]*)(\])', re.S)
PROSE = re.compile(r'\b([Ss]entences?)( (?:\d+)(?:(?:, | and | to |, and )\d+)*)')


def remap(D, old, write):
    mp, nold = index_map(old, D.first)
    lo, hi = D.first, D.first + nold - 1
    miss, changed = set(), 0
    def m(n):
        n = int(n)
        if not lo <= n <= hi:
            return str(n)
        if n not in mp:
            miss.add(n)
            return str(n)
        return str(mp[n])
    for fn in FILES:
        f = os.path.join(KS, 'test', fn + '.lean')
        t = open(f).read()
        bl = split_blocks(t, f)
        cuts, pos = [], 0
        for name in sorted(bl, key=lambda k: bl[k][0]):
            a, e = bl[name]
            cuts.append((pos, a, True))
            cuts.append((a, e, False))
            pos = e
        cuts.append((pos, len(t), True))
        out = ''
        for a, e, hand in cuts:
            seg = t[a:e]
            if hand:
                seg = LISTS.sub(lambda g: g.group(1) + re.sub(r'\d+', lambda h: m(h.group(0)), g.group(2)) + g.group(3), seg)
                seg = IDENT.sub(lambda g: g.group(1) + m(g.group(2)) + ''.join('_' + m(x) for x in g.group(3).split('_')[1:]), seg)
                seg = PROSE.sub(lambda g: g.group(1) + re.sub(r'\d+', lambda h: m(h.group(0)), g.group(2)), seg)
            out += seg
        if out != t:
            changed += 1
            if write:
                open(f, 'w').write(out)
    print(f'tie-data: remap {old}: {len(mp)} of {nold} sentences mapped; {changed} file(s) changed'
          + ('' if write else ' (not written: --write)'))
    if miss:
        print(f'tie-data: indices written by hand with no counterpart in this text (left as they are): {sorted(miss)}')
    return 0


# ------------------------------------------------------------------------------------------------
# test/constructs/rows.toml: the citations of the tie's theorems

ROWS = os.path.join(KS, 'test', 'constructs', 'rows.toml')
ROWS_REL = 'test/constructs/rows.toml'
# any citation of a theorem of the tie: of the namespace KCore.TieKkF, in the file it names
# ("THEOREM (test/FILE.lean; ...)") or else in test/TieKkF.lean
CITE = re.compile(r"KCore\.(TieKk\w*)\.([\w'.]*[\w'])(?: \((test/[\w/]+\.lean)[;)])?")
# an e6_tie item on this text (test/constructs/e6map.py): "THEOREM (FILE; TEXT axiom N)"
ITEM = re.compile(r"(KCore\.(TieKk\w*)\.)([\w'.]*[\w'])( \(test/(TieKk\w*)\.lean; " + re.escape(TEXT_REL)
                  + r" axiom )(\d+)(\))")
AXIOM_SPLIT = r'\n(?=\s*(?:axiom|symbol|hooked-symbol|sort|hooked-sort|import|alias|claim)\b)'


def text_axioms(path):
    """The text's axioms in text order, every module counted, as texts: the axiom of AxiomDecl.index
    N is the N-th (1-based)."""
    out = []
    for body in re.findall(r'^module \S+\n(.*?)^endmodule', open(path).read(), re.M | re.S):
        out += [p.strip() for p in re.split(AXIOM_SPLIT, '\n' + body) if p.strip().startswith('axiom')]
    return out


def text_first(path):
    """The AxiomDecl.index of the first axiom of the module MOD of the text."""
    n = 0
    for name, body in re.findall(r'^module (\S+)\n(.*?)^endmodule', open(path).read(), re.M | re.S):
        if name == MOD:
            return n + 1
        n += sum(1 for p in re.split(AXIOM_SPLIT, '\n' + body) if p.strip().startswith('axiom'))
    sys.exit(f'tie-data: {path} has no module {MOD}')


def rows_check():
    """rows.toml's citations of the tie's theorems against the files and this text: (the failures, the
    number of citations, the number of e6_tie items on this text).
    - every `KCore.TieKkF.NAME` names a theorem declared in the file the citation names, or else in
      test/TieKkF.lean (as rest.py's `declared`, c2-evidence's check, reads the file);
    - every e6_tie item "KCore.TieKkF.NAME (test/TieKkF.lean; TEXT axiom N)" on this text has N an axiom
      of the text whose Location is the line and column of the row's key (`axiom:M:L:C`, `lemma:M:L:C`),
      and a NAME carrying a sentence index (`ev802_lib`, `s554_210_refuted`) carries N first.
    A pin that moves the text moves the indices: an item left at the old N names another sentence, or
    a theorem no longer declared."""
    spec = importlib.util.spec_from_file_location('rest', os.path.join(KS, 'test', 'constructs', 'rest.py'))
    rest = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rest)
    ax = text_axioms(TEXT)
    rows = tomllib.load(open(ROWS, 'rb'))
    bad, ncite, nitem = [], 0, 0

    def strings(o):
        if isinstance(o, dict):
            for v in o.values():
                yield from strings(v)
        elif isinstance(o, list):
            for v in o:
                yield from strings(v)
        elif isinstance(o, str):
            yield o

    for lvl, sec in rows.items():
        if not isinstance(sec, dict):
            continue
        for key, e in sec.items():
            if not isinstance(e, dict):
                continue
            for s in strings(e):
                for m in CITE.finditer(s):
                    ncite += 1
                    th, f = f'KCore.{m.group(1)}.{m.group(2)}', m.group(3) or f'test/{m.group(1)}.lean'
                    if not rest.declared(th, [f]):
                        bad.append(f'{lvl} {key}: {th} is not declared in {f}')
            v = e.get('e6_tie')
            for s in (v if isinstance(v, list) else [v] if isinstance(v, str) else []):
                for m in ITEM.finditer(s):
                    nitem += 1
                    name, n = m.group(2) + '.' + m.group(3), int(m.group(6))
                    km = re.match(r'(?:axiom|lemma):[^:]+:(\d+):(\d+)', key)
                    loc = re.search(r'Location\{\}\("Location\((\d+),(\d+),', ax[n - 1]) if 1 <= n <= len(ax) else None
                    if not loc:
                        bad.append(f'{lvl} {key}: {name}: axiom {n} is no axiom of {TEXT_REL} with a Location')
                    elif km and loc.groups() != km.groups():
                        bad.append(f'{lvl} {key}: {name}: axiom {n} of {TEXT_REL} is at line {loc.group(1)}, '
                                   f'column {loc.group(2)}, not the row\'s')
                    lead = IDENT.match(m.group(3))
                    if lead and lead.group(1) != 'U.ax' and int(lead.group(2)) != n:
                        bad.append(f'{lvl} {key}: {name} is named after sentence {lead.group(2)}, cited at axiom {n}')
    return bad, ncite, nitem


def remap_rows(old, write):
    """rows.toml's e6_tie items on this text, from the text OLD.kore to this one: each item's axiom N and
    the sentence indices of its theorem's name, by the map of --remap (the sentence of this text with
    the same text up to Location, Source and UNIQUE'Unds'ID). An index of a sentence with no
    counterpart is reported with its row and left as it is (the row then fails --check)."""
    fo, fn = text_first(old), text_first(TEXT)
    o, n = kore_axioms(old), kore_axioms(TEXT)
    pool = {}
    for j, p in enumerate(n):
        pool.setdefault(norm(p), []).append(j + fn)
    mp = {}
    for i, p in enumerate(o):
        if pool.get(norm(p)):
            mp[i + fo] = pool[norm(p)].pop(0)
    lo, hi = fo, fo + len(o) - 1
    t = open(ROWS).read()
    miss, items, changed = set(), 0, 0
    row = [None]

    def m(k):
        k = int(k)
        if lo <= k <= hi and k not in mp:
            miss.add((row[0], k))
        return str(mp.get(k, k))

    def item(g):
        nonlocal items, changed
        items += 1
        name = g.group(3)
        if IDENT.match(name):
            name = IDENT.sub(lambda h: h.group(1) + m(h.group(2)) + ''.join('_' + m(x) for x in h.group(3).split('_')[1:]),
                             name, count=1)
        r = g.group(1) + name + g.group(4) + m(g.group(6)) + g.group(7)
        changed += r != g.group(0)
        return r

    out = []
    for line in t.split('\n'):
        k = re.match(r'"([^"]+)" = \{', line)
        row[0] = k.group(1) if k else row[0]
        out.append(ITEM.sub(item, line))
    out = '\n'.join(out)
    if write and out != t:
        open(ROWS, 'w').write(out)
    print(f'tie-data: remap-rows {old}: {len(mp)} of {len(o)} sentences mapped; {changed} of {items} e6_tie item(s) '
          f'on {TEXT_REL} changed' + ('' if write else ' (not written: --write)'))
    for r, k in sorted(miss, key=lambda x: (str(x[0]), x[1])):
        print(f'tie-data: {ROWS_REL} {r}: sentence {k} of {old} has no counterpart in this text (left as it is)')
    return 1 if miss else 0


def main(argv):
    if '--remap-rows' in argv:
        return remap_rows(argv[argv.index('--remap-rows') + 1], '--write' in argv)
    rbad = []
    if '--check' in argv or '--check-rows' in argv:
        rbad, ncite, nitem = rows_check()
        for x in rbad:
            print(f'{ROWS_REL}: {x}')
        print(f'tie-data: rows {"FAIL" if rbad else "ok"}: {ncite} citation(s) of test/TieKk*.lean theorems, '
              f'{nitem} e6_tie item(s) on {TEXT_REL}; {len(rbad)} failure(s)')
        if '--check-rows' in argv:
            return 1 if rbad else 0
    if '--probe-json' in argv:
        d = json.load(open(argv[argv.index('--probe-json') + 1]))
    else:
        d = probe()
        d = {**d, 'sents': {str(k): v for k, v in d['sents'].items()}, 'cls': {str(k): v for k, v in d['cls'].items()}}
    D = Data(d)
    rec = tomllib.load(open(os.path.join(KS, 'test', 'kk-kompile.toml'), 'rb'))
    if d['sha'] != rec['sha256']:
        sys.exit(f'tie-data: {TEXT_REL} is not the text test/kk-kompile.toml records')
    write = '--write' in argv
    if '--remap' in argv:
        return remap(D, argv[argv.index('--remap') + 1], write)
    drift = apply(D, write)
    for x in drift:
        print(('wrote ' if write else 'drift: ') + x)
    if not write:
        print(f'tie-data: {"FAIL" if drift else "ok"}: {len(drift)} block(s) differ from the text\'s data ({TEXT_REL}, {d["sha"][:8]}…)')
        return 1 if drift or rbad else 0
    print(f'tie-data: wrote {len(drift)} block(s)')
    return 0


if __name__ == '__main__' and sys.argv[1:2] == ['--dump']:
    if '--text' in sys.argv:
        TEXT = os.path.abspath(sys.argv[sys.argv.index('--text') + 1])
    d = probe()
    ser = lambda o: sorted(o) if isinstance(o, set) else list(o) if isinstance(o, tuple) else str(o)
    json.dump({**d, 'sents': {str(k): v for k, v in d['sents'].items()}, 'cls': {str(k): v for k, v in d['cls'].items()}},
              open(sys.argv[2], 'w'), default=ser)
    sys.exit(0)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
