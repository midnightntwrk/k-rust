"""KCore's binary32 and binary64 data against this machine's floats.

K's text gives a Float literal its value "in a floating-point type represented like an IEEE754
floating-point type", names `p24x8` as binary32 and `p53x11` as binary64 (domains.md 1481-1490), and
states equality at a NaN and at the two zeros (1636-1638). What KCore writes for that representation
is compared here with the floats of the machine the script runs on, whose C `float` and `double`
the platform declares to be IEEE binary32 and binary64 (`float.__getformat__`, `sys.float_info`,
checked first). That declaration is the platform's; no text of the standard is read, and a match
says that KCore and this machine agree, nothing more.

Read from the sources, never copied here:
  - test/HooksFloat.lean: every `f32`/`f64` constant (a hand-written bit pattern), `lits` (literal
    and constant), `litsRefused`, and the comparison and arithmetic points of `vals`;
  - test/TieE6FloatLiteralsRules.lean: the 27 rows of `litRows` (a literal as the text writes it and
    as Γ writes it, an exact decimal with the suffix `pPxE`);
  - KcoreSpec/FloatDomain.lean and FloatThin.lean through one `lean` run (`#eval`, importing those
    two modules only): `KFloat.fields`, `sig`, `expo`, `shift`, `text`, `unpackBits`, `packBits`,
    `maxValue`, `minValue`, `cmpExact`, `nearest?`, and `tnUnpack`, `tnRound` (the formulas of the
    formats with a field of 1, which are written for every positive precision and exponent bits)
    at (24, 8) and (53, 11).

One line per item; exit 1 on any difference, 2 when a source could not be read as expected (a
pattern that matches nothing is an error, not a pass).

Usage, from the package root: python3 -I test/float-ieee-machine.py
"""
import math, os, re, struct, subprocess, sys, tempfile
from decimal import Decimal
from fractions import Fraction

KS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FMT = {(24, 8): ("f", 32), (53, 11): ("d", 64)}
failures = []


def die(msg):
    print(f"float-ieee-machine: cannot read: {msg}")
    sys.exit(2)


def item(name, n, bad, word="matched   "):
    """One line of the report: `n` comparisons under `name`, `bad` the differing ones. `word` is
    `matched` for a comparison with the machine's floats."""
    if n == 0:
        die(f"{name}: nothing to compare")
    if bad:
        failures.append(name)
        print(f"DIFFERENCE {name}: {len(bad)} of {n}")
        for b in bad[:10]:
            print(f"    {b}")
    else:
        print(f"{word} {name}: {n}")


# ---- the machine's floats ------------------------------------------------------------------

def decode(p, e, b):
    """The machine's float with the bit pattern `b` of the format, as a Python float (a binary32
    value is held exactly by the binary64 Python float)."""
    c, n = FMT[(p, e)]
    return struct.unpack(">" + c, b.to_bytes(n // 8, "big"))[0]


def kind(x):
    """nan | +inf | -inf | +0 | -0 | the exact value as a Fraction."""
    if x != x:
        return "nan"
    if x in (float("inf"), float("-inf")):
        return "+inf" if x > 0 else "-inf"
    if x == 0:
        return "-0" if struct.pack(">d", x)[0] & 0x80 else "+0"
    return Fraction(x)


def is_finite_pattern(p, e, b):
    return (b >> (p - 1)) % (1 << e) != (1 << e) - 1


def nearest_ok(p, e, b, v):
    """The machine's float of pattern `b` is a nearest finite float of the format to the rational
    `v`: it is finite, and neither float next to it (pattern ± 1) is nearer. Returns the pair
    (nearest, strictly nearer than both neighbours)."""
    if not is_finite_pattern(p, e, b):
        return False, False
    d = abs(Fraction(decode(p, e, b)) - v)
    strict = True
    mag = b % (1 << (p - 1 + e))
    for nb in (mag - 1, mag + 1):
        if nb < 0 or not is_finite_pattern(p, e, nb):
            continue
        dn = abs(abs(Fraction(decode(p, e, nb))) - abs(v))
        if dn < d:
            return False, False
        if dn == d:
            strict = False
    return True, strict


# ---- the sources ---------------------------------------------------------------------------

def read(rel):
    with open(os.path.join(KS, rel), encoding="utf-8") as f:
        return f.read()


HF = read("test/HooksFloat.lean")
TIE = read("test/TieE6FloatLiteralsRules.lean")

CONSTS = {}  # name -> (p, e, bits)
for m in re.finditer(r"^def (\w+) : GroundTerm := (f32|f64) (0x[0-9A-Fa-f]+)\s*$", HF, re.M):
    CONSTS[m.group(1)] = ((24, 8) if m.group(2) == "f32" else (53, 11)) + (int(m.group(3), 16),)
if len(CONSTS) != len(re.findall(r"^def \w+ : GroundTerm := f(?:32|64) ", HF, re.M)):
    die("an f32/f64 constant of HooksFloat.lean is not a hexadecimal literal")
if len(CONSTS) < 29:
    die(f"{len(CONSTS)} f32/f64 constants in HooksFloat.lean, at least 29 expected")
for nm, (p, e, b) in CONSTS.items():
    if b >= 1 << (p + e):
        die(f"{nm}: pattern wider than the format")


def lean_block(src, name):
    m = re.search(r"^def " + name + r" : [^\n]*?:=(.*?)\n\n", src, re.M | re.S)
    if not m:
        die(f"def {name}")
    return m.group(1)


LITS = re.findall(r'\("([^"]+)", (\w+)\)', lean_block(HF, "lits"))
REFUSED = re.findall(r'"([^"]+)"', lean_block(HF, "litsRefused"))
VALS = [(f, [a.strip() for a in args.split(",")], v.strip())
        for f, args, v in re.findall(r"⟨(\w+), \[([^\]]*)\], ([^⟩]+)⟩", lean_block(HF, "vals"))]
LITROWS = re.findall(r'\((\d+), (\d+), "([^"]*)", "([^"]*)", "([^"]*)"\)', lean_block(TIE, "litRows"))
if len(LITS) < 20 or len(REFUSED) < 3 or len(VALS) < 40:
    die(f"lits {len(LITS)}, litsRefused {len(REFUSED)}, vals {len(VALS)}")
if len(LITROWS) != 27:
    die(f"{len(LITROWS)} rows in litRows, 27 expected")

LIT = re.compile(r"^([+-]?)(Infinity|NaN|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)"
                 r"([fFdD]|[pP]([0-9]+)[xX]([0-9]+))?$")


def literal(t):
    """A literal of K's syntax: (format, nan | +inf | -inf | its decimal value as a Fraction, with
    the sign written, so that a zero keeps it: (negative, value))."""
    m = LIT.match(t)
    if not m:
        die(f"literal {t!r}")
    sign, body, suf = m.group(1), m.group(2), m.group(3)
    fmt = (53, 11) if suf is None or suf in "dD" else (24, 8) if suf in "fF" else (int(m.group(4)), int(m.group(5)))
    if body == "NaN":
        return fmt, "nan"
    if body == "Infinity":
        return fmt, "-inf" if sign == "-" else "+inf"
    return fmt, (sign == "-", Fraction(Decimal(body)))


def gamma_text(g):
    """A datum as `KFloat.text` writes it: (format, nan | +inf | -inf | (negative, value))."""
    m = re.match(r"^(-?)(NaN|Infinity|[0-9]+(?:\.0|e-[0-9]+)?)p([0-9]+)x([0-9]+)$", g)
    if not m:
        die(f"datum text {g!r}")
    fmt = (int(m.group(3)), int(m.group(4)))
    if m.group(2) == "NaN":
        return fmt, "nan"
    if m.group(2) == "Infinity":
        return fmt, "-inf" if m.group(1) else "+inf"
    return fmt, (bool(m.group(1)), Fraction(Decimal(m.group(2))))


def machine_datum(x):
    """A machine float in the shape of `literal` and `gamma_text`."""
    k = kind(x)
    if isinstance(k, str) and k[1:] == "0":
        return (k == "-0", Fraction(0))
    if isinstance(k, Fraction):
        return (k < 0, abs(k))
    return k


# ---- the platform's claim ------------------------------------------------------------------

fi = sys.float_info
plat = []
if not float.__getformat__("double").startswith("IEEE") or not float.__getformat__("float").startswith("IEEE"):
    plat.append(f"getformat: {float.__getformat__('double')}, {float.__getformat__('float')}")
if (fi.mant_dig, fi.max_exp, fi.min_exp, fi.radix) != (53, 1024, -1021, 2):
    plat.append(f"float_info {fi}")
if struct.calcsize(">f") != 4 or struct.calcsize(">d") != 8:
    plat.append("struct sizes")
item("platform declares IEEE binary32 and binary64 (float.__getformat__, sys.float_info; premise)", 3, plat)
if plat:
    sys.exit(1)

# ---- patterns given to lean ----------------------------------------------------------------

def boundary(p, e):
    top = 1 << (p - 1 + e)
    ones = ((1 << e) - 1) << (p - 1)
    half = 1 << (p - 1)
    mags = [0, 1, 2, half - 1, half, half + 1, ones - 1, ones - half, ones, (ones >> 1), (ones >> 1) + 1,
            (ones >> 1) - half, (ones >> 1) + half - 1]
    return [m for m in mags] + [m + top for m in mags] + [ones + (half >> 1)]


def spread(p, e, n):
    """`n` patterns of the format from a fixed linear congruence; a NaN pattern is made an
    infinity (the format's NaN is one pattern, in `boundary`)."""
    out, s = [], 0x9E3779B97F4A7C15
    for _ in range(n):
        s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        b = (s ^ (s >> 29)) % (1 << (p + e))
        if not is_finite_pattern(p, e, b):
            b -= b % (1 << (p - 1))
        out.append(b)
    return out


PATS = []
for nm, pe_b in CONSTS.items():
    PATS.append(pe_b)
for fmt in FMT:
    PATS += [fmt + (b,) for b in boundary(*fmt) + spread(*fmt, 300)]
PATS = list(dict.fromkeys(PATS))
CMP = list(dict.fromkeys(list(CONSTS.values()) + [fmt + (b,) for fmt in FMT for b in boundary(*fmt) + spread(*fmt, 12)]))

# rationals N / D for `tnRound`, N and D below 2^53 so that the machine holds both exactly and its
# division rounds N / D once; among them ties of binary64 and of binary32 and values at both ends
ROUND = [(1, 3), (2, 3), (1, 10), (15, 10000), (2 ** 53 - 1, 3), (1, 2 ** 53 - 1), (5, 7), (22, 7),
         (2 ** 52 + 1, 2 ** 52), (3, 2 ** 52 + 5), (2 ** 53 - 1, 2 ** 53 - 3), (10 ** 15 + 1, 3 ** 30),
         (2 ** 24 + 1, 1), (2 ** 24 + 3, 1), (2 ** 25 + 2, 1), (2 ** 25 + 6, 1), (2 ** 24 + 1, 2 ** 30),
         (16777217, 3), (123456789, 1000), (1, 3 ** 33)]
s = 12345
for _ in range(60):
    s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
    n = 1 + (s >> 11) % (2 ** 53 - 1)
    s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
    ROUND.append((n, 1 + (s >> 11) % (2 ** 53 - 1)))
# ties of binary64: integers A + B halfway between two floats, A and B floats, so that the machine's
# one addition rounds them
SPLIT = {2 ** 53 + 1: (2 ** 53, 1), 2 ** 53 + 3: (2 ** 53 + 2, 1), 2 ** 54 + 2: (2 ** 54, 2),
         2 ** 54 + 6: (2 ** 54 + 4, 2), 2 ** 60 + 2 ** 7: (2 ** 60, 2 ** 7), 2 ** 60 + 3 * 2 ** 7: (2 ** 60 + 2 ** 8, 2 ** 7)}
ROUND += [(n, 1) for n in SPLIT]
# dyadic values a · 2^q for `nearest?`: at binary32 the numerators above at exponents that reach
# its normal and subnormal data and fall below half its smallest one; at binary64 the ties
NEAR = [(24, 8, n, q) for n, _ in ROUND if n < 2 ** 53 for q in (0, -30, 60, -100, -190, -200, -215)]
NEAR += [(53, 11, n, 0) for n in SPLIT] + [(53, 11, n, q) for n, _ in ROUND[:20] for q in (0, -1074, 900)]


def lean_list(rows):
    return "[" + ", ".join("(" + ", ".join(str(x) for x in r) + ")" for r in rows) + "]"


LEAN = f"""import KcoreSpec.FloatThin
open KCore KCore.KFloat Float.Model
def ordS : Option Ordering → String
  | none => "none" | some .lt => "lt" | some .eq => "eq" | some .gt => "gt"
def valS : UnpackedFloat → String
  | .notANumber => "nan" | .infinity .positive => "+inf" | .infinity .negative => "-inf"
  | .zero .positive => "+0" | .zero .negative => "-0"
  | .finite .positive m q _ => s!"+ {{m}} {{q}}" | .finite .negative m q _ => s!"- {{m}} {{q}}"
def pats : List (Nat × Nat × Nat) := {lean_list(PATS)}
def cmps : List (Nat × Nat × Nat) := {lean_list(CMP)}
def rnds : List (Nat × Nat) := {lean_list(ROUND)}
def nears : List (Nat × Nat × Nat × Nat × Nat) := {lean_list([(p, e, a, int(q < 0), abs(q)) for p, e, a, q in NEAR])}
#eval do
  for (p, e, b) in pats do
    match spec? p e with
    | none => IO.println "X"
    | some s =>
      let (sg, x, f) := fields p e b
      IO.println s!"D|{{p}} {{e}} {{b}}|{{sg}} {{x}} {{f}} {{sig p x f}} {{expo x}} {{shift p e}}|{{text p e b}}|{{valS (unpackBits s b)}}|{{valS (tnUnpack p e b)}}|{{ok p e b}} {{packBits s (unpackBits s b)}}"
  for (p, e) in [(24, 8), (53, 11)] do
    match spec? p e with
    | none => IO.println "X"
    | some s =>
      IO.println s!"M|{{p}} {{e}}|{{packBits s (maxValue s)}} {{packBits s (minValue s)}}|{{valS (maxValue s)}}|{{valS (minValue s)}}|{{(tnMax? p e).map valS}}|{{(tnMin? p e).map valS}}"
    for (n, d) in rnds do
      IO.println s!"R|{{p}} {{e}} {{n}} {{d}}|{{(tnRound p e .positive n d).map valS}}"
  for (p, e, a, neg, k) in nears do
    let q : Int := if neg = 1 then -(k : Int) else k
    match spec? p e with
    | none => IO.println "X"
    | some s => IO.println s!"N|{{p}} {{e}} {{a}} {{q}}|{{(nearest? s a q).map valS}}"
  for (p, e, b) in cmps do
    for (p', e', b') in cmps do
      match spec? p e, spec? p' e' with
      | some s, some s' => IO.println s!"C|{{p}} {{e}} {{b}}|{{p'}} {{e'}} {{b'}}|{{ordS (cmpExact (unpackBits s b) (unpackBits s' b'))}}"
      | _, _ => IO.println "X"
"""

with tempfile.TemporaryDirectory(prefix="float-ieee-") as tmp:
    src = os.path.join(tmp, "FloatIeeeEval.lean")
    with open(src, "w", encoding="utf-8") as f:
        f.write(LEAN)
    r = subprocess.run(["lake", "env", "lean", "-j1", src], cwd=KS, capture_output=True, text=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="1"))
if r.returncode != 0:
    die(f"lean exited {r.returncode}:\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
OUT = [l.split("|") for l in r.stdout.splitlines() if l]
if any(l[0] not in "DMRCN" for l in OUT):
    die(f"lean output: {[l for l in OUT if l[0] not in 'DMRCN'][:3]}")
D = {tuple(map(int, l[1].split())): l for l in OUT if l[0] == "D"}
M = {tuple(map(int, l[1].split())): l for l in OUT if l[0] == "M"}
R = {tuple(map(int, l[1].split())): l[2] for l in OUT if l[0] == "R"}
NR = {tuple(map(int, l[1].split())): l[2] for l in OUT if l[0] == "N"}
C = {(tuple(map(int, l[1].split())), tuple(map(int, l[2].split()))): l[3] for l in OUT if l[0] == "C"}
if (len(D) != len(PATS) or len(M) != 2 or len(R) != 2 * len(ROUND) or len(C) != len(CMP) ** 2
        or len(NR) != len(set(NEAR))):
    die(f"lean output: {len(D)} data of {len(PATS)}, {len(M)} formats, {len(R)} roundings of "
        f"{2 * len(ROUND)}, {len(C)} comparisons of {len(CMP) ** 2}")


def unpacked(s):
    """A datum as lean printed it (`valS`), in the shape of `machine_datum`."""
    m = re.match(r"^\(?some \(?(.*?)\)*$", s)
    s = m.group(1) if m else s
    if s in ("nan", "+inf", "-inf"):
        return s
    if s in ("+0", "-0"):
        return (s == "-0", Fraction(0))
    sg, m, q = s.split()
    return (sg == "-", Fraction(int(m)) * Fraction(2) ** int(q))


# ---- R1: the encoding ----------------------------------------------------------------------

bad_fields, bad_text, bad_unpack, bad_thin, bad_pack = [], [], [], [], []
for (p, e, b), l in D.items():
    x = decode(p, e, b)
    want = machine_datum(x)
    sg, xf, f, sig, expo, shift = map(int, l[2].split())
    # the value KCore's `text` states from the three fields: (-1)^sg · sig · 2^(expo − shift),
    # an infinity or a NaN at the exponent field of all ones
    if xf == (1 << e) - 1:
        got = ("-inf" if sg else "+inf") if f == 0 else "nan"
    else:
        got = (sg == 1, Fraction(sig) * Fraction(2) ** (expo - shift))
    if got != want:
        bad_fields.append(f"p{p}x{e} {b:#x}: fields {l[2]} give {got}, machine {x!r}")
    tf, tv = gamma_text(l[3])
    if tf != (p, e) or tv != want:
        bad_text.append(f"p{p}x{e} {b:#x}: text {l[3]}, machine {x!r}")
    elif isinstance(want, tuple) and Decimal(l[3].split("p")[0]) != Decimal(x):
        bad_text.append(f"p{p}x{e} {b:#x}: text {l[3]}, machine's exact decimal {Decimal(x)}")
    if unpacked(l[4]) != want:
        bad_unpack.append(f"p{p}x{e} {b:#x}: unpackBits {l[4]}, machine {x!r}")
    if unpacked(l[5]) != want:
        bad_thin.append(f"p{p}x{e} {b:#x}: tnUnpack {l[5]}, machine {x!r}")
    okb, back = l[6].split()
    if okb != "true" or int(back) != b:
        bad_pack.append(f"p{p}x{e} {b:#x}: ok {okb}, packBits (unpackBits b) = {int(back):#x}")
n = len(D)
item("R1 KFloat.fields, sig, expo, shift: sign, exponent and significand fields give the machine float's value", n, bad_fields)
item("R1 KFloat.text: the exact decimal value of the machine float of the pattern (decimal.Decimal)", n, bad_text)
item("R1 KFloat.unpackBits (the datum the hooks compute on): the machine float's value, sign of zero, infinity, NaN", n, bad_unpack)
item("KFloat.ok and packBits ∘ unpackBits: every pattern above is an encoding and packs back to itself (KCore against itself, no machine float)", n, bad_pack, "consistent")
item("R1 KFloat.tnUnpack (the formula of the formats with a field of 1) at (24, 8) and (53, 11): the machine float's value", n, bad_thin)

# the hand-written constants: the value each is written for
VALUE = {"mone": -1, "mhalf": Fraction(-1, 2), "mtwo": -2, "mthree": -3, "tiny": Fraction(1, 2 ** 24),
         "onePlus": 1 + Fraction(1, 2 ** 23), "onePlus2": 1 + Fraction(1, 2 ** 22),
         "max32": (2 - Fraction(1, 2 ** 23)) * 2 ** 127, "min32": Fraction(1, 2 ** 149)}
by_lit = {}
for t, nm in LITS:
    by_lit.setdefault(nm, []).append(t)
bad, n = [], 0
for nm, (p, e, b) in CONSTS.items():
    x = decode(p, e, b)
    if nm not in by_lit and nm not in VALUE:
        die(f"constant {nm} of HooksFloat.lean has neither a literal in `lits` nor a value here")
    if nm in VALUE:
        n += 1
        if kind(x) != Fraction(VALUE[nm]):
            bad.append(f"{nm} = {b:#x}: machine {x!r}, written for {VALUE[nm]}")
    for t in by_lit.get(nm, []):
        n += 1
        fmt, v = literal(t)
        if fmt != (p, e):
            bad.append(f"{nm}: literal {t} is of {fmt}, the constant of {(p, e)}")
        elif isinstance(v, str):
            if machine_datum(x) != v:
                bad.append(f"{nm} = {b:#x}: machine {x!r}, literal {t}")
        elif v[1] == 0:
            if machine_datum(x) != v:
                bad.append(f"{nm} = {b:#x}: machine {x!r}, literal {t}")
        else:
            near, strict = nearest_ok(p, e, b, -v[1] if v[0] else v[1])
            if not (near and strict and (x < 0) == v[0]):
                bad.append(f"{nm} = {b:#x}: machine {x!r} is not the one float nearest {t}")
            if (p, e) == (53, 11) and float(t.rstrip("dD")) != x:
                bad.append(f"{nm} = {b:#x}: machine reads {t} as {float(t.rstrip('dD'))!r}")
item(f"R1 test/HooksFloat.lean: {len(CONSTS)} hand-written bit patterns decode to the value written (literals of `lits`, and the named values)", n, bad)

# largest finite and smallest positive datum
bad, n = [], 0
for (p, e), l in M.items():
    mx, mn = map(int, l[2].split())
    c, bits = FMT[(p, e)]
    xmax, xmin = decode(p, e, mx), decode(p, e, mn)
    n += 6
    if not (kind(decode(p, e, mx + 1)) == "+inf" and isinstance(kind(xmax), Fraction) and xmax > 0):
        bad.append(f"p{p}x{e} maxValue {mx:#x}: not the float below +Infinity")
    if not (kind(decode(p, e, mn - 1)) == "+0" and isinstance(kind(xmin), Fraction) and xmin > 0):
        bad.append(f"p{p}x{e} minValue {mn:#x}: not the float above +0")
    n += (p, e) == (53, 11)
    if (p, e) == (53, 11) and (xmax != fi.max or xmin != fi.min * fi.epsilon):
        bad.append(f"p53x11: {xmax!r}, {xmin!r} against sys.float_info {fi.max!r}, {fi.min * fi.epsilon!r}")
    for i, x in ((3, xmax), (4, xmin), (5, xmax), (6, xmin)):
        if unpacked(l[i]) != machine_datum(x):
            bad.append(f"p{p}x{e}: {l[i]} against machine {x!r}")
for nm, fld in (("max32", 0), ("min32", 1)):
    n += 1
    if CONSTS[nm][2] != int(M[(24, 8)][2].split()[fld]):
        bad.append(f"{nm} of HooksFloat.lean is not KFloat's value")
item("R1 KFloat.maxValue, minValue, tnMax?, tnMin? at (24, 8) and (53, 11), max32, min32: the machine's largest finite and smallest positive float", n, bad)

# the literals the reader refuses, as the file describes them
bad, n = [], 0
c32max, c32min = Fraction(decode(24, 8, CONSTS["max32"][2])), Fraction(decode(24, 8, CONSTS["min32"][2]))
for t in REFUSED:
    fmt, v = literal(t)
    if fmt != (24, 8) or isinstance(v, str):
        die(f"refused literal {t}")
    n += 1
    v = v[1]
    if v > c32max:
        why = "above the largest finite float"
    elif 0 < v < c32min / 2:
        why = "below half the smallest positive float"
    else:
        # a tie: the machine's two binary32 floats around v are equally near
        lo = struct.unpack(">I", struct.pack(">f", float(v)))[0]
        cands = [lo - 1, lo, lo + 1]
        ds = sorted(abs(Fraction(decode(24, 8, c)) - v) for c in cands)
        why = "a tie" if ds[0] == ds[1] and ds[0] != 0 else None
    if why is None:
        bad.append(f"{t}: the machine has one nearest binary32 float")
item("R1 test/HooksFloat.lean litsRefused: each is a tie of two binary32 floats, above the largest finite one, or below half the smallest positive one", n, bad)

# ---- R2: the named formats, and the 27 literals -------------------------------------------

bad = []
for j, i, _, t, g in LITROWS:
    (tf, tv), (gf, gv) = literal(t), gamma_text(g)
    if tf != gf or tf not in FMT:
        bad.append(f"row {j}: {t} is of {tf}, Γ writes {g}")
        continue
    if isinstance(tv, str) or isinstance(gv, str):
        if tv != gv:
            bad.append(f"row {j}: {t} against {g}")
        continue
    # Γ's decimal is a float of the format (it packs and unpacks to itself on the machine) ...
    c, _ = FMT[tf]
    gx = float(gv[1])
    if Fraction(gx) != gv[1] or struct.unpack(">" + c, struct.pack(">" + c, gx))[0] != gx or gv[0] != tv[0]:
        bad.append(f"row {j}: {g} is not a machine float of {tf}")
        continue
    # ... and the one nearest the literal's decimal value
    b = int.from_bytes(struct.pack(">" + c, gx), "big")
    near, strict = nearest_ok(*tf, b, tv[1])
    if not (near and strict):
        bad.append(f"row {j}: {g} is not the one machine float nearest {t}")
    if tf == (53, 11):
        mt = float(LIT.match(t).group(2))
        if Decimal(mt) != Decimal(g.split("p")[0].lstrip("-")):
            bad.append(f"row {j}: the machine reads {t} as {Decimal(mt)}, Γ writes {g}")
item("R2 test/TieE6FloatLiteralsRules.lean litRows: f, F, p24x8 are binary32 and d, D, no suffix, p53x11 binary64, and Γ's datum is the machine float nearest the literal (exact decimal, decimal.Decimal)", len(LITROWS), bad)

# ---- C1, C2: comparisons -------------------------------------------------------------------

def machine_cmp(x, y):
    """(==, <, <=, >, >=) of two machine floats; a binary32 operand is first widened to binary64,
    which holds it exactly, since the machine compares two floats of one format."""
    return (x == y, x < y, x <= y, x > y, x >= y)


EXPECT = {"eq": (True, False, True, False, True), "lt": (False, True, True, False, False),
          "gt": (False, False, False, True, True), "none": (False,) * 5}
bad1, bad2, n1, n2 = [], [], 0, 0
nan_pairs = zero_pairs = inf_pairs = 0
for (a, b), o in C.items():
    x, y = decode(*a), decode(*b)
    same = a[:2] == b[:2]
    if same:
        # compared in their own format: both as binary32 values or both as binary64 values
        n1 += 1
    else:
        n2 += 1
    if machine_cmp(x, y) != EXPECT[o]:
        (bad1 if same else bad2).append(f"p{a[0]}x{a[1]} {a[2]:#x} against p{b[0]}x{b[1]} {b[2]:#x}: "
                                        f"cmpExact {o}, machine (==, <, <=, >, >=) {machine_cmp(x, y)}")
    nan_pairs += x != x or y != y
    zero_pairs += x == 0 and y == 0 and kind(x) != kind(y)
    inf_pairs += isinstance(kind(x), str) and kind(x)[1:] == "inf" and y == y
if min(nan_pairs, zero_pairs, inf_pairs) == 0:
    die("comparison pairs: no NaN, signed-zero or infinity pair")
item(f"C1 KFloat.cmpExact at two floats of one format: equal, less, less-or-equal, greater, greater-or-equal as the machine's, two binary32 floats compared as the binary64 floats of their values (of all {len(C)} pairs, one format or two: {nan_pairs} with a NaN, {zero_pairs} of two zeros of opposite signs, {inf_pairs} with an infinity)", n1, bad1)
item("C2 KFloat.cmpExact at a binary32 and a binary64 float: the machine's comparison after widening the binary32 operand exactly", n2, bad2)

CMPF = {"floatEq": 0, "floatLt": 1, "floatLe": 2, "floatGt": 3, "floatGe": 4}
bad, n = [], 0
for f, args, v in VALS:
    if f not in CMPF and f != "floatIsNaN":
        continue
    if any(a not in CONSTS for a in args) or v not in ("bool true", "bool false"):
        die(f"vals point {f} {args} {v}")
    xs = [decode(*CONSTS[a]) for a in args]
    got = (xs[0] != xs[0]) if f == "floatIsNaN" else machine_cmp(*xs)[CMPF[f]]
    n += 1
    if got != (v == "bool true"):
        bad.append(f"{f} {args}: written {v}, machine {got}")
item("C1, C2 test/HooksFloat.lean vals: the hand-written results of the five comparisons and isNaN", n, bad)

# ---- R4 at p ≥ 2: rounding to nearest, a tie to even ---------------------------------------

ARITH = {"floatAdd": lambda a, b: a + b, "floatSub": lambda a, b: a - b, "floatMul": lambda a, b: a * b,
         "floatDiv": lambda a, b: a / b}
bad, n = [], 0
for f, args, v in VALS:
    if f not in ARITH:
        continue
    if any(a not in CONSTS for a in args) or v not in CONSTS:
        die(f"vals point {f} {args} {v}")
    fmts = {CONSTS[a][:2] for a in args + [v]}
    if len(fmts) != 1:
        die(f"vals point {f} {args} {v}: two formats")
    (p, e), = fmts
    xs = [decode(*CONSTS[a]) for a in args]
    # in binary64 the machine's operation; in binary32 the exact result, which binary64 holds at
    # these points (checked), then the machine's conversion of it to binary32: one rounding
    r = ARITH[f](*xs)
    if (p, e) == (24, 8):
        exact = ARITH[f](*map(Fraction, xs))
        if Fraction(r) != exact:
            die(f"vals point {f} {args}: the exact result is no binary64 float")
        r = struct.unpack(">f", struct.pack(">f", r))[0]
    n += 1
    if struct.pack(">d", r) != struct.pack(">d", decode(*CONSTS[v])):
        bad.append(f"{f} {args}: written {v} = {decode(*CONSTS[v])!r}, machine {r!r}")
item("R4 test/HooksFloat.lean vals, +Float -Float *Float /Float (two of them ties of binary32): the machine's result, rounded to nearest, a tie to even", n, bad)

bad, ties = [], {(24, 8): 0, (53, 11): 0}
for (p, e, nn, d), s in R.items():
    v = Fraction(nn, d)
    got = unpacked(s) if s != "none" else None
    if (p, e) == (53, 11) and nn in SPLIT:
        x = float(SPLIT[nn][0]) + float(SPLIT[nn][1])  # both operands exact, one machine addition
        if any(Fraction(float(t)) != t for t in SPLIT[nn]) or sum(SPLIT[nn]) != nn or d != 1:
            die(f"rounding {nn}: not a sum of two floats")
    elif (p, e) == (53, 11):
        x = float(nn) / float(d)  # both operands exact, one machine division
        if Fraction(float(nn)) != nn or Fraction(float(d)) != d:
            die(f"rounding {nn}/{d}: an operand is no float")
    else:
        # binary32: the machine's conversion of a binary64 value to binary32 is one rounding only
        # where binary64 holds N / D exactly; elsewhere the float is found by its two neighbours
        x = float(nn) / float(d)
        if Fraction(x) == v:
            x = struct.unpack(">f", struct.pack(">f", x))[0]
        else:
            b = int.from_bytes(struct.pack(">f", x), "big")
            cs = [c for c in (b - 1, b, b + 1) if nearest_ok(24, 8, c, v)[0]]
            if len(cs) != 1 or not nearest_ok(24, 8, cs[0], v)[1]:
                die(f"rounding {nn}/{d} to binary32: no single nearest float among the neighbours")
            x = decode(24, 8, cs[0])
    b = int.from_bytes(struct.pack(">" + FMT[(p, e)][0], x), "big")
    ties[(p, e)] += not nearest_ok(p, e, b, v)[1]
    if got != machine_datum(x):
        bad.append(f"tnRound {p} {e} {nn}/{d} = {s}, machine {x!r}")
if min(ties.values()) < 4:
    die(f"{ties} ties among the roundings")
item(f"R4 KFloat.tnRound (the rounding of the formats with a field of 1) at (24, 8) and (53, 11): the machine's rounding of N / D, one division or addition at binary64, at binary32 one conversion where binary64 holds N / D and elsewhere the float no neighbour of which is as near ({ties[(24, 8)]} ties of binary32, {ties[(53, 11)]} of binary64)", len(R), bad)

# `nearest?` (the rounding of the operations at a format with a model) has a value where the exact
# value is not zero, at most the largest finite float, and rounds to a nonzero float
bad, ties, nones = [], {(24, 8): 0, (53, 11): 0}, 0
for (p, e, a, q), s in NR.items():
    v = Fraction(a) * Fraction(2) ** q
    if (p, e) == (53, 11) and a in SPLIT and q == 0:
        x = float(SPLIT[a][0]) + float(SPLIT[a][1])  # one machine addition
    else:
        if Fraction(float(a)) != a:
            die(f"nearest? {a}: no float")
        x = math.ldexp(float(a), q)  # a scaling by a power of two: one rounding, none where exact
        if (p, e) == (24, 8):
            if Fraction(x) != v:
                die(f"nearest? {a}·2^{q}: binary64 does not hold it")
            x = struct.unpack(">f", struct.pack(">f", x))[0]  # one machine conversion
    want = None if x == 0 else machine_datum(x)
    got = None if s == "none" else unpacked(s)
    nones += want is None
    if want is not None:
        b = int.from_bytes(struct.pack(">" + FMT[(p, e)][0], x), "big")
        ties[(p, e)] += not nearest_ok(p, e, b, v)[1]
    if got != want:
        bad.append(f"nearest? p{p}x{e} {a}·2^{q} = {s}, machine {x!r}")
if min(ties.values()) < 4 or nones < 4:
    die(f"nearest?: {ties} ties, {nones} roundings to zero")
item(f"R4 KFloat.nearest? at (24, 8) and (53, 11): the machine's rounding of a·2^q ({ties[(24, 8)]} ties of binary32, {ties[(53, 11)]} of binary64; no value at the {nones} the machine rounds to zero)", len(NR), bad)

if failures:
    print(f"float-ieee-machine: {len(failures)} item(s) differ")
    sys.exit(1)
print("float-ieee-machine: every item matched this machine's binary32 and binary64 floats")
