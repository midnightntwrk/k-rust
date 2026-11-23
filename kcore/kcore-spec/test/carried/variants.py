"""Variants of test/place/peano.kore (KRS's native KORE of peano, whose user sentences carry
`Source(src/lib.rs)`) with sentences no part of Γ reads, for test/carried.sh. Usage: variants.py TEXT OUTDIR

Writes OUTDIR/NAME.kore for each variant, the sentences added before the user module's end:
  carried    a claim, a lemma written in the user's file (`simplification`, `Source(src/lib.rs)`),
             a macro symbol's declaration (result sort Nat, which has a value) and its `functional`
             axiom: each of a form the definition carries as written (`CarriedForm`)
  unplaced   the same lemma without a `Source`, or with a K installation's builtin file's (kinst):
             carried all the same, since a place states nothing (Parse.carriedIn reads a lemma by
             its content: no sentence of the library's or the KERNEL text, no selector-inverse
             lemma `emit` writes beside its projection's selector-domain axiom)
  extra      a second copy of the text's first selector-inverse lemma (a projection's, beside its
             selector-domain axiom): a lemma `emit` writes from its own data, so not carried
             whatever its place (Parse.carriedIn, by content); `emit` writes it once, so the text
             holds a sentence `emit` does not write back while every emitted sentence is in the text
  valueless  a macro symbol's declaration and `functional` axiom whose result sort is no sort of the
             definition: carried, and of no carried form (no value of the sort is known)
"""
import os, sys

SRC = "org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(src/lib.rs)\")"
CLAIM = "  claim{} \\implies{SortGeneratedTopCell{}}(\\top{SortGeneratedTopCell{}}(), \\top{SortGeneratedTopCell{}}()) []"
LEMMA = ("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortInt{}, R}(Lbl'UndsPlus'Int'Unds'{}(VarX:SortInt{}, "
         "\\dv{SortInt{}}(\"0\")), \\and{SortInt{}}(VarX:SortInt{}, \\top{SortInt{}}()))) [%s]")
MACRO = "  symbol LblzeroAlias{}() : Sort%s{} [alias'Kywd'{}(), functional{}(), macro{}(), " + SRC + "]"
MFUN = ("  axiom{R} \\exists{R}(Val:Sort%s{}, \\equals{Sort%s{}, R}(Val:Sort%s{}, LblzeroAlias{}())) "
        "[functional{}()]")

text = open(sys.argv[1]).read()
out = sys.argv[2]
os.makedirs(out, exist_ok=True)
lines = text.split("\n")
mend = max(i for i, l in enumerate(lines) if l.startswith("endmodule"))

def write(name, added):
    open(os.path.join(out, name + ".kore"), "w").write("\n".join(lines[:mend] + added + lines[mend:]))

write("carried", [CLAIM, LEMMA % ("simplification{}(), " + SRC), MACRO % "Nat", MFUN % ("Nat", "Nat", "Nat")])
# the first selector-inverse lemma of the user module: its lines from `  axiom` to the attribute
# list's close
mstart = max(i for i in range(mend) if lines[i].startswith("module "))
start = next(i for i in range(mstart, mend) if ".selector-inverse" in lines[i])
first = max(j for j in range(start) if lines[j].startswith("  axiom"))
last = next(j for j in range(start, mend) if lines[j].strip() == "]")
write("extra", lines[first:last + 1])
write("unplaced", [LEMMA % "simplification{}()"])
write("kinst", [LEMMA % ("simplification{}(), " + SRC.replace("src/lib.rs", "/k/include/kframework/builtin/domains.md"))])
write("valueless", [MACRO % "Nope", MFUN % ("Nope", "Nope", "Nope")])
