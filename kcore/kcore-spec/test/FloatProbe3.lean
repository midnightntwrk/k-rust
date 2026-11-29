/- Run with `lake env lean test/FloatProbe3.lean`. Case numbers match evidence-float3-cases.k.
   The runner looks up registry hooks and calls KCore.hook on ground arguments. An absent
   registry key denotes a parameter. An interpreted hook can also return none at a silent
   point. The extra literal-reader column for String2Float evaluates Parse.floatLit? on the
   actual string, independently of the parameter. Hex numbers are IEEE interchange bits. -/
import KcoreSpec.Parse
import KcoreSpec.Hooks

namespace KCore.FloatProbe3

abbrev Result := Option GroundTerm

private def call (name : String) (args : List Result) : Result := do
  let f ← regHookOf name
  let vs ← args.mapM id
  (hook f vs).join

private def lit (s : String) : Result :=
  (Parse.floatLit? s).map (.dv Srt.float)

private def integer (n : Int) : Result := some (int n)
private def str (s : String) : Result := some (.dv Srt.string (.tok s))
private def eb (p : Nat) := if p == 24 then 8 else 11
private def suffix (p : Nat) := s!"p{p}x{eb p}"
private def atom (p : Nat) (s : String) := lit (s ++ (if p == 24 then "f" else ""))
private def fmtArgs (p : Nat) := [integer p, integer (eb p)]
private def num (p : Nat) (n : Int) := call "FLOAT.int2float" (integer n :: fmtArgs p)
private def top (p : Nat) := call "FLOAT.maxValue" (fmtArgs p)
private def topInt (p : Nat) : Nat := (2^p - 1) * 2^(2^(eb p - 1) - p)
private def tinyBody (p : Nat) := if p == 24 then "1.40129846e-45" else "4.9406564584124654e-324"
private def tiny (p : Nat) := atom p (tinyBody p)
private def normalMin (p : Nat) := atom p (if p == 24 then "1.17549435e-38" else "2.2250738585072014e-308")
private def lastSub (p : Nat) := atom p (if p == 24 then "1.17549421e-38" else "2.2250738585072009e-308")

private def operand (id p : Nat) : Result :=
  match id with
  | 401 => num p 1
  | 402 => num p 100
  | 403 => atom p "1.0e22"
  | 404 => num p 85
  | 405 => num p 95
  | 406 => atom p "1.25"
  | 407 => tiny p
  | 408 => top p
  | 409 => atom p "NaN"
  | 410 => atom p "Infinity"
  | 411 => atom p "-Infinity"
  | 412 => atom p "-0.0"
  | _ => none

private def spelling (id p : Nat) (format : Option String) : Result :=
  match format with
  | none => call "STRING.float2string" [operand id p]
  | some s => call "STRING.floatFormat" [operand id p, str s]

private def readBack (id p : Nat) := call "KEQUAL.eq"
  [call "STRING.string2float" [spelling id p none], operand id p]

private def decimal (id p : Nat) : String :=
  let intText (n : Nat) := toString n ++ ".0"
  let body := match id with
    | 501 => intText (topInt p)
    | 502 => intText (topInt p + 1)
    | 503 => intText (2 ^ (2 ^ (eb p - 1)))
    | 504 => tinyBody p
    | 505 => if p == 24 then "1.0e-46" else "1.0e-325"
    | 518 => intText (2^63)
    | 519 => intText (2^64)
    | _ => ""
  body ++ suffix p

private def wide (p : Nat) (i : Int) :=
  lit (toString i ++ ".0" ++ (if p == 24 then "" else "p113x15"))

private def sample (id p : Nat) : Result :=
  let tie : Int := 2^p + 1
  let other : Int := 2^(p+1) + 1
  let roundWide (i : Int) := call "FLOAT.round" (wide p i :: fmtArgs p)
  let bin (op : String) (a b : Result) := call op [a, b]
  let neg (x : Result) := call "FLOAT.neg" [x]
  let toInt (x : Result) := call "FLOAT.float2int" [x]
  match id with
  | 101 => num p tie
  | 102 => num p (-tie)
  | 103 => num p other
  | 104 => roundWide tie
  | 105 => roundWide (-tie)
  | 106 => roundWide other
  | 107 => bin "FLOAT.add" (num p (2^p)) (num p 1)
  | 108 => bin "FLOAT.mul" (num p (2^(p-1) + 1)) (num p 3)
  | 201 => tiny p
  | 202 => lastSub p
  | 203 => bin "FLOAT.div" (normalMin p) (num p (2^(p-1)))
  | 204 => bin "FLOAT.sub" (normalMin p) (tiny p)
  | 205 => bin "FLOAT.add" (tiny p) (tiny p)
  | 206 => bin "FLOAT.div" (bin "FLOAT.mul" (tiny p) (num p 3)) (num p 2)
  | 207 => call "FLOAT.minValue" (fmtArgs p)
  | 301 => bin "FLOAT.mul" (top p) (num p 2)
  | 302 => bin "FLOAT.mul" (neg (top p)) (num p 2)
  | 303 => bin "FLOAT.div" (tiny p) (num p 2)
  | 304 => bin "FLOAT.div" (neg (tiny p)) (num p 2)
  | 305 => bin "FLOAT.div" (tiny p) (num p 3)
  | 306 => bin "FLOAT.div" (neg (tiny p)) (num p 3)
  | 501 | 502 | 503 | 504 | 505 | 518 | 519 => call "STRING.string2float" [str (decimal id p)]
  | 506 => num p (topInt p)
  | 507 => num p (topInt p + 1)
  | 508 => num p (2^(2^(eb p - 1)))
  | 509 => toInt (top p)
  | 510 => toInt (tiny p)
  | 511 => toInt (operand 410 p)
  | 512 => toInt (operand 411 p)
  | 513 => toInt (operand 409 p)
  | 514 => toInt (num p (2^63))
  | 515 => toInt (num p (2^64))
  | 516 => num p (2^63)
  | 517 => num p (2^64)
  | 520 => num p 0
  | 522 => toInt (call "STRING.string2float" [str (decimal 503 p)])
  | 524 => lit (decimal 503 p)
  | 525 => lit (decimal 505 p)
  | 526 => toInt (num p (topInt p + 1))
  | 527 => toInt (lit (decimal 505 p))
  | _ => none

private def bounds (id p : Nat) : Result × Result :=
  let large := sample 503 p
  let small := sample 505 p
  if id == 521 then
    (call "FLOAT.gt" [large, top p], call "FLOAT.eq" [large, operand 410 p])
  else
    (call "FLOAT.lt" [num p 0, small], call "FLOAT.lt" [small, tiny p])

private def bits : Result → Option Nat
  | some (.dv _ (.float _ _ b)) => some b
  | _ => none

private def display : Result → String
  | none => "none"
  | some (.dv _ (.float _ _ b)) => "0x" ++ String.ofList (Nat.toDigits 16 b)
  | some (.dv _ (.int i)) => toString i
  | some (.dv _ (.tok s)) => reprStr s
  | some (.dv _ (.bool b)) => toString b
  | _ => "unexpected ground term"

private def stringCases := [501,502,503,504,505,518,519]
private def run : IO Unit := do
  for p in [24,53] do
    for (first, count) in [(101,8),(201,7),(301,6),(401,12),(501,27)] do
      for n in List.range count do
        let id := first + n
        let label := s!"{id} {suffix p}"
        if first == 401 then
          for format in [none, some "%.0RNe", some "%.1Rf"] do
            IO.println s!"{label} {format.getD "unary"} {display (spelling id p format)}"
          IO.println s!"{label} readBack {display (readBack id p)}"
        else if id == 521 || id == 523 then
          let (a,b) := bounds id p
          IO.println s!"{label} {display a}, {display b}"
        else
          let result := sample id p
          let extra := if stringCases.contains id then s!"  literal {display (lit (decimal id p))}"
            else if first == 301 then s!"  sign {display (call "FLOAT.sign" [result])}"
            else ""
          IO.println s!"{label} {display result}{extra}"

#eval run

-- Pin which names have no interpreted entry. These hooks remain parameters for every argument.
example : ["STRING.float2string", "STRING.floatFormat", "STRING.string2float", "FLOAT.float2int",
    "FLOAT.sign"].map regHookOf = [none, none, none, none, none] := by decide +kernel

private def subBits (p : Nat) := (List.range 7).map fun n => bits (sample (201+n) p)
example : subBits 24 = [some 1, some 0x7fffff, some 1, some 0x7fffff, some 2, some 2, some 1] := by decide +kernel
example : subBits 53 = [some 1, some 0xfffffffffffff, some 1, some 0xfffffffffffff, some 2, some 2, some 1] := by decide +kernel

private def roundedArithmetic (p : Nat) := [107,108,301,302,303,304,305,306].map fun id => bits (sample id p)
example : roundedArithmetic 24 = [0x4b800000, 0x4bc00002, 0x7f800000, 0xff800000,
    0, 0x80000000, 0, 0x80000000].map some := by decide +kernel
example : roundedArithmetic 53 = [0x4340000000000000, 0x4348000000000002, 0x7ff0000000000000,
    0xfff0000000000000, 0, 0x8000000000000000, 0, 0x8000000000000000].map some := by decide +kernel
example : sample 520 24 = none ∧ sample 520 53 = none := by decide +kernel

-- The narrowings and integer conversions round the same exact values.
private def roundedConversions (p : Nat) := [101,102,103,104,105,106,507,508].map fun id => bits (sample id p)
example : roundedConversions 24 = [0x4b800000, 0xcb800000, 0x4c000000, 0x4b800000, 0xcb800000,
    0x4c000000, 0x7f7fffff, 0x7f800000].map some := by decide +kernel
example : roundedConversions 53 = [0x4340000000000000, 0xc340000000000000, 0x4350000000000000,
    0x4340000000000000, 0xc340000000000000, 0x4350000000000000, 0x7fefffffffffffff,
    0x7ff0000000000000].map some := by decide +kernel

-- Each wide literal reaches FLOAT.round, including the binary128 source at P=53.
example : [24,53].all (fun p => ([2^p + 1, -(2^p + 1), 2^(p+1) + 1] : List Int).all
    fun n => (wide p n).isSome) = true := by decide +kernel

private def finiteEdges (p : Nat) := [506,516,517].map fun id => bits (sample id p)
example : finiteEdges 24 = [some 0x7f7fffff, some 0x5f000000, some 0x5f800000] := by decide +kernel
example : finiteEdges 53 = [some 0x7fefffffffffffff, some 0x43e0000000000000, some 0x43f0000000000000] := by decide +kernel

-- Case 503 (2^128 at p24, 2^1024 at p53) is past the overflow midpoint above MAX: the literal
-- reads as +infinity (float-literal-above-range, overflow-to-infinity).
private def readerEdges (p : Nat) := stringCases.map fun id => bits (lit (decimal id p))
example : readerEdges 24 = [some 0x7f7fffff, some 0x7f7fffff, some 0x7f800000, some 1, some 0, some 0x5f000000,
    some 0x5f800000] := by decide +kernel
example : readerEdges 53 = [some 0x7fefffffffffffff, some 0x7fefffffffffffff, some 0x7ff0000000000000, some 1, some 0, some 0x43e0000000000000,
    some 0x43f0000000000000] := by decide +kernel

example : bits (operand 412 24) = some 0x80000000 ∧ bits (operand 412 53) = some 0x8000000000000000 := by decide +kernel
example : [24,53].all (fun p => (List.range 12).all fun n => (operand (401+n) p).isSome) = true := by decide +kernel

end KCore.FloatProbe3
