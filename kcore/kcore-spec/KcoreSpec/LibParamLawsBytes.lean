import KcoreSpec.LibParamLaws

/-! # LibParamLawsBytes
Ground-value laws for the pure StringBuffer operations, Bytes conversions, and Int2BytesNoLen.
-/

set_option autoImplicit false

namespace KCore

/-- The injected String in STRING-BUFFER-IN-K. StringBuffer is registry sort 27. -/
def stringBufferV (cs : List Char) : GroundTerm := .inj Srt.string 27 (strV cs)

/-- The pure contents equations for STRING-BUFFER-IN-K. Reading a buffer copies its contents. -/
structure StringBufferLaws (H : HookParams) : Prop where
  /-- The new buffer contains the empty string (domains.md:1945–1946,1964). -/
  empty : H.app 294 [] = some (stringBufferV [])
  /-- Appending a string concatenates it to the buffer's contents (domains.md:1947–1948,1963). -/
  append : ∀ cs suffix, H.app 295 [stringBufferV cs, strV suffix] = some (stringBufferV (cs ++ suffix))
  /-- Copying an injected string out of a buffer returns its contents (domains.md:1949–1951,1965). -/
  copy : ∀ cs, H.app 296 [stringBufferV cs] = some (strV cs)

/-- One pair of hexadecimal digits per byte, high nibble first. The text leaves letter case open. -/
inductive HexBytes : List Char → List Char → Prop where
  | nil : HexBytes [] []
  | cons {b hi lo : Char} {bs digits : List Char}
      (high : hi = (b.toNat / 16).digitChar ∨ hi = (b.toNat / 16).digitChar.toUpper)
      (low : lo = (b.toNat % 16).digitChar ∨ lo = (b.toNat % 16).digitChar.toUpper)
      (tail : HexBytes bs digits) : HexBytes (b :: bs) (hi :: lo :: digits)

/-- The conversions between Bytes and String on KCore's byte and code-point carriers. -/
structure BytesConvLaws (H : HookParams) : Prop where
  /-- Copying bytes into a string preserves each byte's code point (domains.md:2087–2094). -/
  bytes2String : ∀ (bs : List Char), (∀ c ∈ bs, c.toNat < 256) → H.app 307 [bytesV bs] = some (strV bs)
  /-- Each byte has its two-digit hexadecimal encoding (domains.md:2089–2095). -/
  bytes2Hex : ∀ (bs : List Char), (∀ c ∈ bs, c.toNat < 256) → ∃ digits,
    H.app 308 [bytesV bs] = some (strV digits) ∧ HexBytes bs digits
  /-- String2Bytes returns Bytes for every string and copies its contents when each code point fits a byte
  (domains.md:2087–2096). -/
  string2Bytes : ∀ cs, ∃ bs, H.app 309 [strV cs] = some (bytesV bs) ∧
    (∀ c ∈ bs, c.toNat < 256) ∧ ((∀ c ∈ cs, c.toNat < 256) → bs = cs)

/-- Ground application of Int2BytesNoLen at one of the two byte orders and signednesses. -/
def int2BytesNoLenApp (H : HookParams) (i : Int) (bigEndian signed : Bool) : Option GroundTerm :=
  H.app 306 [int i, .ctor (if bigEndian then bigEndianBytes else littleEndianBytes) [],
    .ctor (if signed then signedBytes else unsignedBytes) []]

/-- The BYTES equations for Int2BytesNoLen, using the length variant's two's-complement bytes. -/
structure Int2BytesLaws (H : HookParams) : Prop where
  /-- Zero gives the empty byte array (domains.md:2250–2251). -/
  zero : ∀ be signed, int2BytesNoLenApp H 0 be signed = some (bytesV [])
  /-- A positive unsigned integer needs one bit through its highest set bit (domains.md:2065–2072,2252–2253). -/
  unsignedPos : ∀ (i : Int) be, 0 < i → int2BytesNoLenApp H i be false =
    (KBytes.ofInt ((i.toNat.log2 + 8) / 8 : Nat) i be).map bytesV
  /-- A positive signed integer also needs a sign bit (domains.md:2065–2072,2254–2255). -/
  signedPos : ∀ (i : Int) be, 0 < i → int2BytesNoLenApp H i be true =
    (KBytes.ofInt ((i.toNat.log2 + 9) / 8 : Nat) i be).map bytesV
  /-- Below −1 the length counts the significant bits of the complement and a sign bit
  (domains.md:2065–2072,2256–2257). -/
  signedNeg : ∀ (i : Int) be, i < -1 → int2BytesNoLenApp H i be true =
    (KBytes.ofInt (((-i - 1).toNat.log2 + 9) / 8 : Nat) i be).map bytesV
  /-- Signed −1 gives one byte of all ones (domains.md:2065–2072,2258–2259). -/
  signedNegOne : ∀ be, int2BytesNoLenApp H (-1) be true = (KBytes.ofInt 1 (-1) be).map bytesV

/-- The unconditional StringBuffer and Bytes laws. -/
def BytesParamLaws (H : HookParams) : Prop := StringBufferLaws H ∧ BytesConvLaws H ∧ Int2BytesLaws H

/-- At negative unsigned inputs the length-bound reading requires enough bytes for the magnitude
(domains.md:2077–2079, kk:t444-int2bytes-nolen-unsigned-negative (5)). -/
def Int2BytesLengthBound (H : HookParams) : Prop :=
  ∀ (i : Int) be, i < 0 → ∃ bs, int2BytesNoLenApp H i be false = some (bytesV bs) ∧
    (∀ c ∈ bs, c.toNat < 256) ∧ (i.natAbs.log2 + 8) / 8 ≤ bs.length

/-- Catalogue key of the separate length-bound predicate (domains.md:2077–2079). -/
def Int2BytesLengthBound.key : String := "kk:t444-int2bytes-nolen-unsigned-negative#length-bound"

end KCore
