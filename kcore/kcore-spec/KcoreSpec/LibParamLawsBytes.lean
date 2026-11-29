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

/-- UTF-16 needs whole code units and pairs each high surrogate with a low surrogate. -/
private def validUTF16 (be : Bool) (lowExpected : Bool) : List Char → Bool
  | [] => !lowExpected
  | a :: b :: bs =>
    let u := KBytes.toInt [a, b] be false
    let high := decide (0xd800 ≤ u ∧ u < 0xdc00)
    let low := decide (0xdc00 ≤ u ∧ u < 0xe000)
    low == lowExpected && validUTF16 be high bs
  | [_] => false

/-- UTF-32 needs whole code units whose values are Unicode scalar values. -/
private def validUTF32 (be : Bool) : List Char → Bool
  | [] => true
  | a :: b :: c :: d :: bs =>
    let u := KBytes.toInt [a, b, c, d] be false
    decide (u < 0xd800 ∨ (0xe000 ≤ u ∧ u ≤ 0x10ffff)) && validUTF32 be bs
  | _ => false

/-- Validity in each named encoding. An unlisted encoding lies outside these two rows. -/
def decodeBytesValid (encoding : String) (bs : List Char) : Option Bool :=
  match encoding with
  | "UTF-8" => some (ByteArray.mk (bs.map (fun c => c.toNat.toUInt8)).toArray).validateUTF8
  | "UTF-16BE" => some (validUTF16 true false bs)
  | "UTF-16LE" => some (validUTF16 false false bs)
  | "UTF-32BE" => some (validUTF32 true bs)
  | "UTF-32LE" => some (validUTF32 false bs)
  | _ => none

/-- The conversions between Bytes and String on KCore's byte and code-point carriers. -/
structure BytesConvLaws (H : HookParams) : Prop where
  /-- Ill-formed sequences and trailing partial code units have no decoding. -/
  decodeInvalid : ∀ encoding bs, (∀ c ∈ bs, c.toNat < 256) →
    decodeBytesValid encoding bs = some false →
    H.app 297 [strV encoding.toList, bytesV bs] = none
  /-- Bytes2String returns a String for every Bytes value (domains.md:2087–2094).
  K's text leaves the encoding unspecified, and no catalogue entry has ruled on it yet. -/
  bytes2String : ∀ (bs : List Char), (∀ c ∈ bs, c.toNat < 256) → ∃ cs,
    H.app 307 [bytesV bs] = some (strV cs)
  /-- Each byte has its two-digit hexadecimal encoding (domains.md:2089–2095). -/
  bytes2Hex : ∀ (bs : List Char), (∀ c ∈ bs, c.toNat < 256) → ∃ digits,
    H.app 308 [bytesV bs] = some (strV digits) ∧ HexBytes bs digits
  /-- String2Bytes returns a Bytes value for every String (domains.md:2087–2096).
  K's text leaves the encoding unspecified, and no catalogue entry has ruled on it yet. -/
  string2Bytes : ∀ cs, ∃ bs, H.app 309 [strV cs] = some (bytesV bs) ∧
    ∀ c ∈ bs, c.toNat < 256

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

/-- A foreign enum value has one treatment throughout the three conversions (t495).
The two functions choose its byte order and signedness. Each built-in value keeps its own treatment. -/
def BytesEnumLaws (H : HookParams) : Prop :=
  ∀ c : Semantics, ∃ (foreignEndian foreignSigned : GroundTerm → Bool),
    let be e := (asEndian e).getD (foreignEndian e)
    let sg s := (asSigned s).getD (foreignSigned s)
    (∀ (bs : List Char) e s, (∀ ch ∈ bs, ch.toNat < 256) →
      c.sortOf e = some Srt.endianness → c.sortOf s = some Srt.signedness →
      (asEndian e = none ∨ asSigned s = none) →
      H.app bytes2Int [bytesV bs, e, s] = some (int (KBytes.toInt bs (be e) (sg s)))) ∧
    (∀ l i e, c.sortOf e = some Srt.endianness → asEndian e = none →
      H.app int2Bytes [int l, int i, e] =
        ((KBytes.ofInt l i (be e)).map bytesV).or
          (H.app int2Bytes [int l, int i, .ctor (if be e then bigEndianBytes else littleEndianBytes) []])) ∧
    (∀ i e s, c.sortOf e = some Srt.endianness → c.sortOf s = some Srt.signedness →
      H.app 306 [int i, e, s] = int2BytesNoLenApp H i (be e) (sg s))

def BytesParamLaws (H : HookParams) : Prop :=
  StringBufferLaws H ∧ BytesConvLaws H ∧ Int2BytesLaws H ∧ BytesEnumLaws H

/-- At negative unsigned inputs the length-bound reading requires enough bytes for the magnitude
(domains.md:2077–2079, kk:t444-int2bytes-nolen-unsigned-negative (5)). -/
def Int2BytesLengthBound (H : HookParams) : Prop :=
  ∀ (i : Int) be, i < 0 → ∃ bs, int2BytesNoLenApp H i be false = some (bytesV bs) ∧
    (∀ c ∈ bs, c.toNat < 256) ∧ (i.natAbs.log2 + 8) / 8 ≤ bs.length

/-- Catalogue key of the separate length-bound predicate (domains.md:2077–2079). -/
def Int2BytesLengthBound.key : String := "kk:t444-int2bytes-nolen-unsigned-negative#length-bound"

private def hexDigits (bs : List Char) : List Char :=
  bs.flatMap fun c => [(c.toNat / 16).digitChar, (c.toNat % 16).digitChar]

private theorem hexDigits_spec (bs : List Char) : HexBytes bs (hexDigits bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .cons (.inl rfl) (.inl rfl) ih

private def intBytesValue (i : Int) (be signed : Bool) : Option GroundTerm :=
  if i = 0 then some (bytesV [])
  else
    let width := if i < 0 then ((-i - 1).toNat.log2 + 9) / 8
      else if signed then (i.toNat.log2 + 9) / 8 else (i.toNat.log2 + 8) / 8
    (KBytes.ofInt width i be).map bytesV

/-- A consistency witness only. No default mode reads it, and it chooses no answer for the text.
At negative unsigned inputs it uses the signed encoding (kk:t444-int2bytes-nolen-unsigned-negative (6)). -/
def bytesWitness : HookParams where
  app f vs := match f, vs with
    | 294, [] => some (stringBufferV [])
    | 295, [.inj Srt.string 27 (.dv Srt.string (.tok s)), .dv Srt.string (.tok t)] =>
      some (stringBufferV (s.toList ++ t.toList))
    | 296, [.inj Srt.string 27 (.dv Srt.string (.tok s))] => some (.dv Srt.string (.tok s))
    | bytes2Int, [.dv Srt.bytes (.tok b), e, s] =>
      some (int (KBytes.toInt b.toList ((asEndian e).getD false) ((asSigned s).getD true)))
    | int2Bytes, [.dv Srt.int (.int l), .dv Srt.int (.int i), e] =>
      some (bytesV ((KBytes.ofInt l i ((asEndian e).getD false)).getD []))
    | 306, [.dv Srt.int (.int i), e, s] =>
      intBytesValue i ((asEndian e).getD false) ((asSigned s).getD true)
    | 307, [.dv Srt.bytes (.tok b)] => some (.dv Srt.string (.tok b))
    | 308, [.dv Srt.bytes (.tok b)] => some (strV (hexDigits b.toList))
    | 309, [.dv Srt.string (.tok s)] =>
      some (bytesV (if ∀ c ∈ s.toList, c.toNat < 256 then s.toList else []))
    | _, _ => HookParams.lib.app f vs

private theorem stringBufferLaws_witness : StringBufferLaws bytesWitness where
  empty := rfl
  append cs suffix := by
    change some (stringBufferV ((String.ofList cs).toList ++ (String.ofList suffix).toList)) = _
    simp
  copy _ := rfl

private theorem bytesConvLaws_witness : BytesConvLaws bytesWitness where
  decodeInvalid _ _ _ _ := rfl
  bytes2String bs _ := ⟨bs, rfl⟩
  bytes2Hex bs _ := by
    refine ⟨hexDigits bs, ?_, hexDigits_spec bs⟩
    change some (strV (hexDigits (String.ofList bs).toList)) = _
    simp
  string2Bytes cs := by
    change ∃ bs, some (bytesV (if ∀ c ∈ (String.ofList cs).toList, c.toNat < 256
      then (String.ofList cs).toList else [])) = some (bytesV bs) ∧ _
    rw [String.toList_ofList]
    by_cases h : ∀ c ∈ cs, c.toNat < 256
    · exact ⟨cs, by rw [ite_eq_left h], h⟩
    · exact ⟨[], by rw [ite_eq_right h], by simp⟩

private theorem int2BytesNoLenApp_witness (i : Int) (be signed : Bool) :
    int2BytesNoLenApp bytesWitness i be signed = intBytesValue i be signed := by
  cases be <;> cases signed <;> rfl

private theorem int2BytesLaws_witness : Int2BytesLaws bytesWitness where
  zero be signed := by rw [int2BytesNoLenApp_witness]; rfl
  unsignedPos i be h := by
    simp [int2BytesNoLenApp_witness, intBytesValue, Int.ne_of_gt h, Int.not_lt_of_ge (Int.le_of_lt h)]
  signedPos i be h := by
    simp [int2BytesNoLenApp_witness, intBytesValue, Int.ne_of_gt h, Int.not_lt_of_ge (Int.le_of_lt h)]
  signedNeg i be h := by
    have hn : i < 0 := by omega
    simp [int2BytesNoLenApp_witness, intBytesValue, Int.ne_of_lt hn, hn]
  signedNegOne be := by rw [int2BytesNoLenApp_witness]; rfl

/-- The witness satisfies the unconditional laws for all three families. -/
private theorem bytesEnumLaws_witness : BytesEnumLaws bytesWitness := by
  intro c
  refine ⟨fun _ => false, fun _ => true, ?_, ?_, ?_⟩
  · intro bs e s _ _ _ _
    change some (int (KBytes.toInt (String.ofList bs).toList _ _)) = _
    rw [String.toList_ofList]
  · intro l i e _ he
    change some (bytesV ((KBytes.ofInt l i ((asEndian e).getD false)).getD [])) =
      ((KBytes.ofInt l i ((asEndian e).getD false)).map bytesV).or
        (bytesWitness.app int2Bytes [int l, int i, .ctor (if (asEndian e).getD false then bigEndianBytes else littleEndianBytes) []])
    rw [he]
    change some (bytesV ((KBytes.ofInt l i false).getD [])) =
      ((KBytes.ofInt l i false).map bytesV).or (some (bytesV ((KBytes.ofInt l i false).getD [])))
    cases KBytes.ofInt l i false <;> rfl
  · intro i e s _ _
    exact (int2BytesNoLenApp_witness i ((asEndian e).getD false) ((asSigned s).getD true)).symm

theorem bytesParamLaws_witness : BytesParamLaws bytesWitness :=
  ⟨stringBufferLaws_witness, bytesConvLaws_witness, int2BytesLaws_witness, bytesEnumLaws_witness⟩

private theorem ofInt_width (width : Nat) (i : Int) (be : Bool) :
    ∃ bs, KBytes.ofInt width i be = some bs ∧ bs.length = width := by
  cases be <;> simp [KBytes.ofInt]

/-- The signed encoding used by the witness also meets the length-bound reading at every negative
unsigned input (domains.md:2077–2079). -/
theorem int2BytesLengthBound_witness : Int2BytesLengthBound bytesWitness := by
  intro i be hi
  let n := (-i - 1).toNat
  obtain ⟨bs, hbytes, hlen⟩ := ofInt_width ((n.log2 + 9) / 8) i be
  refine ⟨bs, ?_, KBytes.ofInt_lt hbytes, ?_⟩
  · simpa [int2BytesNoLenApp_witness, intBytesValue, hi, Int.ne_of_lt hi, n] using
      congrArg (Option.map bytesV) hbytes
  · have habs : i.natAbs = n + 1 := by dsimp [n]; omega
    have hlog : (n + 1).log2 < n.log2 + 1 + 1 := by
      apply (Nat.log2_lt (Nat.succ_ne_zero n)).2
      rw [Nat.pow_succ]
      have := Nat.lt_log2_self (n := n)
      omega
    rw [hlen, habs]
    omega

/-- One interpretation satisfies the unconditional laws and the separately keyed length bound together. -/
theorem exists_bytesParamLaws_lengthBound : ∃ H, BytesParamLaws H ∧ Int2BytesLengthBound H :=
  ⟨bytesWitness, bytesParamLaws_witness, int2BytesLengthBound_witness⟩

/-- The empty buffer must have a value. The everywhere-undefined interpretation fails on that call. -/
theorem not_bytesParamLaws_none : ¬ BytesParamLaws HookParams.none := by
  intro h
  cases h.1.empty

end KCore
