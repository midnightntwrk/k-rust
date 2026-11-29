import KcoreSpec.LibParamLawsBytes

open KCore

example : regSymNames[297]? =
    some "LbldecodeBytes'LParUndsCommUndsRParUnds'BYTES-STRING-ENCODE'Unds'String'Unds'String'Unds'Bytes" := by
  decide +kernel

private def valid (encoding : String) (bs : List Nat) :=
  decodeBytesValid encoding (bs.map Char.ofNat)

example : valid "UTF-8" [0xc2, 0x41, 0x42] = some false ∧
    valid "UTF-8" [0xef, 0xbf, 0xbd, 0x41] = some true ∧
    valid "UTF-16LE" [0, 0xd8, 0x41, 0] = some false ∧
    valid "UTF-16LE" [0, 0xd8, 0, 0xdc] = some true ∧
    valid "UTF-16BE" [0, 0x41, 0] = some false ∧
    valid "UTF-32BE" [0, 0x11, 0, 0] = some false ∧
    valid "UTF-32LE" [0xff, 0xff, 0x10, 0] = some true ∧
    valid "UTF-32LE" [0x41, 0, 0] = some false := by decide +kernel

/-- The LE/Signed witness uses the same byte order with and without a length. -/
example : let me := GroundTerm.ctor 999 []
    let biased := GroundTerm.ctor 1000 []
    bytesWitness.app int2Bytes [int 2, int 0x6162, me] = some (bytesV ['b', 'a']) ∧
    bytesWitness.app 306 [int 0x6162, me, biased] = some (bytesV ['b', 'a']) ∧
    bytesWitness.app bytes2Int [bytesV ['b', 'a'], me, biased] = some (int 0x6162) ∧
    bytesWitness.app bytes2Int [bytesV [Char.ofNat 128], me, biased] = some (int (-128)) := by
  decide +kernel

#check (bytesParamLaws_witness : BytesParamLaws bytesWitness)
#check (int2BytesLengthBound_witness : Int2BytesLengthBound bytesWitness)
#check (exists_bytesParamLaws_lengthBound : ∃ H : HookParams, BytesParamLaws H ∧ Int2BytesLengthBound H)
#check (not_bytesParamLaws_none : ¬ BytesParamLaws HookParams.none)

#print axioms bytesParamLaws_witness
#print axioms int2BytesLengthBound_witness
#print axioms exists_bytesParamLaws_lengthBound
#print axioms not_bytesParamLaws_none
