import KcoreSpec.LibParamLawsBytes

open KCore

#check (bytesParamLaws_witness : BytesParamLaws bytesWitness)
#check (int2BytesLengthBound_witness : Int2BytesLengthBound bytesWitness)
#check (exists_bytesParamLaws_lengthBound : ∃ H : HookParams, BytesParamLaws H ∧ Int2BytesLengthBound H)
#check (not_bytesParamLaws_none : ¬ BytesParamLaws HookParams.none)

#print axioms bytesParamLaws_witness
#print axioms int2BytesLengthBound_witness
#print axioms exists_bytesParamLaws_lengthBound
#print axioms not_bytesParamLaws_none
