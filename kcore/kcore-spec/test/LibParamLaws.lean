import KcoreSpec.LibParamLaws

open KCore

#check (paramLaws_witness : ParamLaws collectionWitness)
#check (exists_paramLaws : ∃ H : HookParams, ParamLaws H)
#check (not_collectionParamLaws_none : ¬ CollectionParamLaws HookParams.none)

#print axioms paramLaws_witness
#print axioms exists_paramLaws
#print axioms not_collectionParamLaws_none
