import KcoreSpec.LibParamLaws

open KCore

#check (paramLaws_witness : ParamLaws collectionWitness)
#check (exists_paramLaws : ∃ H : HookParams, ParamLaws H)
#check (not_collectionParamLaws_none : ¬ CollectionParamLaws HookParams.none)

#print axioms paramLaws_witness
#print axioms exists_paramLaws
#print axioms not_collectionParamLaws_none

example : regSymNames[249]? =
    some "Lblatan2Float'LParUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float" := by decide +kernel

example : Atan2OrdinateFirst ⟨fun _ args => args.head?⟩ := fun _ _ _ _ _ => Or.inl rfl

example : Atan2OrdinateFirst ⟨fun _ args => match args with
    | .dv Srt.float (.float p e _) :: _ => some (.dv Srt.float (.float p e (2 ^ (p - 1 + e))))
    | _ => none⟩ := fun _ _ _ _ _ => Or.inr rfl

example : ¬ Atan2OrdinateFirst HookParams.none := by
  intro h
  cases h 53 11 0x3ff0000000000000 (by decide +kernel) (by decide +kernel) <;> contradiction
