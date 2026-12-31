(* Classical choices for the strict-section proof. These decisions use
   indefinite description only on bool. *)
From CaTTExp.Soundness Require Import ShapeEZ ShapeSections ShapeMappingTower.

Section ClassicalSectionChoices.
  Context (excluded_middle : forall P : Prop, P \/ ~ P)
    (describe_bool : forall test : bool -> Prop, (exists b, test b) -> { b : bool | test b }).

  Local Definition decide_proposition (P : Prop) : {P} + {~ P}.
  Proof.
    assert (exists b : bool, if b then P else ~ P) as witness.
    { destruct (excluded_middle P) as [yes | no].
      - now exists true.
      - now exists false. }
    destruct (describe_bool _ witness) as [[|] correct].
    - now left.
    - now right.
  Defined.

  Definition choose_degeneracy_root_by_classical_choice (P : ShapePresheaf) :
    forall J (x : shape_value P J), DegeneracyRoot P x :=
    choose_degeneracy_root_by_equality P (fun _ x y => decide_proposition (x = y)).

  Definition decide_shape_prescription {P Q} {p : ShapePresheafMap Q P}
    (prescription : ShapeSectionPrescription p) : DecidePrescription prescription :=
    fun J x _ => decide_proposition (prescribed_domain prescription J x).

  Definition extend_mapping_package_section_by_classical_choice :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
      cofibration endpoint_cofibration M matching_lifts map_sets choose_map h extend prescription =>
      @extend_mapping_package_section C Z tensor_interval tensor_map tensor_start tensor_end
        start_pushout endpoint_pushout cofibration endpoint_cofibration M matching_lifts map_sets
        choose_map h extend (choose_degeneracy_root_by_classical_choice (package_data Z cofibration h)) prescription
        (decide_shape_prescription prescription).

  Definition extend_selected_mapping_package_section_by_classical_choice :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
      cofibration endpoint_cofibration M matching_lifts map_sets choose_map h member stable irrelevant
      saturated centers extend prescription =>
      @extend_selected_mapping_package_section C Z tensor_interval tensor_map tensor_start tensor_end
        start_pushout endpoint_pushout cofibration endpoint_cofibration M matching_lifts map_sets
        choose_map h member stable irrelevant saturated centers extend
        (choose_degeneracy_root_by_classical_choice (package_data Z cofibration h)) prescription (decide_shape_prescription prescription).
End ClassicalSectionChoices.
