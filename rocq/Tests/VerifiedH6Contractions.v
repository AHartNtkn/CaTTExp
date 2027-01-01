(* H.6 checks the actual contraction term and its failing naturality premise. *)
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath.
From CaTTExp.Facts Require Import NaturalityCheckComplete PlacementDepthComplete.

Local Definition stage :=
  check_ordered_stage [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b ordered_fast_depth.

Local Lemma check_from_stage J r : stage J = r -> r <> out_of_fuel -> check_kernel [] J = r.
Proof.
  unfold check_kernel, check_ordered_fast, check_ordered_with_fast_depth.
  fold stage. intros -> definitive. destruct r; congruence.
Qed.

Local Definition carrier_signature := Sg First [carrier].
Local Definition residual_context := [maps [top] (resid true (var 0) (var 1)); star; star].
Local Definition residual_tel := eMor carrier_signature [var 1].
Local Definition residual_motive := maps [top] (resid true (var 1) (var 4)).

Local Definition contraction_check Γ (M : contraction_motive) C point : option (judgment * judgment) :=
  match contracts_to Γ (motive_tel M) with
  | Some K =>
      let σ := point_ K in
      Some (j_tm Γ (con M C point σ) (C[^ σ]), motive_condition Γ K M C)
  | None => None
  end.

Local Definition fails_naturality Γ M C point : Prop :=
  match contraction_check Γ M C point with
  | Some (term, condition) => check_kernel [] term = side_fails condition
  | None => False
  end.

Local Lemma fails_naturality_from_stage Γ M C point :
  match contraction_check Γ M C point with
  | Some (term, condition) => stage term = side_fails condition
  | None => False
  end -> fails_naturality Γ M C point.
Proof.
  unfold fails_naturality. destruct (contraction_check Γ M C point) as [[term condition]|].
  - intro failed. apply check_from_stage; [exact failed|discriminate].
  - exact (fun H => H).
Qed.

Example contraction_with_residual_target_refused :
  fails_naturality residual_context (ordinary_motive residual_tel) residual_motive (var 0).
Proof. apply fails_naturality_from_stage. vm_compute. reflexivity. Qed.

(* The initial and terminal objects of the slice give the constant families
   with empty and terminal fibres. *)
Local Definition empty := gen carrier_signature 0.
Local Definition constant_empty Z := structure Z
  (Sg First [proj (wk 1 (core Z)); carrier]).
Local Definition constant_terminal Z := structure Z
  (Sg Last [field (maps [var 0] (wk 1 (core Z))) [Some 1]; carrier]).
Local Definition constant_equality Z :=
  eqT star (val_total (constant_empty Z)) (val_total (constant_terminal Z)).
Local Definition constant_context := [constant_equality empty].
Local Definition constant_tel := eMor carrier_signature [empty].
Local Definition constant_motive Z := family_motive carrier_signature [empty] [core Z] None
  (motive_direct (constant_empty Z)) (motive_direct (constant_terminal Z)).

Example constant_comparison_checks_with_fixed_source :
  check_kernel [] (j_natural [] carrier_signature
    (constant_equality empty) (motive_data (constant_motive empty))) = fine.
Proof. apply check_from_stage; [vm_compute; reflexivity|discriminate]. Qed.

Example contraction_with_varying_constant_family_source_refused :
  fails_naturality constant_context (constant_motive (var 1))
    (constant_equality (var 1)) (var 0).
Proof. apply fails_naturality_from_stage. vm_compute. reflexivity. Qed.
