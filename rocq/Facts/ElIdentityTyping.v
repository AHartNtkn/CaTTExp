(* The four identity components of El in an arbitrary placed structure. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ElMorphismFormation SelfPullCellComparison.
Import ListNotations.

Theorem el_identity_components_typed Σ Γ m d v s es σ h ones {bz} :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  let '(X, E, p) := el_at es σ in
  nth (match es with proj _ :: _ => 1 | _ => 0 end) h (var 0) = id_ob X ->
  let h0 := id_ob E :: h in
  let h1 := swap_one E X p :: h0 in
  let h2 := fst (self_pull E X p) :: h1 in
  derivable Σ (j_tm Γ (one_comp d es (el v s) 0 σ ones) (comp_ty d es (el v s) 0 σ σ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 1 σ ones) (comp_ty d es (el v s) 1 σ σ h0 ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 2 σ ones) (comp_ty d es (el v s) 2 σ σ h1 ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 3 σ ones) (comp_ty d es (el v s) 3 σ σ h2 ones)).
Proof.
  intros registry placed structure.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed structure) as typed.
  pose proof (el_identity_first_components_typed Σ Γ m d v s es σ h ones placed structure) as first.
  pose proof (el_identity_comparisons_from_self_pull_right_unit Σ Γ m d v s es σ h ones
    registry placed structure) as second.
  destruct (el_at es σ) as [[X E] p] eqn:parameters. cbv zeta.
  intro base_identity. destruct typed as (base & total & projection).
  destruct (first base_identity) as (component0 & component1).
  pose proof (self_pull_right_unit_typed Σ Γ E X p registry total base projection) as right.
  destruct (second base_identity right) as (component2 & component3).
  exact (conj component0 (conj component1 (conj component2 component3))).
Qed.
