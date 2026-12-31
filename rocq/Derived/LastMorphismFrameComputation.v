(* Evaluate a checked morphism contraction at the variables of its own frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax
  RenamingSound RenamingSyntax SourceSubstitution StructureSourceSubstitution Substitution TermFormation TypedRenaming.
Import ListNotations.

Definition morphism_contraction_in_frame P sigma C p :=
  let width := sg_size P + sg_mor P in let shift := shift_variables width in
  con (ordinary_motive (eMor (sub_sg shift P) (sub_args shift sigma)))
    (sub_ty (up_sub width shift) C) (sub shift p) (vs 0 width).

Lemma instantiate_morphism_frame_type width C :
  (sub_ty (up_sub width (shift_variables width)) C)[^ vs 0 width] = C.
Proof.
  transitivity (sub_ty var C); [apply sub_ty_comp|apply sub_ty_identity; intro i; reflexivity].
  intro i.
  destruct (Nat.lt_ge_cases i width) as [inside|outside].
  - rewrite up_sub_keeps by assumption.
    change (at_ (vs 0 width) i = var i).
    exact (telescope_variable_lookup 0 width i inside).
  - replace i with (width + (i - width)) at 1 by lia.
    rewrite up_sub_shift.
    unfold shift_variables. cbn [wk ren tr_tm].
    replace (width + (width + (i - width))) with (width + i) by lia.
    apply morphism_arguments_lookup_ambient. apply telescope_variables_length.
Qed.

Theorem morphism_contraction_in_frame_typed Sigma Gamma P sigma C p :
  definitions_ok Sigma ->
  telescope_contracts Sigma Gamma (eMor P sigma) (morphism_frame P sigma) (morphism_point P sigma) ->
  derivable Sigma (j_ctx (morphism_frame P sigma ++ Gamma)) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (eMor P sigma)) C p)
    (eqT (C[^ morphism_point P sigma]) (con (ordinary_motive (eMor P sigma)) C p (morphism_point P sigma)) p)) ->
  derivable Sigma (j_tm (morphism_frame P sigma ++ Gamma) (morphism_contraction_in_frame P sigma C p) C).
Proof.
  intros registry contract context beta.
  set (T := morphism_frame P sigma).
  set (Delta := T ++ Gamma).
  set (width := sg_size P + sg_mor P).
  set (shift := shift_variables width).
  assert (size : length T = width) by apply morphism_frame_width.
  pose proof (weaken_typed_term_aligned Sigma Gamma T _ _ registry context beta) as lifted.
  rewrite size, SourceSubstitution.wk_as_sub, subst_mor_conb in lifted. fold shift width Delta in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (conb_uses_telescope_contraction _ _ _ _ _ _ _ row) as (K & computed & inputs).
  destruct (Logic.proj1 inputs premises) as (checked & data).
  pose proof (rename_telescope_contracts_aligned Sigma registry Gamma Delta [] (Nat.add (length T))
    _ T (morphism_point P sigma) (typed_renaming_weaken Sigma Gamma T context) contract) as renamed.
  cbn [length] in renamed.
  rewrite size, ren_args_as_sub_args in renamed.
  assert (indices : forall i, var (up_ren 0 (Nat.add width) i) = shift i).
  { intro i. unfold shift, shift_variables. apply f_equal. exact (shift_lookup 0 (Nat.add width) i). }
  unfold ren_prefix in renamed. cbn [sub_ctx app] in renamed.
  rewrite (CompleteSubstitution.sub_telescope_ext _ _ _ indices),
    (CompleteSubstitution.sub_arguments_ext _ _ _ indices),
    (CompleteSubstitution.sub_context_ext _ _ _ indices) in renamed.
  change (telescope_contracts Sigma Delta (eMor (sub_sg shift P) (sub_args shift sigma))
    (sub_ctx shift T) (sub_args shift (morphism_point P sigma))) in renamed.
  apply telescope_contracts_iff in renamed as (K' & computed' & frame' & _ & _).
  change (contracts_to Delta (eMor (sub_sg shift P) (sub_args shift sigma)) = Some K) in computed.
  rewrite computed in computed'. injection computed' as <-.
  pose proof (variables_of_weakened_telescope Sigma Gamma T [] context) as generic_args.
  cbn [length Nat.add app] in generic_args. rewrite size in generic_args. fold shift Delta in generic_args.
  set (C' := sub_ty (up_sub width shift) C).
  assert (result : derivable Sigma (j_tm Delta (morphism_contraction_in_frame P sigma C p) (C'[^ vs 0 width]))).
  { unfold morphism_contraction_in_frame. fold width shift C'.
    eapply derive.
    - apply r_tm. cbn [rule_tm motive_tel]. rewrite computed. reflexivity.
    - apply (Logic.proj2 (contraction_premises_iff _ _ _ _ _ computed)).
      split; [exact checked|].
      constructor; [exact (Forall_inv data)|].
      constructor; [exact (Forall_inv (Forall_inv_tail data))|].
      constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail data)))|].
      constructor; [now rewrite <- frame'|constructor]. }
  unfold C', shift in result. now rewrite instantiate_morphism_frame_type in result.
Qed.

Lemma instantiate_morphism_contraction_in_frame P sigma C p args :
  length args = sg_size P + sg_mor P ->
  (morphism_contraction_in_frame P sigma C p)[! args] =
  con (ordinary_motive (eMor P sigma)) C p args.
Proof.
  intro size. unfold morphism_contraction_in_frame. cbv zeta.
  set (width := sg_size P + sg_mor P) in *.
  set (shift := shift_variables width).
  fold shift. rewrite subst_mor_con, instantiate_telescope_variables by exact size.
  assert (term_instance : forall t, sub (at_ args) (sub shift t) = t).
  { intro t. change (sub (at_ args) (sub (fun i => var (width + i)) t) = t).
    rewrite <- SourceSubstitution.wk_as_sub. now apply instantiate_weakened_telescope_term. }
  assert (signature_instance : sub_sg (at_ args) (sub_sg shift P) = P).
  { pose proof (term_instance (gen P 0)) as carrier.
    change (gen (sub_sg (at_ args) (sub_sg shift P)) 0 = gen P 0) in carrier. now injection carrier. }
  assert (arguments_instance : sub_args (at_ args) (sub_args shift sigma) = sigma).
  { unfold sub_args. rewrite map_map. rewrite (map_ext _ (fun x => x)), map_id; [reflexivity|exact term_instance]. }
  assert (motive_instance : sub_ty (up_sub width (at_ args)) (sub_ty (up_sub width shift) C) = C).
  { transitivity (sub_ty (up_sub width var) C).
    - apply sub_ty_comp, up_sub_comp. intro i. exact (term_instance (var i)).
    - apply sub_ty_identity, up_sub_identity. intro i. reflexivity. }
  rewrite substituted_signature_entry_size, substituted_signature_mor_size.
  fold width.
  now rewrite signature_instance, arguments_instance, motive_instance, term_instance.
Qed.
