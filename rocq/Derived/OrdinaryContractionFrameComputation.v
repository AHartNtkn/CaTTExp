(* Evaluate a checked ordinary contraction at the variables of its own frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax
  RenamingSound RenamingSyntax SourceSubstitution StructureSourceSubstitution Substitution TermFormation TypedRenaming.
Import ListNotations.

Definition ordinary_contraction_in_frame E C p :=
  let width := tel_size E in let shift := shift_variables width in
  con (ordinary_motive (sub_tel shift E)) (sub_ty (up_sub width shift) C) (sub shift p) (vs 0 width).

Local Lemma instantiate_contraction_frame_type width C :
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

Theorem ordinary_contraction_in_frame_typed Sigma Gamma E T point C p :
  definitions_ok Sigma ->
  telescope_contracts Sigma Gamma E T point ->
  derivable Sigma (j_ctx (T ++ Gamma)) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive E) C p)
    (eqT (C[^ point]) (con (ordinary_motive E) C p point) p)) ->
  derivable Sigma (j_tm (T ++ Gamma) (ordinary_contraction_in_frame E C p) C).
Proof.
  intros registry contract context beta.
  set (Delta := T ++ Gamma).
  set (width := tel_size E).
  set (shift := shift_variables width).
  pose proof (Logic.proj1 (telescope_contracts_widths _ _ _ _ _ contract)) as size. fold width in size.
  pose proof (weaken_typed_term_aligned Sigma Gamma T _ _ registry context beta) as lifted.
  rewrite size, SourceSubstitution.wk_as_sub in lifted. fold shift width Delta in lifted.
  change (sub shift (conb (ordinary_motive E) C p)) with
    (conb (ordinary_motive (sub_tel shift E)) (sub_ty (up_sub width shift) C) (sub shift p)) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (conb_uses_telescope_contraction _ _ _ _ _ _ _ row) as (K & computed & inputs).
  destruct (Logic.proj1 inputs premises) as (checked & data).
  pose proof (rename_telescope_contracts_aligned Sigma registry Gamma Delta [] (Nat.add (length T))
    _ T point (typed_renaming_weaken Sigma Gamma T context) contract) as renamed.
  cbn [length] in renamed.
  rewrite size, ren_args_as_sub_args in renamed.
  assert (indices : forall i, var (up_ren 0 (Nat.add width) i) = shift i).
  { intro i. unfold shift, shift_variables. apply f_equal. exact (shift_lookup 0 (Nat.add width) i). }
  unfold ren_prefix in renamed. cbn [sub_ctx app] in renamed.
  rewrite (CompleteSubstitution.sub_telescope_ext _ _ _ indices),
    (CompleteSubstitution.sub_arguments_ext _ _ _ indices),
    (CompleteSubstitution.sub_context_ext _ _ _ indices) in renamed.
  change (telescope_contracts Sigma Delta (sub_tel shift E)
    (sub_ctx shift T) (sub_args shift point)) in renamed.
  apply telescope_contracts_iff in renamed as (K' & computed' & frame' & _ & _).
  change (contracts_to Delta (sub_tel shift E) = Some K) in computed.
  rewrite computed in computed'. injection computed' as <-.
  pose proof (variables_of_weakened_telescope Sigma Gamma T [] context) as generic_args.
  cbn [length Nat.add app] in generic_args. rewrite size in generic_args. fold shift Delta in generic_args.
  set (C' := sub_ty (up_sub width shift) C).
  assert (result : derivable Sigma (j_tm Delta (ordinary_contraction_in_frame E C p) (C'[^ vs 0 width]))).
  { unfold ordinary_contraction_in_frame. fold width shift C'.
    eapply derive.
    - apply r_tm. cbn [rule_tm motive_tel]. rewrite computed. reflexivity.
    - apply (Logic.proj2 (contraction_premises_iff _ _ _ _ _ computed)).
      split; [exact checked|].
      constructor; [exact (Forall_inv data)|].
      constructor; [exact (Forall_inv (Forall_inv_tail data))|].
      constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail data)))|].
      constructor; [now rewrite <- frame'|constructor]. }
  unfold C', shift in result. now rewrite instantiate_contraction_frame_type in result.
Qed.

Lemma instantiate_ordinary_contraction_in_frame E C p args :
  length args = tel_size E ->
  (ordinary_contraction_in_frame E C p)[! args] = con (ordinary_motive E) C p args.
Proof.
  intro size. unfold ordinary_contraction_in_frame. cbv zeta.
  set (width := tel_size E) in *.
  set (shift := shift_variables width).
  change (con (ordinary_motive (sub_tel (at_ args) (sub_tel shift E)))
    (sub_ty (up_sub (tel_size (sub_tel shift E)) (at_ args)) (sub_ty (up_sub width shift) C))
    (sub (at_ args) (sub shift p)) (sub_args (at_ args) (vs 0 width)) = con (ordinary_motive E) C p args).
  rewrite instantiate_telescope_variables by exact size.
  assert (term_instance : forall t, sub (at_ args) (sub shift t) = t).
  { intro t. change (sub (at_ args) (sub (fun i => var (width + i)) t) = t).
    rewrite <- SourceSubstitution.wk_as_sub. now apply instantiate_weakened_telescope_term. }
  assert (tel_instance : sub_tel (at_ args) (sub_tel shift E) = E).
  { pose proof (term_instance (conb (ordinary_motive E) star (var 0))) as beta.
    change (conb (ordinary_motive (sub_tel (at_ args) (sub_tel shift E))) star (sub (at_ args) (sub shift (var 0))) =
      conb (ordinary_motive E) star (var 0)) in beta. now injection beta. }
  assert (motive_instance : sub_ty (up_sub width (at_ args)) (sub_ty (up_sub width shift) C) = C).
  { transitivity (sub_ty (up_sub width var) C).
    - apply sub_ty_comp, up_sub_comp. intro i. exact (term_instance (var i)).
    - apply sub_ty_identity, up_sub_identity. intro i. reflexivity. }
  assert (tel_width : tel_size (sub_tel shift E) = width) by (unfold sub_tel, width; apply tel_size_tr).
  rewrite tel_width.
  now rewrite tel_instance, motive_instance, term_instance.
Qed.
