(* The lift and morphism contraction rows under opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingContractionRows UnfoldingSignature
  UnfoldingSignatureMorphisms UnfoldingSourceMaps UnfoldingTraversal.
Import ListNotations.

Section Rows.
Context (h : nat) (b : tm).
Hypothesis body_nonvariable : not_var b.
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

Lemma unfold_lft_row Σ Σ' Γ P s i A ps :
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  rule_tm Σ' (Ctx Γ) (U (lft P s i)) = Some (map J' ps, T A).
Proof.
  change (U (lft P s i)) with (lft (Sg' P) (Args s) i).
  cbn [rule_tm]. rewrite unfold_sg_mor.
  destruct (i <? sg_mor P); [|discriminate].
  replace (dir_of (Sg' P)) with (dir_of P) by now destruct P.
  replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  destruct (dir_of P).
  all: intros [= <- <-]; rewrite unfold_sg_ok by exact body_nonvariable.
  all: cbn [map unfold_judgment unfold_side]; rewrite ?map_app; cbn [map unfold_judgment].
  all: rewrite unfold_mor_ty, unfold_one_mor, unfold_lifts, !unfold_gens, unfold_sg_ctx by exact body_nonvariable.
  all: reflexivity.
Qed.

Lemma unfold_lift_contraction Γ P s :
  contraction_computation_unfolds h b Γ (eLift P s).
Proof.
  unfold contraction_computation_unfolds. intros K computes.
  destruct (dir_of P) eqn:direction.
  all: unfold contracts_to in computes; rewrite direction in computes; cbn beta iota zeta in computes.
  all: destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:arguments; [|discriminate].
  all: injection computes as <-.
  all: change (unfold_tel h b (eLift P s)) with (eLift (Sg' P) (Args s)).
  all: unfold contracts_to;
    replace (dir_of (Sg' P)) with (dir_of P) by now destruct P;
    rewrite direction; cbn beta iota zeta.
  all: replace (sg_ctx (entries (Sg' P))) with (Ctx (sg_ctx (entries P))) by
    (destruct P; now apply unfold_sg_ctx).
  all: rewrite unfold_subst_ok, arguments, ?direction; cbn beta iota zeta.
  all: eexists; split; [reflexivity|].
  all: unfold contraction_unfolds; cbn [premises telescope point_ condition].
  all: replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  all: rewrite unfold_sg_ok, unfold_mor_ctx, unfold_one_mor by exact body_nonvariable.
  all: rewrite unfold_lifts, !unfold_gens, unfold_sg_mor.
  all: cbn [map unfold_judgment unfold_side]; rewrite ?map_app; repeat split; reflexivity.
Qed.

Lemma unfold_mor_contraction Γ P s :
  contraction_computation_unfolds h b Γ (eMor P s).
Proof.
  unfold contraction_computation_unfolds. intros K computes.
  cbn [contracts_to] in computes.
  destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:arguments; [|discriminate].
  injection computes as <-.
  change (unfold_tel h b (eMor P s)) with (eMor (Sg' P) (Args s)).
  cbn [contracts_to].
  assert (ctx_image : sg_ctx (entries (Sg' P)) = Ctx (sg_ctx (entries P))).
  { destruct P. symmetry. now apply unfold_sg_ctx. }
  rewrite ctx_image, unfold_subst_ok, arguments.
  eexists; split; [reflexivity|].
  unfold contraction_unfolds. cbn [premises telescope point_ condition].
  rewrite unfold_sg_ok, unfold_sg_size, <- unfold_wk_sg by exact body_nonvariable.
  replace (dir_of (Sg' P)) with (dir_of P) by now destruct P.
  replace (entries (Sg' P)) with (unfold_entries h b (entries P)) by now destruct P.
  rewrite <- unfold_one_mor, <- !unfold_wks, <- (unfold_vs h b), <- unfold_mor_ctx by exact body_nonvariable.
  unfold unfold_args, unfold_ctx. cbn [map unfold_judgment unfold_side unfold_natural_data].
  rewrite !map_app. fold (unfold_args h b). rewrite !(unfold_vs h b). repeat split; try reflexivity.
  intros C. unfold unfold_ctx. now rewrite !map_app.
Qed.
End Rows.
