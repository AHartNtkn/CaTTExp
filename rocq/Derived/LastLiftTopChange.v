(* The final field of a carrier lift and its change along equality. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping LiftCarrierFormation
  MorphismTelescopeFormation RecordedSignatureSyntax RenamingSound RenamingSyntax RuleWidths
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import EqualityMapCongruence LastCarrierUnits.
Import ListNotations.
Local Abbreviation v := var.

Definition last_lift_top_body P s := lft (wk_sg 1 P) (v 0 :: wks 1 s) 0.

Lemma last_lift_top_body_at P s x : (last_lift_top_body P s)[! [x]] = lft P (x :: s) 0.
Proof.
  unfold last_lift_top_body.
  change (lft (sub_sg (at_ [x]) (wk_sg 1 P)) (x :: sub_args (at_ [x]) (wks 1 s)) 0 = lft P (x :: s) 0).
  assert (sig : sub_sg (at_ [x]) (wk_sg 1 P) = P).
  { pose proof (SourceSubstitution.subst_args_cancel_wk [x] (gen P 0)) as value.
    change (gen (sub_sg (at_ [x]) (wk_sg 1 P)) 0 = gen P 0) in value. now injection value. }
  rewrite sig. unfold wks. now rewrite instantiate_weakened_telescope_arguments.
Qed.

Theorem last_lift_top_body_typed Σ Γ later i s D C x :
  let es := later ++ [carrier] in let P := Sg Last es in
  let W := nth i s (v 0) in let A := C[^ s] in
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  total entry_size later = S i -> sg_ctx es = C :: D ->
  derivable Σ (j_args Γ s D) -> derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) ->
  derivable Σ (j_tm Γ W star) /\ derivable Σ (j_tm Γ (gen P 0) star) /\
  derivable Σ (j_tm (A :: Γ) (last_lift_top_body P s) (wk_ty 1 (mapT W (gen P 0)))).
Proof.
  intros es P W A checked fragment signature first display supplied A_formed x_typed.
  assert (width : length s = S i).
  { rewrite (arguments_length _ _ _ _ supplied).
    pose proof (sg_ctx_length es) as size. change (length (sg_ctx es) = sg_size P) in size.
    assert (size_P : sg_size P = S (total entry_size later)) by exact (LastCarrierUnits.carrier_size later).
    rewrite display, size_P, first in size. cbn [length] in size. lia. }
  assert (point : derivable Σ (j_args Γ (x :: s) (sg_ctx es))).
  { rewrite display. apply arguments_ext_iff. now split. }
  assert (W_typed : derivable Σ (j_tm Γ W star)).
  { pose proof (LiftCarrierFormation.signature_carrier_argument Σ Γ later [] _ point) as carrier.
    rewrite first in carrier. exact carrier. }
  assert (U_typed : derivable Σ (j_tm Γ (gen P 0) star)).
  { pose proof (generated_structure_typed Σ Γ Last es signature) as generated.
    pose proof (LastCarrierUnits.first_generated_carrier later) as first_gen.
    change (nth (total entry_size later) (gens P) (v 0) = gen P 0) in first_gen.
    rewrite <- first_gen.
    exact (LiftCarrierFormation.signature_carrier_argument Σ Γ later [] _ generated). }
  assert (context : derivable Σ (j_ctx ([A] ++ Γ))) by now apply reflexivity_context_extend.
  set (f := shift_variables 1).
  set (Q := wk_sg 1 P).
  assert (weak : sub_sg f P = Q) by (unfold Q; symmetry; apply ConeSubstitution.wk_sg_as_sub).
  pose proof (rename_signature_over_aligned Σ checked Γ ([A] ++ Γ) [] (Nat.add 1) Last es
    (typed_renaming_weaken Σ Γ [A] context) signature) as signed.
  assert (images : sub_sg (fun i => v (up_ren 0 (Nat.add 1) i)) P = Q).
  { rewrite <- weak. apply CompleteSubstitution.sub_signature_ext. intro j.
    exact (f_equal var (shift_lookup 0 (Nat.add 1) j)). }
  change (signature_over Σ (A :: Γ) Last
    (entries (sub_sg (fun i => v (up_ren 0 (Nat.add 1) i)) P))) in signed.
  rewrite images in signed.
  pose proof (weaken_relative_arguments Σ Γ [A] s D checked context supplied) as under.
  change (derivable Σ (j_args (A :: Γ) (wks 1 s) (sub_ctx f D))) in under.
  assert (Q_display : sg_ctx (entries Q) = sub_ty (up_sub (length D) f) C :: sub_ctx f D).
  { unfold Q, P. rewrite (weakened_operation_signature_context Last 1 es) by exact fragment.
    unfold f. now rewrite display. }
  assert (body_args : derivable Σ (j_args (A :: Γ) (v 0 :: wks 1 s) (sg_ctx (entries Q)))).
  { rewrite Q_display. apply arguments_ext_iff. split; [exact under|].
    pose proof (variable_derivable Σ (A :: Γ) 0 A context eq_refl) as variable.
    pose proof (ConeSubstitution.subst_instantiated_type f s C) as inst.
    rewrite (arguments_length _ _ _ _ supplied) in inst.
    assert (arguments_image : sub_args f s = wks 1 s)
      by exact (MorphismTelescopeFormation.shift_arguments_as_weaken 1 s).
    rewrite arguments_image in inst.
    assert (same_type : wk_ty 1 A = (sub_ty (up_sub (length D) f) C)[^ wks 1 s]).
    { unfold wk_ty. rewrite ren_ty_as_sub. exact inst. }
    now rewrite <- same_type. }
  destruct (ConeSubstitution.substituted_carrier_cone f Last later) as (tail_shape & tail_size & _).
  change (entries (sub_sg f P) = firstn (length later) (entries (sub_sg f P)) ++ [carrier]) in tail_shape.
  change (total entry_size (firstn (length later) (entries (sub_sg f P))) = total entry_size later) in tail_size.
  rewrite weak in tail_shape, tail_size.
  set (later' := firstn (length later) (entries Q)) in *.
  change (entries Q = later' ++ [carrier]) in tail_shape.
  change (total entry_size later' = total entry_size later) in tail_size.
  assert (Q_shape : Q = Sg Last (later' ++ [carrier])).
  { assert (η : Q = Sg (dir_of Q) (entries Q)) by now destruct Q.
    rewrite η at 1. change (Sg Last (entries Q) = Sg Last (later' ++ [carrier])). now rewrite tail_shape. }
  assert (body : derivable Σ (j_tm (A :: Γ) (last_lift_top_body P s) (wk_ty 1 (mapT W (gen P 0))))).
  { rewrite tail_shape in signed, body_args.
    pose proof (last_first_carrier_lift_typed later' Σ (A :: Γ) _ signed body_args) as lifted.
    rewrite <- Q_shape in lifted. rewrite tail_size, first in lifted.
    assert (W_image : nth i (wks 1 s) (v 0) = wk 1 W).
    { unfold wks, W. rewrite (@nth_indep tm _ i (v 0) (wk 1 (v 0))) by (rewrite length_map, width; lia).
      now rewrite map_nth. }
    change (derivable Σ (j_tm (A :: Γ) (last_lift_top_body P s) (mapT (nth i (wks 1 s) (v 0)) (gen Q 0)))) in lifted.
    now rewrite W_image in lifted. }
  exact (conj W_typed (conj U_typed body)).
Qed.

(* Equality in a final ordinary field induces equality of its carrier lifts. *)
Definition last_lift_top_change outward g P W A s x y h :=
  map_path_congruence outward g W (gen P 0) A (last_lift_top_body P s) x y h.

Theorem last_lift_top_change_typed Σ Γ later i s D C outward g x y h :
  let es := later ++ [carrier] in let P := Sg Last es in
  let W := nth i s (v 0) in let A := C[^ s] in
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  total entry_size later = S i -> sg_ctx es = C :: D ->
  derivable Σ (j_args Γ s D) -> derivable Σ (j_ty Γ A) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ h (equality_path_type outward g A x y)) ->
  derivable Σ (j_tm Γ (last_lift_top_change outward g P W A s x y h)
    (eqm W (gen P 0) (lft P (x :: s) 0) (lft P (y :: s) 0))).
Proof.
  intros es P W A checked fragment signature first display supplied A_formed gap x_typed y_typed h_typed.
  destruct (last_lift_top_body_typed Σ Γ later i s D C x checked fragment signature first display supplied
    A_formed x_typed) as (W_typed & U_typed & body).
  pose proof (map_path_congruence_typed Σ Γ outward g W (gen P 0) A (last_lift_top_body P s) x y h
    checked W_typed U_typed A_formed gap body x_typed y_typed h_typed) as compared.
  now rewrite !last_lift_top_body_at in compared.
Qed.
