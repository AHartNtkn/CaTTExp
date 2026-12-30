(* Substitution and the finite right-cone frame for the two equality eliminations. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  PasteSubstitution RunSound SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityCancellation ChiRightConeTyping
  ChiRightNormalization ChiRightSpecialization EqualityMapCongruence.
Import ListNotations.

Local Lemma sub_of_cel_term f c : sub f (term c) = term (sub_cel f c).
Proof. destruct c; reflexivity. Qed.

Lemma chi_right_base_whisk_substitution f sign side W T E X t u p :
  sub f (term (ChiIdentityCancellation.base_whisk sign side W T E X t u p)) =
  term (ChiIdentityCancellation.base_whisk sign side (sub f W) (sub f T) (sub f E) (sub f X)
    (sub f t) (sub f u) (sub f p)).
Proof.
  rewrite sub_of_cel_term. now rewrite ChiRightConeTyping.base_whisk_substitution.
Qed.

Lemma chi_right_image_substitution f sign side W T E X t u p z m :
  sub f (chi_right_image sign side W T E X t u p z m) =
  chi_right_image sign side (sub f W) (sub f T) (sub f E) (sub f X) (sub f t) (sub f u)
    (sub f p) (sub f z) (sub f m).
Proof.
  unfold chi_right_image.
  rewrite sub_of_cel_term. now rewrite postc_celv_substitution, subst_thenm.
Qed.

Lemma chi_right_signature_after_weakening sign side E X p T u :
  wk_sg 2 (identity_chi_right sign side E X p T u) =
  identity_chi_right sign side (wk 2 E) (wk 2 X) (wk 2 p) (wk 2 T) (wk 2 u).
Proof. now rewrite ConeSubstitution.wk_sg_as_sub, ChiConeAction.identity_R_substitution, <- !SourceSubstitution.wk_as_sub. Qed.

Lemma right_arrow_eq_path sign side W X a b outward x y :
  let A := arrv sign side W X a b in
  equality_path_type outward (gap_at side) A x y = if outward then eqT A x y else eqT A y x.
Proof. destruct sign, side, outward; reflexivity. Qed.

Lemma right_arrow_eq_gap sign side W X a b :
  side_holds (s_gap Eq (gap_at side) (arrv sign side W X a b)).
Proof. destruct sign, side; split; solve [discriminate | reflexivity]. Qed.

Lemma right_arrow_point sign side W X a b x :
  equality_path_point (gap_at side) (arrv sign side W X a b) x =
  [reflT (arrv sign side W X a b) x; x].
Proof. destruct sign, side; reflexivity. Qed.

Lemma right_body_variable_fields sign side :
  let Γ := right_body_context sign side in
  derivable [] (j_tm Γ (var 10) star) /\ derivable [] (j_tm Γ (var 9) star) /\
  derivable [] (j_tm Γ (var 8) (mapT (var 10) (var 9))) /\ derivable [] (j_tm Γ (var 7) star) /\
  derivable [] (j_tm Γ (var 6) (mapT (var 7) (var 10))) /\ derivable [] (j_tm Γ (var 4) (mapT (var 5) (var 7))) /\
  derivable [] (j_tm Γ (var 3) (mapT (var 5) (var 10))) /\ derivable [] (j_tm Γ (var 5) star).
Proof.
  intro Γ. pose proof (right_body_context_typed sign side) as ctx. repeat split.
  - apply (variable_derivable [] Γ 10 star ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 9 star ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 8 (mapT (var 1) (var 0)) ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 7 star ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 6 (mapT (var 0) (var 3)) ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 4 (mapT (var 0) (var 2)) ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 3 (mapT (var 1) (var 6)) ctx); destruct sign, side; reflexivity.
  - apply (variable_derivable [] Γ 5 star ctx); destruct sign, side; reflexivity.
Qed.

Lemma right_comparison_fields Σ Γ sign side W X a b x y d e :
  let B := eqT (arrv sign side W X a b) x y in
  derivable Σ (j_ty Γ (eqT B d e)) ->
  derivable Σ (j_ty Γ B) /\ derivable Σ (j_tm Γ d B) /\ derivable Σ (j_tm Γ e B).
Proof.
  cbv zeta. destruct sign, side; intro higher;
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ higher) as (ty & first & last & _);
    now repeat split.
Qed.

Lemma right_body_lift_fields sign side :
  let Γ := right_body_context sign side in
  let E := var 10 in let X := var 9 in let p := var 8 in let T := var 7 in let u := var 6 in
  let W := var 5 in let t := var 4 in let z := var 3 in let m := var 2 in let k := var 1 in let r := var 0 in
  let A := chi_right_base_type sign side E X p T u W t z in
  let C := chi_right_comparison_type sign side E X p T u W t z m k in
  derivable [] (j_args Γ [m; z; t; W] (sg_ctx (entries (identity_chi_left sign side E T u)))) /\
  derivable [] (j_tm Γ k A) /\ derivable [] (j_ty Γ C) /\ derivable [] (j_tm Γ r C).
Proof.
  cbv zeta. pose proof (right_body_context_typed sign side) as ctx.
  repeat split; apply (run_at_sound [] 33 42 _ _ ctx); destruct sign, side; vm_compute; reflexivity.
Qed.
