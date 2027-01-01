(* Ambient substitutions commute with the framed comma comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution MorphismTelescopeFormation FibrationSubstitution ConeSubstitution SelfPullSubstitution LiftRenaming SourceSubstitution Substitution.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaProjectionPoint OrdinaryContractionFrameComputation.
Import ListNotations.

Local Lemma shifted_term f t :
  sub (up_sub 4 f) (sub (shift_variables 4) t) =
  sub (shift_variables 4) (sub f t).
Proof.
  transitivity (sub (fun i => wk 4 (f i)) t).
  - apply sub_tm_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_tm_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Local Lemma shifted_type f C :
  sub_ty (up_sub 4 (up_sub 4 f)) (sub_ty (up_sub 4 (shift_variables 4)) C) =
  sub_ty (up_sub 4 (shift_variables 4)) (sub_ty (up_sub 4 f) C).
Proof.
  transitivity (sub_ty (up_sub 4 (fun i => wk 4 (f i))) C).
  - apply sub_ty_comp, up_sub_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_ty_comp, up_sub_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Lemma comma_comparison_frame_substitution f variance side V E a W u y g :
  sub (up_sub 4 f) (ChiCommaProjectionPoint.comma_comparison_in_frame variance side V E a W u y g) =
  ChiCommaProjectionPoint.comma_comparison_in_frame variance side
    (sub f V) (sub f E) (sub f a) (sub f W) (sub f u) (sub f y) (sub f g).
Proof.
  unfold ChiCommaProjectionPoint.comma_comparison_in_frame, ordinary_contraction_in_frame.
  assert (width : forall V E a W u y g, tel_size (eLift (comma_sg variance side V E a) [g;y;u;W]) = 4).
  { destruct variance, side; reflexivity. }
  rewrite !width.
  cbn [sub tr_tm tr_motive sub_motive].
  unfold ChiCommaProjectionPoint.C, ChiCommaProjectionPoint.p, ChiCommaEndomorphism.motive.
  rewrite shifted_type, shifted_term.
  cbn [sub_tel tr_tel].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  unfold ChiCommaEndomorphism.U, ChiCommaEndomorphism.center.
  unfold ChiCommaEndomorphism.J, ChiCommaEndomorphism.args.
  rewrite subst_eqT, subst_reflT.
  change (wk_ty 4 (mapT W (gen (comma_sg variance side V E a) 0)))
    with (mapT (wk 4 W) (wk 4 (gen (comma_sg variance side V E a) 0))).
  rewrite !SelfPullSubstitution.subst_mapT.
  repeat rewrite sub_wk_ambient.
  cbn [sub tr_tm sub_ty tr_ty map].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  reflexivity.
Qed.
