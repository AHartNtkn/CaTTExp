(* The two base fields and the formed right cone of χ at an identity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution NamedTermSubstitution
  PasteSubstitution PostcompositionSubstitution SourceSubstitution Substitution SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityCancellation ChiSourceChange
  InvertibleUnaryLift LastCarrierUnits.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_right_base_type sign side E X p T u W t z :=
  arrv sign side W X (thenm W E X (thenm W T E t u) p) (thenm W E X z p).

Definition chi_right_comparison_type sign side E X p T u W t z m k :=
  eqc (postc (celv sign side W E (thenm W T E t u) z m) X p)
    (ChiIdentityCancellation.weighted_base_arrow sign side W T E X t u p z k).

Local Definition base_whisk_substitution := ChiIdentityCancellation.base_whisk_substitution.

Lemma chi_right_comparison_type_substitution f sign side E X p T u W t z m k :
  sub_ty f (chi_right_comparison_type sign side E X p T u W t z m k) =
  chi_right_comparison_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W)
    (sub f t) (sub f z) (sub f m) (sub f k).
Proof.
  change (sub_ty f (right_cone_comparison_type sign side E X p T u u
      (identity_lift_arrow side T E u) W t z m k) =
    right_cone_comparison_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u)
      (identity_lift_arrow side (sub f T) (sub f E) (sub f u)) (sub f W) (sub f t) (sub f z) (sub f m) (sub f k)).
  now rewrite right_cone_comparison_type_substitution, ChiIdentityCancellation.identity_lift_arrow_substitution.
Qed.

Lemma right_cone_context_shape sign side E X p T u u' a :
  sg_ctx (entries (Rsg sign side E X p T u u' a)) =
    right_cone_comparison_type sign side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (wk 5 u') (wk 5 a)
      (v 4) (v 3) (v 2) (v 1) (v 0) ::
    right_cone_base_type sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u') (v 3) (v 2) (v 1) ::
    sg_ctx (entries (Lsg sign side T E u)).
Proof. rewrite right_cone_shape. reflexivity. Qed.

Lemma right_cone_tail_args Σ Γ sign side E X p T u u' a W t z m k :
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries (Lsg sign side T E u)))) ->
  derivable Σ (j_tm Γ k (right_cone_base_type sign side E X p T u' W t z)) ->
  derivable Σ (j_args Γ [k; m; z; t; W] (skipn 1 (sg_ctx (entries (Rsg sign side E X p T u u' a))))).
Proof.
  intros source k_typed. rewrite right_cone_context_shape.
  apply arguments_ext_iff. split; [exact source|].
  rewrite right_cone_base_type_substitution.
  change 4 with (length [m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_cone_args Σ Γ sign side E X p T u u' a W t z m k r :
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries (Lsg sign side T E u)))) ->
  derivable Σ (j_tm Γ k (right_cone_base_type sign side E X p T u' W t z)) ->
  derivable Σ (j_tm Γ r (right_cone_comparison_type sign side E X p T u u' a W t z m k)) ->
  derivable Σ (j_args Γ [r; k; m; z; t; W] (sg_ctx (entries (Rsg sign side E X p T u u' a)))).
Proof.
  intros source k_typed r_typed.
  pose proof (right_cone_tail_args Σ Γ sign side E X p T u u' a W t z m k source k_typed) as tail.
  rewrite right_cone_context_shape in tail |- *.
  apply arguments_ext_iff. split; [exact tail|].
  rewrite right_cone_comparison_type_substitution.
  change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5 6 7.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_cone_lift_typed Σ Γ sign side E X p T u u' a W t z m k r :
  let R := Rsg sign side E X p T u u' a in
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries (Lsg sign side T E u)))) ->
  derivable Σ (j_tm Γ k (right_cone_base_type sign side E X p T u' W t z)) ->
  derivable Σ (j_tm Γ r (right_cone_comparison_type sign side E X p T u u' a W t z m k)) ->
  derivable Σ (j_tm Γ (lft R [r; k; m; z; t; W] 0) (mapT W (gen R 0))).
Proof.
  intros R signed source k_typed r_typed.
  pose proof (right_cone_args Σ Γ sign side E X p T u u' a W t z m k r source k_typed r_typed) as all_args.
  set (prefix := firstn 5 (entries R)).
  assert (shape : Sg Last (prefix ++ [carrier]) = R).
  { unfold prefix, R. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
  assert (signature : signature_over Σ Γ Last (entries (Sg Last (prefix ++ [carrier]))))
    by now rewrite shape.
  assert (args : derivable Σ (j_args Γ [r; k; m; z; t; W] (sg_ctx (entries (Sg Last (prefix ++ [carrier]))))))
    by now rewrite shape.
  pose proof (last_first_carrier_lift_typed prefix Σ Γ [r; k; m; z; t; W] signature args) as lift.
  assert (count : total entry_size prefix = 5).
  { unfold prefix, R. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
  rewrite shape, count in lift. exact lift.
Qed.

Lemma chi_right_context_shape sign side E X p T u :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  sg_ctx (entries R) =
    chi_right_comparison_type sign side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (v 4) (v 3) (v 2) (v 1) (v 0) ::
    chi_right_base_type sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (v 3) (v 2) (v 1) ::
    sg_ctx (entries L).
Proof.
  cbv zeta. unfold identity_chi_right, identity_chi_left.
  rewrite right_cone_context_shape.
  assert (weaken : wk 5 (identity_lift_arrow side T E u) =
    identity_lift_arrow side (wk 5 T) (wk 5 E) (wk 5 u)).
  { rewrite wk_as_sub, ChiIdentityCancellation.identity_lift_arrow_substitution. now rewrite <- !wk_as_sub. }
  rewrite weaken.
  unfold chi_right_base_type, right_cone_base_type, chi_right_comparison_type, right_cone_comparison_type,
    ChiIdentityCancellation.weighted_base_arrow, ChiIdentityCancellation.base_whisk.
  reflexivity.
Qed.

Lemma chi_right_tail_args Σ Γ sign side E X p T u W t z m k :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_args Γ [k; m; z; t; W] (skipn 1 (sg_ctx (entries R)))).
Proof.
  exact (right_cone_tail_args Σ Γ sign side E X p T u u (identity_lift_arrow side T E u) W t z m k).
Qed.

Theorem chi_right_lift_of_cone_typed Σ Γ sign side E X p T u W t z m k r :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_tm Γ r (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  derivable Σ (j_tm Γ (lft R [r; k; m; z; t; W] 0) (mapT W (gen R 0))).
Proof.
  exact (right_cone_lift_typed Σ Γ sign side E X p T u u (identity_lift_arrow side T E u) W t z m k r).
Qed.
