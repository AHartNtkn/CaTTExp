(* The two base fields and the formed right cone of χ at an identity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution NamedTermSubstitution
  PasteSubstitution PostcompositionSubstitution SourceSubstitution SubstitutionJudgment.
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

Lemma chi_right_base_type_substitution f sign side E X p T u W t z :
  sub_ty f (chi_right_base_type sign side E X p T u W t z) =
  chi_right_base_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W) (sub f t) (sub f z).
Proof. exact (right_cone_base_type_substitution f sign side E X p T u W t z). Qed.

Lemma chi_right_comparison_type_substitution f sign side E X p T u W t z m k :
  sub_ty f (chi_right_comparison_type sign side E X p T u W t z m k) =
  chi_right_comparison_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W)
    (sub f t) (sub f z) (sub f m) (sub f k).
Proof.
  unfold chi_right_comparison_type. rewrite FibrationSubstitution.eqc_substitution, postc_celv_substitution.
  unfold ChiIdentityCancellation.weighted_base_arrow. cbv zeta.
  rewrite thenv_one_substitution by (try apply celv_dimension; destruct sign, side; reflexivity).
  now rewrite base_whisk_substitution, celv_substitution, !subst_thenm.
Qed.

Lemma chi_right_context_shape sign side E X p T u :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  sg_ctx (entries R) =
    chi_right_comparison_type sign side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (v 4) (v 3) (v 2) (v 1) (v 0) ::
    chi_right_base_type sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (v 3) (v 2) (v 1) ::
    sg_ctx (entries L).
Proof.
  cbv zeta.
  refine (eq_trans (f_equal (fun P => sg_ctx (entries P))
    (identity_chi_right_shape sign side E X p T u)) _).
  cbn [entries sg_ctx entry_size seq rev map app part_ty].
  unfold chi_right_base_type, right_cone_base_type, chi_right_comparison_type, right_cone_comparison_type.
  unfold ChiIdentityCancellation.weighted_base_arrow, ChiIdentityCancellation.base_whisk.
  reflexivity.
Qed.

Lemma chi_right_tail_args Σ Γ sign side E X p T u W t z m k :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_args Γ [k; m; z; t; W] (skipn 1 (sg_ctx (entries R)))).
Proof.
  cbv zeta. intros source k_typed. rewrite chi_right_context_shape.
  apply arguments_ext_iff. split; [exact source|].
  rewrite chi_right_base_type_substitution.
  change 4 with (length [m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_args Σ Γ sign side E X p T u W t z m k r :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_tm Γ r (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  derivable Σ (j_args Γ [r; k; m; z; t; W] (sg_ctx (entries R))).
Proof.
  cbv zeta. intros source k_typed r_typed.
  pose proof (chi_right_tail_args Σ Γ sign side E X p T u W t z m k source k_typed) as tail.
  rewrite chi_right_context_shape in tail |- *.
  apply arguments_ext_iff. split; [exact tail|].
  rewrite chi_right_comparison_type_substitution.
  change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_lift_of_cone_typed Σ Γ sign side E X p T u W t z m k r :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_tm Γ r (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  derivable Σ (j_tm Γ (lft R [r; k; m; z; t; W] 0) (mapT W (gen R 0))).
Proof.
  intros L R signed source k_typed r_typed.
  pose proof (chi_right_args Σ Γ sign side E X p T u W t z m k r source k_typed r_typed) as all_args.
  set (prefix := firstn 5 (entries R)).
  assert (shape : Sg Last (prefix ++ [carrier]) = R)
    by apply identity_chi_right_carrier_shape.
  assert (signature : signature_over Σ Γ Last (entries (Sg Last (prefix ++ [carrier]))))
    by now rewrite shape.
  assert (args : derivable Σ (j_args Γ [r; k; m; z; t; W] (sg_ctx (entries (Sg Last (prefix ++ [carrier]))))))
    by now rewrite shape.
  pose proof (last_first_carrier_lift_typed prefix Σ Γ [r; k; m; z; t; W] signature args) as lift.
  assert (count : total entry_size prefix = 5).
  { unfold prefix, R. rewrite identity_chi_right_shape.
    unfold identity_chi_left. now rewrite ChiSourceChange.left_chi_shape. }
  rewrite shape, count in lift. exact lift.
Qed.
