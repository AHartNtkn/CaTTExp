(* Reindex the open retraction and dependent comparison in an ambient extension. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ProjectedTelescopeWeakening
  RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedTowerSubstitution
  RelativeProjectedTowerSyntax RenamingSound RenamingSyntax SourceSubstitution UnaryPostCongruence UnaryPostWhiskTemplate.
Import ListNotations.

Lemma relative_projected_open_native_body W X D d level :
  relative_raw_hom level = Hom (Some ([W],X)) 1 (faces (relative_raw_hom level)) ->
  RelativeProjectedTowerJudgments.open_native D d level =
    UnaryPostCongruence.F W X D d (faces (relative_raw_hom level)).
Proof.
  intro shape.
  unfold RelativeProjectedTowerJudgments.open_native, RelativeProjectedTowerSyntax.native,
    RelativeProjectedTowerSyntax.H,relative_projected_level_substitution,UnaryPostCongruence.F.
  exact (f_equal (fun H => term (postc
    (Cel (sub_hom (fun i => var (1+i)) H) (var 0)) (wk 1 D) (wk 1 d))) shape).
Qed.

Local Lemma comparison_frame_substitution rho T :
  sub_ty (up_sub 3 rho) (wk_ty 2 T) = wk_ty 2 (sub_ty (up_sub 1 rho) T).
Proof.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 2 (up_sub 1 rho i)) T).
  - apply sub_ty_comp. intros [|i]; [reflexivity|].
    change (up_sub 3 rho (3+i) = wk 2 (up_sub 1 rho (1+i))).
    now rewrite !up_sub_shift,wk_add.
  - symmetry. apply sub_ty_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Section Weaken.
Context (Sigma : list opaque) (Gamma frame : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Local Definition n := length frame.
Local Definition shift i := var (n+i).
Local Definition moved := relative_projected_level_substitution level shift.

Local Definition Raw := RelativeProjectedTowerJudgments.Raw level.
Local Definition A := RelativeProjectedTowerJudgments.A D d level.
Local Definition C := RelativeProjectedTowerJudgments.C W X level.
Local Definition R := RelativeProjectedTowerJudgments.R W X B p level.
Local Definition Raw' := RelativeProjectedTowerJudgments.Raw moved.
Local Definition A' := RelativeProjectedTowerJudgments.A (wk n D) (wk n d) moved.
Local Definition C' := RelativeProjectedTowerJudgments.C (wk n W) (wk n X) moved.
Local Definition R' := RelativeProjectedTowerJudgments.R (wk n W) (wk n X) (wk n B) (wk n p) moved.
Local Definition body t := sub (up_sub 1 shift) t.

Theorem relative_projected_level_reflection_weaken G unit eta :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_typed Sigma (frame ++ Gamma) (wk n W) (wk n X) (wk n B) (wk n p) (wk n D) (wk n d) moved ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 Raw)) ->
  derivable Sigma (j_tm (Raw :: Gamma) unit (RelativeProjectedTowerJudgments.returns W X D d level G)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 (RelativeProjectedTowerJudgments.covers W X D d level G))) ->
  derivable Sigma (j_tm (A' :: frame ++ Gamma) (body G) (wk_ty 1 Raw')) /\
  derivable Sigma (j_tm (Raw' :: frame ++ Gamma) (body unit)
    (RelativeProjectedTowerJudgments.returns (wk n W) (wk n X) (wk n D) (wk n d) moved (body G))) /\
  derivable Sigma (j_tm (R' :: C' :: A' :: frame ++ Gamma) (sub (up_sub 3 shift) eta)
    (wk_ty 2 (RelativeProjectedTowerJudgments.covers (wk n W) (wk n X) (wk n D) (wk n d) moved (body G)))).
Proof.
  intros checked framed typed shifted G_t unit_t eta_t.
  unfold Raw,A,C,R in G_t,unit_t,eta_t.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) as shape.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ shifted) as moved_shape.
  assert (based : base_of (relative_raw_hom level) <> None) by (rewrite shape at 1; discriminate).
  pose proof (weaken_projected_body Sigma Gamma frame checked framed _ _ _ G_t) as G_t'.
  pose proof (weaken_projected_body Sigma Gamma frame checked framed _ _ _ unit_t) as unit_t'.
  pose proof (weaken_projected_pair_body Sigma Gamma frame checked framed _ _ _ _ _ eta_t) as eta_t'.
  unfold ProjectedTelescopeWeakening.weakTy,ProjectedTelescopeWeakening.weakTm in G_t',unit_t',eta_t'.
  unfold ProjectedTelescopeWeakening.shift,ProjectedTelescopeWeakening.n in G_t',unit_t',eta_t'.
  fold n shift in G_t',unit_t',eta_t'.
  unfold RelativeProjectedTowerJudgments.returns in unit_t'.
  unfold RelativeProjectedTowerJudgments.covers in eta_t'.
  rewrite subst_wk_ty in G_t'.
  rewrite comparison_frame_substitution in eta_t'.
  rewrite !subst_eqT, !compose_open_terms_substitution in unit_t',eta_t'.
  rewrite !subst_wk_ty in unit_t',eta_t'.
  rewrite <- !(relative_projected_open_native_body _ _ _ _ _ shape) in unit_t',eta_t'.
  rewrite !relative_projected_native_open_substitution in unit_t',eta_t' by exact based.
  unfold RelativeProjectedTowerJudgments.Raw,RelativeProjectedTowerJudgments.A in G_t',unit_t',eta_t'.
  rewrite <- !ty_of_substitution in G_t',unit_t',eta_t'.
  try rewrite <- (ty_of_substitution shift (relative_raw_hom level)) in G_t'.
  try rewrite <- (ty_of_substitution shift (relative_raw_hom level)) in unit_t'.
  rewrite !unary_post_result_hom_substitution in G_t',eta_t' by
    (try exact based; exact (relative_level_raw_nonempty _ _ _ _ _ _ _ _ _ typed)).
  unfold RelativeProjectedTowerJudgments.C,RelativeProjectedTowerJudgments.O,RelativeProjectedTowerJudgments.R in eta_t'.
  fold (RelativeProjectedTowerSyntax.C W X level) in eta_t'.
  rewrite RelativeProjectedTowerSubstitution.C_substitution,
    RelativeProjectedTowerSubstitution.R_substitution in eta_t'.
  fold moved in G_t',unit_t',eta_t'.
  unfold shift in G_t',unit_t',eta_t'. rewrite <- !wk_as_sub in G_t',unit_t',eta_t'.
  rewrite <- (wk_as_sub n D), <- (wk_as_sub n d), <- (wk_as_sub n B), <- (wk_as_sub n p) in eta_t'.
  unfold RelativeProjectedTowerSubstitution.changed in eta_t'.
  rewrite !(relative_projected_open_native_body _ _ _ _ _ moved_shape) in unit_t',eta_t'.
  exact (conj G_t' (conj unit_t' eta_t')).
Qed.
End Weaken.
