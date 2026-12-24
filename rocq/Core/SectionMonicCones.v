(* A monic section leg identifies section lifts of any two cones over
   the same test map, with the comparison over that map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.ExtensionSections Core.MonicCancellation.
From CaTTExp Require Import Core.SectionConeEvaluationPath Core.SectionConeProjection.
Import ListNotations.
Module Cone := SectionConeEvaluationPath.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation P := extension_sections_signature.
Local Abbreviation J := extension_sections_object.
Local Abbreviation W := (v 5).
Local Abbreviation D := Cone.domain.
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation B := (v 0).
Local Abbreviation m := Cone.m.
Local Definition e := mp D M (v 9).
Local Definition left := Cone.triangle.
Local Definition right := eqn D R (tm (cmp e m)) Cone.projection (v 10).

Local Definition diagonal := pull st M R (tm m) M (tm m).
Local Definition diag_left := p_up st M R (tm m) M (tm m).
Local Definition diag_right := p_down st M R (tm m) M (tm m).
Local Definition diag_path := eqn diagonal M diag_left diag_right (v 11).
Local Definition diag_projection := post_ cell diag_path m.
Definition section_monic_cones_context :=
  fold_left (@extend K) [Cone.H; eq_ty right; eq_ty diag_path;
    eqv (eq_ty diag_projection) (pf diag_projection) (p_cell st M R (tm m) M (tm m))] P.
Local Abbreviation G := section_monic_cones_context.
Local Definition between := thn cell left (turn cell right).
Local Definition cancel_args :=
  subs [M; R; tm m; D; tm Cone.e0; tm e; pf between; v 11; v 12].
Local Lemma cancel_args_ok : ok_sub K bare_kernel G cancel_args monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition joined := subst_tm monic_cancellation_path cancel_args.
Local Definition joined_projection := subst_tm monic_cancellation_over_base cancel_args.
Local Definition projected := post_ cell (eqn D M (tm Cone.e0) (tm e) joined) m.

Module Normalize.
Local Definition H : Ty K := ob 0 1.
Local Definition a := eqn (v 0) (v 1) (v 2) (v 4) (v 5).
Local Definition b := eqn (v 0) (v 1) (v 3) (v 4) (v 6).
Local Definition x := eqn (v 0) (v 1) (v 2) (v 3) (v 7).
Definition context :=
  ctx_of [star; star; H; H; H; eq_ty a; eq_ty b; eq_ty x;
    eqv (eq_ty x) (pf x) (pf (thn cell a (turn cell b)))].
Definition goal := eqv (eq_ty b) (pf (thn cell (turn cell x) a)) (pf b).
Definition comparison := coh_ cell context goal (ids 9).
Lemma comparison_ok : ok_tm K bare_kernel context comparison goal.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Normalize.

Local Definition normalization_prefix :=
  subs [D; R; lhs left; lhs right; rhs left; pf left; pf right; pf projected].
Local Lemma normalization_prefix_ok :
  ok_sub K bare_kernel G normalization_prefix (Brep.take 8 Normalize.context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition normalization_args := sub_extend normalization_prefix joined_projection.
Local Lemma normalization_args_ok : ok_sub K bare_kernel G normalization_args Normalize.context.
Proof. apply ok_snoc; [exact normalization_prefix_ok|exact (snd (monic_cancellation_at _ _ cancel_args_ok))]. Qed.
Local Definition comparison := subst_tm Normalize.comparison normalization_args.
Local Definition cone_args :=
  sub_extend (sub_extend (sub_extend (ids 10) joined) (pf right)) comparison.
Local Lemma cone_args_ok : ok_sub K bare_kernel G cone_args section_cone_path_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ normalization_args_ok eq_refl _ _ Normalize.comparison_ok)].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact (fst (monic_cancellation_at _ _ cancel_args_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition section_monic_cones_path := subst_tm section_cone_path cone_args.
Definition section_monic_cones_projection := subst_tm section_cone_projection cone_args.
Definition other_lift := Cone.lift_with (v 9) (v 10).
Local Definition l := eqn W J extension_sections_lift other_lift section_monic_cones_path.
Local Definition after_projection := post_ cell l (mp J B extension_sections_projection).
Local Definition left_path := eqn W B (v 6) (lhs after_projection) extension_sections_lift_over_base.
Local Definition right_path := eqn W B (v 6) (rhs after_projection)
  (subst_tm extension_sections_lift_over_base (sub_extend (sub_extend (ids 7) (v 9)) (v 10))).
Local Definition projection_type := eqv (eq_ty after_projection) (pf after_projection)
  (pf (thn cell (turn cell left_path) right_path)).
Theorem section_monic_cones_ok :
  (ok_tm K bare_kernel G section_monic_cones_path (eq_ty l) *
   ok_tm K bare_kernel G section_monic_cones_projection projection_type)%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ section_cone_path_ok).
  - exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ section_cone_projection_ok).
Qed.
Print Assumptions section_monic_cones_ok.
