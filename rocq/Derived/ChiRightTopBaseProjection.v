(* The right base projection forgets a change of the final cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FibrationSubstitution LiftCarrierFormation
  PasteSubstitution Presupposition RenamingSound ResidualFormation ResultTypeFormation SourceSubstitution TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightBaseCoordinate ChiRightBaseProjectionSubstitution
  ChiRightCarrierProjections ChiRightConeTopChange ChiRightConeTyping EqualityMapCongruence LastLiftTopChange RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma base_beta_from_lift_typed Σ Γ variance side E X p T u a ell W t z m k r :
  let R := Rsg variance side E X p T u a ell in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ (lft R [r;k;m;z;t;W] 0) (mapT W (gen R 0))) ->
  derivable Σ (j_tm Γ (right_base_cone_naturality variance side E X p T u a ell W t z m k r)
    (eqm W (gen (Lsg variance side T X (thenm T E X a p)) 0)
      (thenm W (gen R 0) (gen (Lsg variance side T X (thenm T E X a p)) 0)
        (lft R [r;k;m;z;t;W] 0) (right_base_projection variance side E X p T u a ell))
      (right_base_cone variance side E X p T a W t z k))).
Proof.
  intros R registry Et Xt Tt pt atype lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & fields).
  exact (right_base_cone_naturality_typed variance side E X p T u a ell Σ Γ W t z m k r
    registry Et Xt Tt pt atype signature fields).
Qed.

Section Base.
Context (variance : sign) (side : side) (E X p T u a ell W t z m k : tm).
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition B := gen (Lsg variance side T X (thenm T E X a p)) 0.
Local Definition C := right_cone_comparison_type variance side E X p T u a ell W t z m k.
Local Definition args := [k;m;z;t;W].
Local Definition lift r := lft R (r :: args) 0.
Local Definition coordinate r := right_base_cone_naturality variance side E X p T u a ell W t z m k r.
Local Definition projection := right_base_projection variance side E X p T u a ell.
Local Definition target := right_base_cone variance side E X p T a W t z k.
Local Definition body := last_lift_top_body R args.
Local Definition equation_body :=
  let w := wk 1 in
  right_base_cone_naturality variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (w W) (w t) (w z) (w m) (w k) (v 0).

Definition chi_right_top_base_projection r r' h :=
  map_path_projection_naturality (gap_at side) W (gen R 0) B C projection body target equation_body r r' h.
Definition chi_right_top_base_projection_type r r' h :=
  map_path_projection_type W (gen R 0) B projection (lift r) (lift r') target (coordinate r) (coordinate r')
    (last_lift_top_change true (gap_at side) R W C args r r' h).

Local Lemma equation_body_at r :
  equation_body[! [r]] = coordinate r.
Proof.
  unfold equation_body, coordinate. rewrite right_base_cone_naturality_substitution.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_top_base_projection_typed Σ Γ r r' h :
  definitions_ok Σ -> signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_args Γ args (skipn 1 (sg_ctx (entries R)))) ->
  derivable Σ (j_ty Γ C) -> derivable Σ (j_tm Γ r C) -> derivable Σ (j_tm Γ r' C) ->
  derivable Σ (j_tm Γ h (eqT C r r')) ->
  derivable Σ (j_tm Γ (chi_right_top_base_projection r r' h) (chi_right_top_base_projection_type r r' h)).
Proof.
  intros registry signed Et Xt Tt pt atype tail C_type r_type r'_type h_type.
  pose proof (right_base_projection_typed variance side E X p T u a ell Σ Γ registry Et Xt Tt pt atype signed)
    as projection_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection_t)) as projection_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [gen R 0] B) projection_type) as (_ & Bt & _).
  set (D := sg_ctx (entries R)). set (top := hd star D).
  destruct (right_cone_carrier_shape variance side E X p T u a ell) as (shape & width).
  fold R in shape, width.
  assert (display : D = top :: skipn 1 D) by (unfold top, D, R; rewrite right_cone_context_shape; reflexivity).
  assert (top_type : top[^ args] = C).
  { unfold top, D, R, C, args. rewrite right_cone_context_shape. cbn [hd].
    rewrite right_cone_comparison_type_substitution.
    change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5 6 7.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  pose proof (last_lift_top_body_typed Σ Γ (firstn 5 (entries R)) 4 args (skipn 1 D) top r) as body_rule.
  cbv zeta in body_rule. rewrite shape, top_type in body_rule.
  destruct (body_rule registry (right_cone_operations variance side E X p T u a ell)
    signed width display tail C_type r_type) as (W_type & R_type & body_type).
  fold body in body_type.
  pose proof (term_context _ _ _ _ body_type) as frame.
  set (Rw := Rsg variance side (wk 1 E) (wk 1 X) (wk 1 p) (wk 1 T) (wk 1 u) (wk 1 a) (wk 1 ell)).
  assert (image : wk_sg 1 R = Rw).
  { unfold R, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (proj_image : wk 1 projection = right_base_projection variance side (wk 1 E) (wk 1 X) (wk 1 p)
    (wk 1 T) (wk 1 u) (wk 1 a) (wk 1 ell)).
  { unfold projection. rewrite SourceSubstitution.wk_as_sub, right_base_projection_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (tgt_image : wk 1 target = right_base_cone variance side (wk 1 E) (wk 1 X) (wk 1 p)
    (wk 1 T) (wk 1 a) (wk 1 W) (wk 1 t) (wk 1 z) (wk 1 k)).
  { unfold target. rewrite SourceSubstitution.wk_as_sub, right_base_cone_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (B_image : wk 1 B = gen (Lsg variance side (wk 1 T) (wk 1 X)
    (thenm (wk 1 T) (wk 1 E) (wk 1 X) (wk 1 a) (wk 1 p))) 0).
  { unfold B. change (wk 1 (gen ?P 0)) with (gen (wk_sg 1 P) 0).
    rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof (fun M S Mt => weaken_typed_term_aligned Σ Γ [C] M S registry frame Mt) as weaken.
  assert (body_equation : derivable Σ (j_tm (C :: Γ) equation_body
    (eqm (wk 1 W) (wk 1 B) (thenm (wk 1 W) (wk 1 (gen R 0)) (wk 1 B) body (wk 1 projection)) (wk 1 target)))).
  { pose proof body_type as lifted.
    change (derivable Σ (j_tm (C :: Γ) (lft (wk_sg 1 R)
      [v 0;wk 1 k;wk 1 m;wk 1 z;wk 1 t;wk 1 W] 0) (mapT (wk 1 W) (gen (wk_sg 1 R) 0)))) in lifted.
    rewrite image in lifted.
    change (wk 1 (gen R 0)) with (gen (wk_sg 1 R) 0).
    rewrite image, proj_image, tgt_image, B_image.
    unfold equation_body, body, last_lift_top_body. rewrite image.
    exact (base_beta_from_lift_typed Σ (C :: Γ) variance side _ _ _ _ _ _ _ _ _ _ _ _ _ registry
      (weaken _ _ Et) (weaken _ _ Xt) (weaken _ _ Tt) (weaken _ _ pt) (weaken _ _ atype) lifted). }
  pose proof (substitute_bound_term Σ Γ C _ equation_body r registry r_type body_equation) as point_equation.
  unfold body in point_equation.
  rewrite subst_eqm, subst_thenm, !SourceSubstitution.subst_args_cancel_wk, last_lift_top_body_at, equation_body_at in point_equation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry point_equation)) as point_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ point_formed) as (_ & _ & target_type & _).
  assert (gap : side_holds (s_gap Eq (gap_at side) C)).
  { unfold C. rewrite ChiRightConeTopChange.right_cone_comparison_shape. apply ChiRightConeTopChange.comparison_gap. }
  assert (path_shape : equality_path_type true (gap_at side) C r r' = eqT C r r').
  { unfold C. rewrite ChiRightConeTopChange.right_cone_comparison_shape. apply ChiRightConeTopChange.comparison_path. }
  assert (h_path : derivable Σ (j_tm Γ h (equality_path_type true (gap_at side) C r r'))) by now rewrite path_shape.
  pose proof (map_path_projection_naturality_typed (gap_at side) W (gen R 0) B C projection body target equation_body r
    Σ Γ r' h registry C_type r_type r'_type gap h_path W_type R_type Bt projection_t target_type
    body_type body_equation) as comparison.
  unfold RelativeMapPathEquations.source, RelativeMapPathEquations.source_equation, body in comparison.
  rewrite !last_lift_top_body_at, !equation_body_at in comparison. exact comparison.
Qed.
End Base.
