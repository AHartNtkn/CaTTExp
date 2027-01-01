(* Reading a left-cone arrow after identifying its carrier map with a lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedArrowEquality LaxCommaProjectionTransport DirectedLiftTransportComposition
  DirectedPrecompositionEquality FibrationUnaryWhiskering LiftArrowTransformEquations ProductProjectionTyping
  PullbackLiftTotalArrow RestrictedLiftProjection SphereBridgeTyping.
From CaTTExp.Derived Require Import ChiLeftArrowReadout ChiLeftCoordinates ChiSourceChange FamilyChiTriangleArrows FibrationCommaTyping.
Import ListNotations.

Section Readout.
Context (variance : sign) (side : side) (E T u W t z m f comparison : tm).
Local Definition L := Lsg variance side T E u.
Local Definition U := gen L 0.
Local Definition lift := lft L [m;z;t;W] 0.
Local Definition a := thenm U T E (gen L 1) u.
Local Definition b := gen L 2.
Local Definition f_on x := thenm W U E f x.
Local Definition g_on x := thenm W U E lift x.
Local Definition g_gamma := pre_lift_cell variance side W U E lift a b (gen L 3).
Local Definition f_gamma := pre_lift_cell variance side W U E f a b (gen L 3).
Local Definition origin := thenm W T E t u.
Local Definition l_g := left_lift_arrow_source_path variance side E T u W t z m.
Local Definition r_g := cone_beta L [m;z;t;W] 2.
Local Definition l_f := term (postc (Cel (Hm W U f lift) comparison) E a).
Local Definition r_f := term (postc (Cel (Hm W U f lift) comparison) E b).
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W E.
Local Definition move_from_g := move (g_on a) (g_on b) (f_on a) (f_on b) l_f r_f.
Local Definition f_left := cylinder_endpoint_chain W E (f_on a) (g_on a) origin l_f l_g.
Local Definition f_right := cylinder_endpoint_chain W E (f_on b) (g_on b) z r_f r_g.
Local Definition initial := move origin z (g_on a) (g_on b) l_g r_g m.
Local Definition step1 := move_from_g g_gamma.
Local Definition step2 := move_from_g initial.
Local Definition result := move origin z (f_on a) (f_on b) f_left f_right m.
Local Definition eq1 := directed_precomposition_equality variance side W U E f lift comparison a b (gen L 3).
Local Definition eq2 := lift_transport_arrow_equation variance side W E (g_on a) (g_on b) (f_on a) (f_on b)
  l_f r_f g_gamma initial (left_lift_arrow_readout variance side E T u W t z m).
Local Definition eq3 := lift_endpoint_transport_composition variance side W E origin z (g_on a) (g_on b)
  (f_on a) (f_on b) m l_g r_g l_f r_f.
Local Definition chain := directed_arrow_equality_chain variance side W E (f_on a) (f_on b).

Definition left_cone_arrow_at_map_type := eqT (arrv variance side W E (f_on a) (f_on b)) f_gamma result.
Definition left_cone_arrow_at_map :=
  chain f_gamma step2 result (chain f_gamma step1 step2 eq1 eq2) eq3.

Local Lemma lift_readout_shape :
  left_lift_arrow_readout_type variance side E T u W t z m =
  eqT (arrv variance side W E (g_on a) (g_on b)) g_gamma initial.
Proof.
  cbv [left_lift_arrow_readout_type left_lift_arrow_moved ChiLeftArrowReadout.new_start
    ChiLeftArrowReadout.new_finish ChiLeftArrowReadout.old_start initial move g_gamma g_on a b lift origin l_g r_g U L].
  reflexivity.
Qed.

Theorem left_cone_arrow_at_map_with_paths_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ t (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv variance side W E origin z)) ->
  derivable Σ (j_tm Γ f (mapT W U)) ->
  derivable Σ (j_tm Γ comparison (eqm W U f lift)) ->
  derivable Σ (j_tm Γ left_cone_arrow_at_map left_cone_arrow_at_map_type) /\
  derivable Σ (j_tm Γ f_left (eqm W E (f_on a) origin)) /\
  derivable Σ (j_tm Γ f_right (eqm W E (f_on b) z)).
Proof.
  intros checked Et Tt ut Wt tt zt mt ft compt.
  destruct (lax_comma_generators_typed Σ Γ variance side T E u checked Tt Et ut)
    as (Ut & d1t & d2t & d3t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Tt Et d1t ut) as atype.
  pose proof (chi_into_left_typed Σ Γ variance side E T u W t z m checked Et Tt ut Wt tt zt mt) as lift_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et tt ut) as orig_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et ft atype) as fat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et ft d2t) as fbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et lift_type atype) as gat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et lift_type d2t) as gbt.
  pose proof (sphere_post_equation_typed Σ Γ W U E f lift comparison a checked Wt Ut Et ft lift_type compt atype) as l_ft.
  pose proof (sphere_post_equation_typed Σ Γ W U E f lift comparison b checked Wt Ut Et ft lift_type compt d2t) as r_ft.
  pose proof (directed_precomposition_equality_typed Σ Γ variance side W U E f lift comparison a b (gen L 3)
    Wt Ut Et ft lift_type compt atype d2t d3t) as e1.
  pose proof (left_lift_arrow_readout_typed variance side E T u W t z m Σ Γ checked Tt Et ut Wt tt zt mt) as readout.
  rewrite lift_readout_shape in readout.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W E (g_on a) (g_on b) (f_on a) (f_on b)
    l_f r_f g_gamma initial _ checked Wt Et gat gbt fat fbt l_ft r_ft readout) as e2.
  destruct (left_lift_arrow_paths_typed variance side E T u W t z m Σ Γ checked Tt Et ut Wt tt zt mt)
    as [l_gt r_gt].
  pose proof (lift_endpoint_transport_composition_typed Σ Γ variance side W E origin z (g_on a) (g_on b) (f_on a) (f_on b)
    m l_g r_g l_f r_f Wt Et orig_type zt gat gbt fat fbt mt l_gt r_gt l_ft r_ft) as e3.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ E (f_on a) (f_on b)
    f_gamma step1 step2 _ _ checked Wt Et fat fbt e1 e2) as prefix.
  split.
  - exact (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ E (f_on a) (f_on b)
      f_gamma step2 result _ _ checked Wt Et fat fbt prefix e3).
  - exact (conj (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Et fat gat orig_type l_ft l_gt)
      (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Et fbt gbt zt r_ft r_gt)).
Qed.
End Readout.

Module PrefixedLeftConeArrow.
Section Comparison.
Context (variance : sign) (side : side) (X V a A W i A_t A_z A_m W_t W_z W_m h : tm).
Local Definition L := Lsg variance side V X a.
Local Definition B := gen L 0.
Local Definition left := lft L [A_m;A_z;A_t;A] 0.
Local Definition f := thenm W A B i left.
Local Definition c := thenm B V X (gen L 1) a.
Local Definition d := gen L 2.
Local Definition arrow := gen L 3.
Local Definition at_f j := thenm W B X f j.
Local Definition old := pre_lift_cell variance side W B X f c d arrow.
Local Definition A_start := thenm A V X A_t a.
Local Definition A_lift j := thenm A B X left j.
Local Definition A_moved := PullbackLiftTotalArrow.move_lift_leg variance side A X A_start A_z
  (A_lift c) (A_lift d)
  (left_lift_arrow_source_path variance side X V a A A_t A_z A_m)
  (cone_beta L [A_m;A_z;A_t;A] 2) A_m.
Local Definition A_readout := left_lift_arrow_readout variance side X V a A A_t A_z A_m.
Definition prefixed_left_cone_arrow :=
  ChiTriangleArrowPasting.chi_triangle_reassociated_arrow variance side W A B X i left c d A_moved.
Definition compared_left_cone_arrow :=
  result variance side X V a W W_t W_z W_m f h.
Definition prefixed_left_cone_arrow_comparison :=
  LaxCommaProjectionTransport.chain variance side W X (at_f c) (at_f d) old
    prefixed_left_cone_arrow compared_left_cone_arrow
    (ChiTriangleArrowPasting.chi_triangle_arrow_pasting variance side W A B X i left c d arrow A_moved A_readout)
    (left_cone_arrow_at_map variance side X V a W W_t W_z W_m f h).

Local Lemma left_readout_shape :
  left_lift_arrow_readout_type variance side X V a A A_t A_z A_m =
  eqT (arrv variance side A X (A_lift c) (A_lift d))
    (pre_lift_cell variance side A B X left c d arrow) A_moved.
Proof.
  cbv [left_lift_arrow_readout_type left_lift_arrow_moved ChiLeftArrowReadout.new_start
    ChiLeftArrowReadout.new_finish ChiLeftArrowReadout.old_start A_moved A_lift A_start c d arrow left B L].
  reflexivity.
Qed.

Local Opaque thenm pre_lift_cell PullbackLiftTotalArrow.move_lift_leg.

Theorem prefixed_left_cone_arrow_comparison_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ a (mapT V X)) ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ i (mapT W A)) ->
  derivable Σ (j_tm Γ A_t (mapT A V)) -> derivable Σ (j_tm Γ A_z (mapT A X)) ->
  derivable Σ (j_tm Γ A_m (arrv variance side A X A_start A_z)) ->
  derivable Σ (j_tm Γ W_t (mapT W V)) -> derivable Σ (j_tm Γ W_z (mapT W X)) ->
  derivable Σ (j_tm Γ W_m (arrv variance side W X (thenm W V X W_t a) W_z)) ->
  derivable Σ (j_tm Γ h (eqm W B f (lft L [W_m;W_z;W_t;W] 0))) ->
  derivable Σ (j_tm Γ prefixed_left_cone_arrow_comparison
    (eqT (arrv variance side W X (at_f c) (at_f d)) prefixed_left_cone_arrow compared_left_cone_arrow)).
Proof.
  intros checked Xt Vt atype At Wt it Att Azt Amt Wtt Wzt Wmt ht.
  destruct (lax_comma_generators_typed Σ Γ variance side V X a checked Vt Xt atype)
    as (Bt & d1t & dt & arrow_t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Vt Xt d1t atype) as ct.
  pose proof (chi_into_left_typed _ _ variance side X V a A A_t A_z A_m checked Xt Vt atype At Att Azt Amt) as lt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt At Bt it lt) as ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Xt ft ct) as fct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Xt ft dt) as fdt.
  pose proof (left_lift_arrow_readout_typed variance side X V a A A_t A_z A_m Σ Γ
    checked Vt Xt atype At Att Azt Amt) as lr.
  rewrite left_readout_shape in lr.
  pose proof (ChiTriangleArrowPasting.chi_triangle_arrow_pasting_typed variance side W A B X i left c d arrow A_moved A_readout
    Σ Γ checked Wt At Bt Xt it lt ct dt arrow_t lr) as p.
  destruct (left_cone_arrow_at_map_with_paths_typed variance side X V a W W_t W_z W_m f h
    Σ Γ checked Xt Vt atype Wt Wtt Wzt Wmt ft ht) as (q & _ & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side W X (at_f c) (at_f d)
    old prefixed_left_cone_arrow _ checked p) as [ot pt].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side W X (at_f c) (at_f d)
    old compared_left_cone_arrow _ checked q) as [_ qt].
  exact (LaxCommaProjectionTransport.chain_typed _ _ variance side W X (at_f c) (at_f d)
    old prefixed_left_cone_arrow compared_left_cone_arrow _ _ Wt Xt fct fdt ot pt qt p q).
Qed.
End Comparison.
End PrefixedLeftConeArrow.
