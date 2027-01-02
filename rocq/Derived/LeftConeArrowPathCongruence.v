(* Transport the left-cone arrow readout along a comparison of the input paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition DirectedArrowEquality DirectedEndpointTransportLaws
  FibrationUnaryWhiskering Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  SelfPullSupportingCoherences SphereBridgeTyping UnaryPathAlgebra UnaryWhiskPathCongruence.
From CaTTExp.Derived Require Import ChiSourceChange ChiLeftArrowReadout FibrationCommaTyping LeftConeArrowAtMap.
Import ListNotations.

Module Readout := LeftConeArrowAtMap.
Local Opaque thenm postc pre glue cone_beta PullbackLiftTotalArrow.move_lift_leg.
Section Congruence.
Context (v : sign) (s : side) (E T a W h z m f p q e : tm).
Local Definition L := Lsg v s T E a.
Local Definition U := gen L 0.
Local Definition k := lft L [m;z;h;W] 0.
Local Definition source_projection := thenm U T E (gen L 1) a.
Local Definition target_projection := gen L 2.
Local Definition f_on x := thenm W U E f x.
Local Definition k_on x := thenm W U E k x.
Local Definition origin := thenm W T E h a.
Local Definition source := f_on source_projection.
Local Definition target := f_on target_projection.
Local Definition source_beta := Readout.l_g v s E T a W h z m.
Local Definition target_beta := Readout.r_g v s E T a W h z m.
Local Definition post x path := term (postc (Cel (Hm W U f k) path) E x).
Local Definition post_comparison x := unary_post_path_congruence W U E f k x p q e.
Local Definition compare x y beta :=
  unary_path_head_congruence W E (f_on x) (k_on x) y (post x p) (post x q) beta (post_comparison x).

Definition left_cone_arrow_path_congruence :=
  directed_endpoint_transport_congruence v s W E origin z source target
    (Readout.f_left v s E T a W h z m f p) (Readout.f_right v s E T a W h z m f p)
    (Readout.f_left v s E T a W h z m f q) (Readout.f_right v s E T a W h z m f q)
    m m (compare source_projection origin source_beta) (compare target_projection z target_beta)
    (reflT (arrv v s W E origin z) m).
Definition left_cone_arrow_path_congruence_type :=
  eqT (arrv v s W E source target)
    (Readout.result v s E T a W h z m f p) (Readout.result v s E T a W h z m f q).

Theorem left_cone_arrow_path_congruence_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ a (mapT T E)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv v s W E origin z)) -> derivable Σ (j_tm Γ f (mapT W U)) ->
  derivable Σ (j_tm Γ p (eqm W U f k)) -> derivable Σ (j_tm Γ q (eqm W U f k)) ->
  derivable Σ (j_tm Γ e (eqq W U f k p q)) ->
  derivable Σ (j_tm Γ left_cone_arrow_path_congruence left_cone_arrow_path_congruence_type).
Proof.
  intros registry Et Tt a_t Wt ht zt mt ft pt qt higher.
  destruct (lax_comma_generators_typed Σ Γ v s T E a registry Tt Et a_t) as (Ut & s_t & t_t & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Tt Et s_t a_t) as src_t.
  pose proof (chi_into_left_typed Σ Γ v s E T a W h z m registry Et Tt a_t Wt ht zt mt) as kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et ht a_t) as ot.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et ft src_t) as fa.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et ft t_t) as fz.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et kt src_t) as ka.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et kt t_t) as kz.
  destruct (left_lift_arrow_paths_typed v s E T a W h z m Σ Γ registry Tt Et a_t Wt ht zt mt) as [left right].
  assert (projected : forall x, derivable Σ (j_tm Γ x (mapT U E)) ->
    derivable Σ (j_tm Γ (post_comparison x) (eqq W E (f_on x) (k_on x) (post x p) (post x q)))).
  { intros x xt.
    exact (unary_post_path_congruence_typed Σ Γ W U E f k x p q e Wt Ut Et ft kt xt pt qt higher). }
  assert (make_compare : forall x y beta, derivable Σ (j_tm Γ x (mapT U E)) ->
    derivable Σ (j_tm Γ (f_on x) (mapT W E)) -> derivable Σ (j_tm Γ (k_on x) (mapT W E)) ->
    derivable Σ (j_tm Γ y (mapT W E)) -> derivable Σ (j_tm Γ beta (eqm W E (k_on x) y)) ->
    derivable Σ (j_tm Γ (compare x y beta) (eqq W E (f_on x) y
      (cylinder_endpoint_chain W E (f_on x) (k_on x) y (post x p) beta)
      (cylinder_endpoint_chain W E (f_on x) (k_on x) y (post x q) beta)))).
  { intros x y beta xt fxt kxt yt betat.
    pose proof (projected x xt) as proj_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry proj_t)) as proj_type.
    apply typed_cell_endpoints in proj_type as [first second].
    exact (unary_path_head_congruence_typed Σ Γ W E _ _ _ _ _ _ _ Wt Et fxt kxt yt first second betat proj_t). }
  destruct (left_cone_arrow_at_map_with_paths_typed v s E T a W h z m f p Σ Γ
    registry Et Tt a_t Wt ht zt mt ft pt) as (_ & lp & rp).
  destruct (left_cone_arrow_at_map_with_paths_typed v s E T a W h z m f q Σ Γ
    registry Et Tt a_t Wt ht zt mt ft qt) as (_ & lq & rq).
  pose proof (directed_arrow_refl_typed Σ Γ v s W E origin z m registry mt) as id.
  unfold left_cone_arrow_path_congruence, left_cone_arrow_path_congruence_type, Readout.result.
  refine (directed_endpoint_transport_congruence_typed Σ Γ v s W E origin z source target
    (Readout.f_left v s E T a W h z m f p) (Readout.f_right v s E T a W h z m f p)
    (Readout.f_left v s E T a W h z m f q) (Readout.f_right v s E T a W h z m f q)
    m m (compare source_projection origin source_beta) (compare target_projection z target_beta)
    (reflT (arrv v s W E origin z) m) Wt Et ot zt fa fz lp rp lq rq mt mt _ _ id).
  - exact (make_compare source_projection origin source_beta src_t fa ka ot left).
  - exact (make_compare target_projection z target_beta t_t fz kz zt right).
Qed.
End Congruence.
