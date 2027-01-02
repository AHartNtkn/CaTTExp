(* The left projection of the actual inverse reads its prescribed total arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedEndpointTransportLaws
  FibrationUnaryWhiskering LiftCarrierFormation LiftArrowTransformEquations Presupposition JudgmentPresentations
  PullbackChiFrame PullbackChiPrefixProjection ResidualFormation ResultTypeFormation UnaryMapEquations LaxCommaProjectionTransport ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiLeftConeProjection ChiSourceChange
  PullbackChiInverse PullbackChiInverseArrow PullbackChiInverseTotal PullbackChiLeftProjection.
Import ListNotations.

Local Opaque thenm pull_sg.
Section Projection.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition L := pulled_chi_left v s S X t G.
Local Definition M := pulled_chi_restricted_left v s S X t G.
Local Definition U := PullbackChiLeftProjection.U S X t G.
Local Definition E := part_of G 0.
Local Definition V := PullbackChiLeftProjection.V v s S X t G.
Local Definition f := PullbackChiLeftProjection.a' v s S X t G.
Local Definition g := PullbackChiLeftProjection.lifted v s S X t G.
Local Definition e := PullbackChiLeftProjection.e S X t G.
Local Definition cmp := PullbackChiLeftProjection.comparison v s S X t G.
Local Definition W := PullbackChiInverse.W v s S X t G.
Local Definition h := PullbackChiInverse.h v s S X t G.
Local Definition z := PullbackChiInverse.z v s S X t G.
Local Definition w := pullback_chi_inverse_arrow v s S X t G.
Local Definition inverse := pullback_chi_inverse v s S X t G.
Local Definition pi := pullback_chi_left_projection v s S X t G.
Local Definition a := thenm W V U h f.
Local Definition aE := thenm W U E a e.
Local Definition yE := thenm W U E z e.
Local Definition restricted := thenm W V E h g.
Local Definition change_source := pullback_chi_source_change W V U E h f g e cmp.
Local Definition keep_target := reflT (mapT W E) yE.
Local Definition raw := post_lift_cell v s W U E a z w e.
Local Definition total := PullbackChiInverse.total_arrow v s S X t G.
Local Definition leg_eq := pullback_chi_inverse_arrow_projection v s S X t G true.
Local Definition moved := pullback_chi_left_cone_arrow v s U E V f g e cmp W h z w.
Local Definition prescribed := pullback_chi_left_rebase_arrow v s U E V f g e cmp W h z total.
Local Definition natural := pullback_chi_left_projection_naturality v s U E V f g e cmp W h z w.
Local Definition image := pullback_chi_left_cone_image v s U E V f g e cmp W h z w.
Local Definition agree := directed_endpoint_transport_congruence v s W E aE yE restricted yE
  change_source keep_target change_source keep_target raw total
  (reflT (eqm W E restricted aE) change_source) (reflT (eqm W E yE yE) keep_target) leg_eq.
Local Definition change_arrow := chi_left_change v s E V g W h yE moved prescribed agree.

Definition pullback_chi_inverse_left_readback := lft M [prescribed;yE;h;W] 0.
Definition pullback_chi_inverse_left_projection :=
  cylinder_endpoint_chain W (gen M 0) (thenm W (gen L 0) (gen M 0) inverse pi) image
    pullback_chi_inverse_left_readback natural change_arrow.

Theorem pullback_chi_inverse_left_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_left_projection
    (eqm W (gen M 0) (thenm W (gen L 0) (gen M 0) inverse pi) pullback_chi_inverse_left_readback)).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & ft & gt & et & cmp_t).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_t.
  pose proof inv_t as into.
  change (derivable Σ (j_tm Γ (lft L [w;z;h;W] 0) (mapT W (gen L 0)))) in into.
  apply term_derivation_iff in into as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args).
  destruct (read_left_cone Σ Γ v s U V f W h z w args) as (Wt & ht & zt & wt).
  pose proof (pullback_chi_left_projection_naturality_typed v s U E V f g e cmp Σ Γ W h z w
    registry Ut Et Vt ft gt et cmp_t args) as natural_t.
  pose proof (thenm_typed Σ Γ W V U h f Wt Vt Ut ht ft) as a_t.
  pose proof (thenm_typed Σ Γ W U E a e Wt Ut Et a_t et) as aEt.
  pose proof (thenm_typed Σ Γ W U E z e Wt Ut Et zt et) as yEt.
  pose proof (thenm_typed Σ Γ W V E h g Wt Vt Et ht gt) as restricted_t.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h f g e cmp
    registry Wt Vt Ut Et ht ft gt et cmp_t) as change_t.
  pose proof (unary_map_refl_typed Σ Γ W E yE Wt Et yEt) as keep_t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E restricted aE change_source registry change_t) as source_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E yE yE keep_target registry keep_t) as target_refl.
  pose proof (pullback_chi_inverse_arrow_projection_typed v s S X t G Σ Γ true
    registry St Xt tt family) as leg_eq_t.
  change (derivable Σ (j_tm Γ leg_eq (eqT (arrv v s W E aE yE) raw total))) in leg_eq_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E aE yE
    raw total leg_eq registry leg_eq_t) as [raw_t total_t].
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W E aE yE restricted yE
    change_source keep_target change_source keep_target raw total _ _ leg_eq
    Wt Et aEt yEt restricted_t yEt change_t keep_t change_t keep_t raw_t total_t
    source_refl target_refl leg_eq_t) as agree_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E restricted yE
    moved prescribed agree registry agree_t) as [moved_t prescribed_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry moved_t)) as arrow_type.
  pose proof (chi_left_change_typed Σ Γ v s E V g W h yE moved prescribed agree
    registry Et Vt gt Wt ht yEt arrow_type moved_t prescribed_t agree_t) as changed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry changed)) as eq_type.
  apply typed_cell_endpoints in eq_type as [image_t output_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen M 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry image_t))) as (_ & Mt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen L 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry inv_t))) as (_ & Lt & _).
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as pi_t.
  pose proof (thenm_typed Σ Γ W (gen L 0) (gen M 0) inverse pi Wt Lt Mt inv_t pi_t) as composed_t.
  exact (cylinder_endpoint_chain_typed _ _ W (gen M 0) _ image pullback_chi_inverse_left_readback
    natural change_arrow Wt Mt composed_t image_t output_t natural_t changed).
Qed.

Definition pullback_chi_inverse_left_square :=
  cylinder_endpoint_chain W (gen M 0) (thenm W (gen L 0) (gen M 0) inverse pi)
    pullback_chi_inverse_left_readback (pullback_chi_inverse_total v s S X t G)
    pullback_chi_inverse_left_projection (pullback_chi_inverse_total_readback v s S X t G).

Theorem pullback_chi_inverse_left_square_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_left_square
    (eqm W (gen M 0) (thenm W (gen L 0) (gen M 0) inverse pi)
      (pullback_chi_inverse_total v s S X t G))).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_inverse_left_projection_typed Σ Γ registry St Xt tt family) as first.
  pose proof (pullback_chi_inverse_total_readback_typed v s S X t G Σ Γ registry St Xt tt family) as second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_type.
  apply typed_cell_endpoints in first_type as [comp middle].
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ registry St Xt tt family) as total_map.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen M 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry middle))) as (_ & Mt & Ws).
  exact (cylinder_endpoint_chain_typed _ _ W (gen M 0) _ pullback_chi_inverse_left_readback
    (pullback_chi_inverse_total v s S X t G) _ _ (Forall_inv Ws) Mt comp middle total_map first second).
Qed.
End Projection.
