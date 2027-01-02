(* Read the total arrow of the actual right return at its normalized coordinate paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality DirectedEndpointTransportLaws Presupposition ResidualFormation
  ProductProjectionTyping PullbackLiftTotalArrow RestrictedLiftProjection ResultTypeFormation.
From CaTTExp.Derived Require Import DirectedArrowAtEqualMap PullbackChiRightFirstTotalReadout
  PullbackChiRightProjectedRoundtripTotal PullbackChiRightProjection PullbackChiRightTotalArrowEndpoints.
Module Read := PullbackChiRightFirstTotalReadout.
Module Endpoints := PullbackChiRightTotalArrowEndpoints.
Local Opaque thenm postc glue pre PullbackLiftTotalArrow.move_lift_leg.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Read.W v s S X t G.
Local Definition E := Read.E G.
Local Definition a := Read.old v s S X t G.
Local Definition b := Read.z v s S X t G.
Local Definition x := Read.result_source v s S X t G.
Local Definition y := Read.result_target v s S X t G.
Local Definition m := Read.m v s S X t G.
Local Definition old_source := Endpoints.raw_source v s S X t G.
Local Definition old_target := Endpoints.raw_target v s S X t G.
Local Definition source := pullback_chi_right_total_arrow_source_path v s S X t G.
Local Definition target := pullback_chi_right_total_arrow_target_path v s S X t G.
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg v s W E a b x y source target m.
Local Definition adjust :=
  directed_endpoint_transport_congruence v s W E a b x y old_source old_target source target m m
    (pullback_chi_right_total_arrow_source_endpoint v s S X t G)
    (pullback_chi_right_total_arrow_target_endpoint v s S X t G)
    (reflT (arrv v s W E a b) m).
Definition pullback_chi_right_total_arrow_return :=
  RestrictedLiftProjection.eq_chain v s W E x y (Read.raw v s S X t G)
    (pullback_chi_right_first_total_compared v s S X t G) moved (Read.right_compare v s S X t G) adjust.
Definition pullback_chi_right_total_arrow_return_type := eqT (arrv v s W E x y) (Read.raw v s S X t G) moved.

Theorem pullback_chi_right_total_arrow_return_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_total_arrow_return pullback_chi_right_total_arrow_return_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_right_first_total_raw_typed v s S X t G Σ Γ registry St Xt tt family) as raw_t.
  pose proof (pullback_chi_right_total_arrow_source_endpoint_typed v s S X t G Σ Γ registry St Xt tt family) as se.
  pose proof (pullback_chi_right_total_arrow_target_endpoint_typed v s S X t G Σ Γ registry St Xt tt family) as te.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry se)) as se_form.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry te)) as te_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ se_form) as (source_form & old_source_t & source_t & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ te_form) as (target_form & old_target_t & target_t & _).
  apply typed_cell_endpoints in source_form as [xt atype].
  apply typed_cell_endpoints in target_form as [yt bt].
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ registry St Xt tt family) as (mt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] E)
    (Logic.proj2 (term_presupposition _ _ _ _ registry xt))) as (_ & Et & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (directed_arrow_refl_typed Σ Γ v s W E a b m registry mt) as same_m.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W E a b x y old_source old_target source target m m _ _ _
    Wt Et atype bt xt yt old_source_t old_target_t source_t target_t mt mt se te same_m) as moved_t.
  exact (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ E x y (Read.raw v s S X t G)
    (pullback_chi_right_first_total_compared v s S X t G) moved _ _ registry Wt Et xt yt raw_t moved_t).
Qed.
End Return.
