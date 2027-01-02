(* Transport an equality of right base arrows to the arrow of the displayed base cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution SelfPullDataSubstitution DirectedEndpointTransportIdentity DirectedEndpointTransportLaws
  LiftArrowTransformEquations ProductProjectionTyping PullbackLiftTotalArrow SelfPullSupportingCoherences UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightBaseCoordinate.
Import ListNotations.

Section Arrow.
Context (v : sign) (s : side) (W E X T p a h z : tm).
Local Definition a0 := thenm W E X (thenm W T E h a) p.
Local Definition a1 := thenm W T X h (thenm T E X a p).
Local Definition end0 := thenm W E X z p.
Local Definition path0 := reverse_map_equality W X a0 a1 (assoc3 W T E X h a p).
Local Definition path1 := reflT (mapT W X) end0.
Definition right_base_arrow_path k k' e :=
  directed_endpoint_transport_congruence v s W X a0 end0 a1 end0 path0 path1 path0 path1 k k'
    (reflT (eqm W X a1 a0) path0) (reflT (eqm W X end0 end0) path1) e.
Definition right_base_arrow_path_identity k :=
  directed_endpoint_transport_identity v s W X a0 end0 a1 end0 path0 path1 k.

Theorem right_base_arrow_path_typed Σ Γ k k' e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ k (right_cone_base_type v s E X p T a W h z)) ->
  derivable Σ (j_tm Γ k' (right_cone_base_type v s E X p T a W h z)) ->
  derivable Σ (j_tm Γ e (eqT (right_cone_base_type v s E X p T a W h z) k k')) ->
  derivable Σ (j_tm Γ (right_base_arrow_path k k' e)
    (eqT (arrv v s W X a1 end0) (right_base_arrow v s E X p T a W h z k) (right_base_arrow v s E X p T a W h z k'))).
Proof.
  intros checked Wt Et Xt Tt pt atype ht zt kt k't e_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et ht atype) as ha_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt ha_t pt) as a0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt atype pt) as ap_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht ap_t) as a1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt zt pt) as end_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Tt Et Xt ht atype pt) as assoc_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt a0t a1t assoc_t) as path0t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Xt end_t) as path1t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W X a1 a0 path0 checked path0t) as cap0.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W X end0 end0 path1 checked path1t) as cap1.
  exact (directed_endpoint_transport_congruence_typed Σ Γ v s W X a0 end0 a1 end0 path0 path1 path0 path1 k k'
    _ _ e Wt Xt a0t end_t a1t end_t path0t path1t path0t path1t kt k't cap0 cap1 e_t).
Qed.

Theorem right_base_arrow_path_identity_typed Σ Γ k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ k (right_cone_base_type v s E X p T a W h z)) ->
  derivable Σ (j_tm Γ (right_base_arrow_path_identity k)
    (eqT (eqT (arrv v s W X a1 end0) (right_base_arrow v s E X p T a W h z k) (right_base_arrow v s E X p T a W h z k))
      (right_base_arrow_path k k (reflT (right_cone_base_type v s E X p T a W h z) k))
      (reflT (arrv v s W X a1 end0) (right_base_arrow v s E X p T a W h z k)))).
Proof.
  intros checked Wt Et Xt Tt pt atype ht zt kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et ht atype) as ha_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt ha_t pt) as a0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt atype pt) as ap_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht ap_t) as a1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt zt pt) as end_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Tt Et Xt ht atype pt) as assoc_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt a0t a1t assoc_t) as path0t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Xt end_t) as path1t.
  exact (directed_endpoint_transport_identity_typed Σ Γ v s W X a0 end0 a1 end0 path0 path1 k
    Wt Xt a0t end_t a1t end_t path0t path1t kt).
Qed.
End Arrow.

Lemma right_base_arrow_path_substitution rho v s W E X T p a h z k k' e :
  sub rho (right_base_arrow_path v s W E X T p a h z k k' e) =
  right_base_arrow_path v s (sub rho W) (sub rho E) (sub rho X) (sub rho T)
    (sub rho p) (sub rho a) (sub rho h) (sub rho z) (sub rho k) (sub rho k') (sub rho e).
Proof.
  unfold right_base_arrow_path, path0, path1, a0, a1, end0.
  unfold directed_endpoint_transport_congruence, gencoh.
  cbn [sub tr_tm]. fold sub.
  rewrite map_rev. cbn [map].
  now rewrite !subst_reflT, !subst_eqm, !subst_thenm, !reverse_map_equality_substitution, !subst_assoc3, !subst_thenm.
Qed.
