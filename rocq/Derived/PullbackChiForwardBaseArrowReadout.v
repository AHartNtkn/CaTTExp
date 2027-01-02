(* Read the full forward square in terms of its explicit directed arrow change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition Presupposition
  PullbackConeComparison ResidualFormation ResultTypeFormation UnaryPathAlgebra.
From CaTTExp.Derived Require Import ChiRightBaseArrowPath ChiRightBaseCoordinate ChiSourceChange
  PullbackChiForwardBaseReadout PullbackChiForwardCarrierBaseProjection.
Import ListNotations.

Module Readout := PullbackChiForwardBaseReadout.
Module Carrier := PullbackChiForwardCarrierBaseProjection.
Local Opaque thenm.

Section Forward.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Readout.W v s S X t G.
Local Definition B := Readout.B v s S X t G.
Local Definition a := Readout.img v s S X t G (Readout.raw v s S X t G).
Local Definition b := Readout.img v s S X t G (Readout.left v s S X t G).
Local Definition c := Readout.left_base v s S X t G.
Local Definition d := Readout.right_base v s S X t G.
Local Definition p := Readout.post_path v s S X t G (Readout.raw v s S X t G)
  (Readout.left v s S X t G) (Readout.first v s S X t G).
Local Definition q := Readout.left_beta v s S X t G.
Local Definition r := Readout.base_path v s S X t G.
Local Definition r' :=
  let E := Readout.E G in
  let V := Readout.V v s S X t G in
  let a := Readout.a v s S X t G in
  let p := Readout.p G in
  let h := Readout.h v s S X t G in
  let z := Readout.z v s S X t G in
  let k := Readout.k0 v s S X t G in
  let k' := Readout.k1 v s S X t G in
  chi_left_change v s X V (thenm V E X a p) W h (thenm W E X z p)
    (right_base_arrow v s E X p V a W h z k)
    (right_base_arrow v s E X p V a W h z k')
    (right_base_arrow_path v s W E X V p a h z k k' (Carrier.kp v s S X t G)).
Local Definition chain := cylinder_endpoint_chain W B.

Definition pullback_chi_forward_projected_base_arrow_path :=
  chain a b d p (chain b c d q r').
Definition pullback_chi_forward_base_arrow_readout :=
  PullbackConeComparison.square_chain W B a d
    (Readout.source v s S X t G) (Readout.pullback_chi_forward_projected_base_path v s S X t G)
    pullback_chi_forward_projected_base_arrow_path
    (pullback_chi_forward_base_readout v s S X t G)
    (unary_path_tail_congruence W B a b d p (chain b c d q r) (chain b c d q r')
      (unary_path_tail_congruence W B b c d q r r'
        (pullback_chi_forward_carrier_base_arrow_readout v s S X t G))).

Theorem pullback_chi_forward_base_arrow_readout_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_base_arrow_readout
    (eqq W B a d (Readout.source v s S X t G) pullback_chi_forward_projected_base_arrow_path)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_base_readout_typed v s S X t G Σ Γ registry St Xt tt family) as readout.
  pose proof (pullback_chi_forward_carrier_base_arrow_readout_typed v s S X t G Σ Γ registry St Xt tt family)
    as arrow.
  change (derivable Σ (j_tm Γ (pullback_chi_forward_carrier_base_arrow_readout v s S X t G) (eqq W B c d r r'))) in arrow.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout)) as readout_type.
  apply typed_cell_endpoints in readout_type as [source_t projected_t].
  pose proof (Readout.chain_inputs _ _ _ _ _ _ _ _ _ projected_t) as [pt tail].
  pose proof (Readout.chain_inputs _ _ _ _ _ _ _ _ _ tail) as [qt rt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry arrow)) as arrow_type.
  apply typed_cell_endpoints in arrow_type as [_ r't].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pt)) as ptype.
  apply typed_cell_endpoints in ptype as [a_t bt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry qt)) as qtype.
  apply typed_cell_endpoints in qtype as [_ ct].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as rtype.
  apply typed_cell_endpoints in rtype as [_ dt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry a_t))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (unary_path_tail_congruence_typed Σ Γ W B b c d q r r' _ Wt Bt bt ct dt qt rt r't arrow) as inner.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inner)) as inner_type.
  apply typed_cell_endpoints in inner_type as [_ tail'].
  pose proof (unary_path_tail_congruence_typed Σ Γ W B a b d p (chain b c d q r) (chain b c d q r') _ Wt Bt a_t bt dt pt tail tail' inner) as outer.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry outer)) as outer_type.
  apply typed_cell_endpoints in outer_type as [_ projected_t'].
  exact (PullbackConeComparison.square_chain_typed Σ Γ W B a d _ _ _ _ _ Wt Bt a_t dt source_t projected_t projected_t'
    readout outer).
Qed.
End Forward.
