(* Push the base projection through the exact pasted return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping
  PullbackConeComparison ResidualFormation ResultTypeFormation UnaryPathAlgebra UnaryWhiskPathCongruence
  SubstitutionJudgment SelfPullCellCoherences SignatureProjectionTyping WhiskeredReturnPostcomposition.
From CaTTExp.Derived Require Import PullbackChiForwardBaseReadout PullbackChiInverseBaseTriangle PullbackChiProjectedReturnBase
  PullbackChiProjectedReturnPasting.
Import ListNotations.

Module P := PullbackChiProjectedReturnPasting.
Module Q := PullbackChiInverseBaseTriangle.
Local Opaque thenm postc glue.
Section Base.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := P.A v s S X t G.
Local Definition B := P.B v s S X t G.
Local Definition H := P.D v s S X t G.
Local Definition D := Q.B v s S X t G.
Local Definition f := P.fwd v s S X t G.
Local Definition q := Q.forget v s S X t G.
Local Definition K := P.pK v s S X t G.
Local Definition L := P.pi_R v s S X t G.
Local Definition a := P.left_map v s S X t G.
Local Definition b := P.right_map v s S X t G.
Local Definition h := P.prefix v s S X t G.
Local Definition m := P.inverse_route_raw v s S X t G.
Local Definition k := P.square v s S X t G.
Local Definition l := P.f_pK v s S X t G.
Local Definition r := P.f_q v s S X t G.
Local Definition j := P.prefix_inverse v s S X t G.
Local Definition raw := P.pullback_chi_projected_return_route v s S X t G.
Local Definition rearranged := whiskered_return A B H f K L a b h m k.
Local Definition post x y path := term (postc (Cel (Hm A H x y) path) D q).
Local Definition start := thenm A H D a q.
Local Definition finish := thenm A H D b q.
Local Definition route := whiskered_return_postcomposition_route A B H D f q K L a b h m k.

Definition pullback_chi_base_return_route :=
  PullbackConeComparison.square_chain A D start finish (post a b raw) (post a b rearranged) route
    (unary_post_path_congruence A H D a b q raw rearranged
      (unary_path_associativity A H a l r b h j k))
    (whiskered_return_postcomposition A B H D f q K L a b h m k).

Theorem pullback_chi_base_return_route_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_return_route (eqq A D start finish (post a b raw) route)).
Proof.
  intros registry St Xt tt family.
  destruct (Q.base_triangle_data_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & Dt & _ & _ & _ & qt & _).
  pose proof (pullback_chi_projected_return_pasting_typed v s S X t G Σ Γ registry St Xt tt family) as comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_type.
  apply typed_cell_endpoints in comparison_type as [_ raw_t].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ raw_t) as [raw_prefix kt].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ raw_prefix) as [ht jt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ht)) as htype.
  apply typed_cell_endpoints in htype as [a_t lt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry kt)) as ktype.
  apply typed_cell_endpoints in ktype as [rt bt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry a_t))) as (_ & _ & As).
  pose proof (Forall_inv As) as At.
  unfold j, P.prefix_inverse, wh in jt.
  apply SignatureProjectionTyping.typed_coherence_arguments in jt.
  cbn [rev app map] in jt.
  apply arguments_ext_iff in jt as [args mt].
  apply arguments_ext_iff in args as [args Lt].
  apply arguments_ext_iff in args as [args Kt].
  apply arguments_ext_iff in args as [_ ft].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [B] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry Kt))) as (_ & _ & Bs).
  pose proof (Forall_inv Bs) as Bt.
  pose proof (wh_typed Σ Γ A B H f K L m registry At Bt Ht ft Kt Lt mt) as jt.
  pose proof (unary_path_associativity_typed Σ Γ A H a l r b h j k At Ht a_t lt rt bt ht jt kt) as assoc.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry assoc)) as assoc_type.
  apply typed_cell_endpoints in assoc_type as [_ reordered].
  pose proof (unary_post_path_congruence_typed Σ Γ A H D a b q raw rearranged _
    At Ht Dt a_t bt qt raw_t reordered assoc) as changed.
  pose proof (whiskered_return_postcomposition_typed Σ Γ A B H D f q K L a b h m k
    At Bt Ht Dt ft qt Kt Lt a_t bt ht mt kt) as distributed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry changed)) as changed_type.
  apply typed_cell_endpoints in changed_type as [raw_post reordered_post].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry raw_post)) as raw_post_type.
  apply typed_cell_endpoints in raw_post_type as [start_t finish_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distributed)) as distributed_type.
  apply typed_cell_endpoints in distributed_type as [_ route_t].
  exact (PullbackConeComparison.square_chain_typed Σ Γ A D start finish _ _ _ _ _
    At Dt start_t finish_t raw_post reordered_post route_t changed distributed).
Qed.
Definition pullback_chi_left_return_base_route :=
  PullbackConeComparison.square_chain A D start finish
    (post a b (P.posted v s S X t G)) (post a b raw) route
    (pullback_chi_projected_return_base v s S X t G) pullback_chi_base_return_route.

Theorem pullback_chi_left_return_base_route_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_return_base_route
    (eqq A D start finish (post a b (P.posted v s S X t G)) route)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_projected_return_base_typed v s S X t G Σ Γ registry St Xt tt family) as base_t.
  pose proof (pullback_chi_base_return_route_typed Σ Γ registry St Xt tt family) as route_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_t)) as base_type.
  apply typed_cell_endpoints in base_type as [left_t middle_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_t)) as left_type.
  apply typed_cell_endpoints in left_type as [start_t finish_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry route_t)) as route_type.
  apply typed_cell_endpoints in route_type as [_ right_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] D)
    (Logic.proj2 (term_presupposition _ _ _ _ registry start_t))) as (_ & Dt & As).
  exact (PullbackConeComparison.square_chain_typed Σ Γ A D start finish _ _ _ _ _
    (Forall_inv As) Dt start_t finish_t left_t middle_t right_t base_t route_t).
Qed.
End Base.
