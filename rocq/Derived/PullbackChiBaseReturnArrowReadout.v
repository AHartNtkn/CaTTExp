(* Compare the directed evaluation of the corrected χ path to its normalized base return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition LiftCarrierFormation Presupposition
  ProductProjectionTyping ResidualFormation ResultTypeFormation SelfPullSupportingCoherences TermFormation UnaryPathAlgebra SignatureProjectionTyping SubstitutionJudgment UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRightBaseCoordinate LeftConeArrowPathCongruence LeftConeArrowPathNaturality
  PullbackChiBaseReturnReadout PullbackChiBaseReturnRoute PullbackChiForwardBaseReadout
  PullbackChiForwardBaseReturnTail PullbackChiInverseBaseTriangle PullbackChiRightProjection.
Import ListNotations.

Module R := PullbackChiBaseReturnReadout.
Module T := PullbackChiForwardBaseReturnTail.
Module F := PullbackChiForwardBaseReadout.
Module B := PullbackChiInverseBaseTriangle.
Local Opaque thenm postc pre glue.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := R.A v s S X t G.
Local Definition C := R.D v s S X t G.
Local Definition E := F.E G.
Local Definition V := F.V v s S X t G.
Local Definition P := F.p G.
Local Definition u := F.a v s S X t G.
Local Definition a := thenm V E X u P.
Local Definition h := F.h v s S X t G.
Local Definition z := thenm W E X (F.z v s S X t G) P.
Local Definition m := right_base_arrow v s E X P V u W h (F.z v s S X t G) (F.k1 v s S X t G).
Local Definition f := R.a v s S X t G.
Local Definition x := R.x v s S X t G.
Local Definition d := T.d v s S X t G.
Local Definition initial := R.initial v s S X t G.
Local Definition normal := R.transformed v s S X t G.
Local Definition attached := T.attached v s S X t G.
Local Definition chain := cylinder_endpoint_chain W C.
Local Definition first := chain f x d initial attached.
Local Definition second := chain f x d normal attached.
Local Definition compare :=
  unary_path_head_congruence W C f x d initial normal attached
    (pullback_chi_base_return_readout v s S X t G).

Definition pullback_chi_base_return_arrow_readout :=
  left_cone_arrow_path_congruence v s X V a W h z m f first second compare.
Definition pullback_chi_base_return_arrow_readout_type :=
  left_cone_arrow_path_congruence_type v s X V a W h z m f first second.

Definition pullback_chi_base_return_arrow_naturality :=
  left_cone_arrow_path_naturality v s X V a W h z m f first second compare.
Definition pullback_chi_base_return_arrow_naturality_type :=
  left_cone_arrow_path_naturality_type v s X V a W h z m f first second compare.

Local Lemma pullback_chi_base_return_arrow_data Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_return_arrow_readout pullback_chi_base_return_arrow_readout_type) /\
  derivable Σ (j_tm Γ pullback_chi_base_return_arrow_naturality pullback_chi_base_return_arrow_naturality_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_base_return_readout_typed v s S X t G Σ Γ registry St Xt tt family) as base_t.
  pose proof (pullback_chi_forward_base_return_tail_typed v s S X t G Σ Γ registry St Xt tt family) as forward.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward)) as forward_type.
  apply typed_cell_endpoints in forward_type as [_ forward_chain].
  destruct (F.chain_inputs _ _ _ _ _ _ _ _ _ forward_chain) as [_ rev_t].
  unfold UnaryArrowTransport.reverse_map_equality in rev_t.
  apply SignatureProjectionTyping.typed_coherence_arguments in rev_t.
  cbn [rev app map] in rev_t.
  apply arguments_ext_iff in rev_t as [_ attached_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry attached_t)) as attached_type.
  apply typed_cell_endpoints in attached_type as [xt dt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_t)) as base_type.
  apply typed_cell_endpoints in base_type as [initial_t normal_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry initial_t)) as initial_type.
  apply typed_cell_endpoints in initial_type as [ft _].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] C)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Ct & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (unary_path_head_congruence_typed Σ Γ W C f x d initial normal attached _
    Wt Ct ft xt dt initial_t normal_t attached_t base_t) as higher.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry higher)) as higher_type.
  apply typed_cell_endpoints in higher_type as [first_t second_t].
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & Pt & _ & Vt & _ & _ & _ & _ & ut & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt ut Pt) as atype.
  change (derivable Σ (j_tm Γ (lft (Lsg v s V X a) [m;z;h;W] 0) (mapT W C))) in dt.
  apply term_derivation_iff in dt as (premises & rule & prems).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule prems) as (_ & _ & _ & args).
  destruct (read_left_cone Σ Γ v s X V a W h z m args) as (_ & ht & zt & mt).
  split.
  - exact (left_cone_arrow_path_congruence_typed v s X V a W h z m f first second compare Σ Γ
      registry Xt Vt atype Wt ht zt mt ft first_t second_t higher).
  - exact (left_cone_arrow_path_naturality_typed v s X V a W h z m f first second compare Σ Γ
      registry Xt Vt atype Wt ht zt mt ft first_t second_t higher).
Qed.

Theorem pullback_chi_base_return_arrow_readout_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_return_arrow_readout pullback_chi_base_return_arrow_readout_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (pullback_chi_base_return_arrow_data Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_base_return_arrow_naturality_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_return_arrow_naturality pullback_chi_base_return_arrow_naturality_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (pullback_chi_base_return_arrow_data Σ Γ registry St Xt tt family)).
Qed.
End Return.
