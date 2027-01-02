(* Read the base route through the inverse agreement and explicit forward arrow change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition PathTailCancellationReadout Presupposition
  ProductProjectionTyping PullbackConeComparison ResidualFormation ResultTypeFormation UnaryArrowTransport
  WhiskeredPathRebasePasting WhiskeredReturnPostcomposition.
From CaTTExp.Derived Require Import PullbackChiBaseReturnRoute PullbackChiForwardBaseReadout
  PullbackChiForwardBaseReturnTail PullbackChiInverseBaseTriangle PullbackChiProjectedReturnBase
  PullbackChiProjectedReturnPasting.
Import ListNotations.

Module P := PullbackChiProjectedReturnPasting.
Module Q := PullbackChiInverseBaseTriangle.
Module R := PullbackChiBaseReturnRoute.
Module T := PullbackChiForwardBaseReturnTail.
Module I := FromAgreement.
Local Opaque thenm glue postc.
Local Opaque P.posted P.prefix P.square P.inverse_route_raw.
Local Opaque P.f_pK P.f_q P.pi_R P.left_map P.right_map P.fwd Q.forget T.forward T.attached.
Section Readout.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := R.A v s S X t G.
Local Definition B := R.B v s S X t G.
Local Definition H := R.H v s S X t G.
Local Definition D := R.D v s S X t G.
Local Definition f := R.f v s S X t G.
Local Definition a := R.start v s S X t G.
Local Definition x := R.finish v s S X t G.
Local Definition q := R.q v s S X t G.
Local Definition K := R.K v s S X t G.
Local Definition L := R.L v s S X t G.
Local Definition b := thenm B H D K q.
Local Definition c := thenm B H D L q.
Local Definition d := T.d v s S X t G.
Local Definition e := I.left v s S X t G.
Local Definition y := Q.right_cone v s S X t G.
Local Definition J := I.J v s S X t G.
Local Definition g := I.a v s S X t G.
Local Definition left_cone := I.at_left v s S X t G.
Local Definition chi := I.f v s S X t G.
Local Definition nested := thenm B J D g (thenm J H D chi q).
Local Definition middle := term (postc (Cel (Hm B H K L) (R.m v s S X t G)) D q).
Local Definition chain := cylinder_endpoint_chain.
Local Definition head :=
  chain A D a (WhiskeredReturnPostcomposition.first A B H D f q K) (thenm A B D f b)
    (R.post v s S X t G (R.a v s S X t G) (P.f_pK v s S X t G) (R.h v s S X t G))
    (assoc3 A B H D f K q).
Local Definition last := chain A D (thenm A B D f c) (T.a v s S X t G) x
  (T.prefix v s S X t G) (T.original v s S X t G).
Local Definition il :=
  chain B D e nested b
    (reverse_map_equality B D nested e (wh B J D g (thenm J H D chi q) left_cone (I.lb v s S X t G)))
    (reverse_map_equality B D b nested (assoc3 B J H D g chi q)).
Local Definition ir := I.rb v s S X t G.
Local Definition invp := I.via_agreement v s S X t G.
Local Definition invh := I.pullback_chi_inverse_base_return_pasting v s S X t G.
Local Definition forward := chain A D (thenm A B D f c) (T.a v s S X t G) d
  (T.prefix v s S X t G) (T.forward v s S X t G).
Local Definition tailh := reverse_map_equality A D x d (T.attached v s S X t G).
Local Definition forwardh := pullback_chi_forward_base_return_tail v s S X t G.
Local Definition transformed :=
  whiskered_path_rebase_target A B D f a b c d e x y head il ir invp tailh forward.
Local Definition rebasing :=
  whiskered_path_rebase_pasting A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh.
Local Definition initial := R.post v s S X t G (R.a v s S X t G) (R.b v s S X t G)
  (P.posted v s S X t G).

Definition pullback_chi_base_return_readout :=
  PullbackConeComparison.square_chain A D a x initial (R.route v s S X t G) transformed
    (pullback_chi_left_return_base_route v s S X t G) rebasing.

Local Lemma source_shape :
  whiskered_path_rebase_source A B D f a b c x head middle last = R.route v s S X t G.
Proof.
  unfold whiskered_path_rebase_source, R.route, whiskered_return_postcomposition_route,
    head, middle, last, T.prefix, T.original, R.post, R.start, R.finish.
  reflexivity.
Qed.

Theorem pullback_chi_base_return_readout_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_return_readout (eqq A D a x initial transformed)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_left_return_base_route_typed v s S X t G Σ Γ registry St Xt tt family) as main.
  pose proof (I.pullback_chi_inverse_base_return_pasting_typed v s S X t G Σ Γ registry St Xt tt family) as inverse.
  pose proof (pullback_chi_forward_base_return_tail_typed v s S X t G Σ Γ registry St Xt tt family) as fwd.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry main)) as main_type.
  apply typed_cell_endpoints in main_type as [initial_t route_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry initial_t)) as initial_type.
  apply typed_cell_endpoints in initial_type as [at0 xt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] D)
    (Logic.proj2 (term_presupposition _ _ _ _ registry at0))) as (_ & Dt & As).
  pose proof (Forall_inv As) as At.
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ route_t) as [head_t tail_t].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ tail_t) as [pre_t last_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse)) as inverse_type.
  apply typed_cell_endpoints in inverse_type as [inverse_start inverse_end].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ inverse_start) as [ilt inverse_tail].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ inverse_tail) as [mt irt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as midtype.
  apply typed_cell_endpoints in midtype as [bt ct].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse_end)) as endtype.
  apply typed_cell_endpoints in endtype as [et yt].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [B] D)
    (Logic.proj2 (term_presupposition _ _ _ _ registry bt))) as (_ & _ & Bs).
  pose proof (Forall_inv Bs) as Bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fwd)) as fwd_type.
  apply typed_cell_endpoints in fwd_type as [_ forward_chain].
  destruct (PullbackChiForwardBaseReadout.chain_inputs _ _ _ _ _ _ _ _ _ forward_chain) as [ftail tailh_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry tailh_t)) as tailh_type.
  apply typed_cell_endpoints in tailh_type as [dt _].
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (whiskered_path_rebase_pasting_typed Σ Γ A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh
    At Bt Dt ft at0 bt ct dt et xt yt head_t mt last_t ilt irt inverse_end inverse tailh_t ftail fwd) as rebased.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rebased)) as rebased_type.
  apply typed_cell_endpoints in rebased_type as [_ transformed_t].
  unfold pullback_chi_base_return_readout.
  refine (PullbackConeComparison.square_chain_typed Σ Γ A D a x initial (R.route v s S X t G) transformed
    (pullback_chi_left_return_base_route v s S X t G) rebasing At Dt at0 xt _ _ _ _ _).
  - exact initial_t.
  - exact route_t.
  - exact transformed_t.
  - exact main.
  - unfold whiskered_path_rebase_type in rebased.
    rewrite source_shape in rebased.
    exact rebased.
Qed.
End Readout.
