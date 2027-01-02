(* Read the corrected left total return through either coordinate of the restricted χ. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping
  PullbackConeComparison ResidualFormation ResultTypeFormation UnaryPathAlgebra UnaryPathUnrebase UnaryPostNormalization UnaryWhiskPathCongruence.
From CaTTExp.Derived Require Import PullbackChiInverseTriangleCoordinates PullbackChiLeftProjectedRoundtrip
  PullbackChiProjectedReturnPasting.
Import ListNotations.

Module P := PullbackChiProjectedReturnPasting.
Module C := PullbackChiInverseTriangleCoordinates.
Local Opaque thenm postc pre glue.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition A := P.A v s S X t G.
Local Definition J := P.C v s S X t G.
Local Definition H := P.D v s S X t G.
Local Definition Y := C.C v s S X t G first.
Local Definition source := P.source v s S X t G.
Local Definition projection := P.pi_L v s S X t G.
Local Definition f := P.fwd_E v s S X t G.
Local Definition l := C.piL v s S X t G first.
Local Definition r := C.piR v s S X t G first.
Local Definition beta := C.betaL v s S X t G first.
Local Definition actual := pullback_chi_left_projected_roundtrip v s S X t G.
Local Definition route := pullback_chi_projected_return_route v s S X t G.
Local Definition chain := cylinder_endpoint_chain A Y.
Local Definition im x := thenm A J H x f.
Local Definition post x := thenm A H Y x r.
Local Definition direct x := thenm A J Y x l.
Local Definition source_path := unary_post_normalization A J H Y source f r l beta.
Local Definition target_path := unary_post_normalization A J H Y projection f r l beta.
Local Definition through x := term (postc (Cel (Hm A H (im source) (im projection)) x) Y r).
Local Definition original := P.posted v s S X t G.
Local Definition original_coordinate :=
  term (postc (Cel (Hm A J source projection) actual) Y l).
Local Definition through_route :=
  chain (post (im source)) (post (im projection)) (direct projection) (through route) target_path.
Local Definition through_original :=
  chain (post (im source)) (post (im projection)) (direct projection) (through original) target_path.
Local Definition direct_route :=
  chain (post (im source)) (direct source) (direct projection) source_path original_coordinate.

Definition pullback_chi_left_total_return_coordinate :=
  PullbackConeComparison.square_chain A Y (post (im source)) (direct projection)
    direct_route through_original through_route
    (unary_path_comparison_reverse A Y (post (im source)) (direct projection) through_original direct_route
      (unary_post_normalization_naturality A J H Y source projection f r l actual beta))
    (unary_path_head_congruence A Y (post (im source)) (post (im projection)) (direct projection)
      (through original) (through route) target_path
      (unary_post_path_congruence A H Y (im source) (im projection) r original route
        (pullback_chi_projected_return_pasting v s S X t G))).
Definition pullback_chi_left_total_return_coordinate_type :=
  eqq A Y (post (im source)) (direct projection) direct_route through_route.

Theorem pullback_chi_left_total_return_coordinate_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_return_coordinate pullback_chi_left_total_return_coordinate_type).
Proof.
  intros registry St Xt tt family.
  destruct (C.inverse_triangle_coordinate_data_typed v s S X t G first Σ Γ registry St Xt tt family)
    as (_ & Jt & Ht & Yt & _ & ft & _ & rt & lt & _ & _ & betat & _).
  pose proof (pullback_chi_left_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as actual_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as actual_type.
  apply typed_cell_endpoints in actual_type as [st pt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry st)) as map_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] J) map_type) as (_ & _ & As).
  pose proof (Forall_inv As) as At.
  pose proof (unary_post_normalization_naturality_typed Σ Γ A J H Y source projection f r l actual beta
    At Jt Ht Yt st pt ft rt lt actual_t betat) as natural.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as natural_type.
  apply typed_cell_endpoints in natural_type as [from_t to_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry from_t)) as from_type.
  apply typed_cell_endpoints in from_type as [start_t end_t].
  pose proof (unary_path_comparison_reverse_typed Σ Γ A Y _ _ _ _ _
    At Yt start_t end_t from_t to_t natural) as backwards.
  pose proof (pullback_chi_projected_return_pasting_typed v s S X t G Σ Γ registry St Xt tt family) as actual_paste.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_paste)) as paste_type.
  apply typed_cell_endpoints in paste_type as [orig_t route_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry orig_t)) as orig_type.
  apply typed_cell_endpoints in orig_type as [source_t target_t].
  pose proof (unary_post_path_congruence_typed Σ Γ A H Y _ _ r original route _
    At Ht Yt source_t target_t rt orig_t route_t actual_paste) as pasted_post.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pasted_post)) as posted_type.
  apply typed_cell_endpoints in posted_type as [posted_first posted_last].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_first)) as posted_first_type.
  apply typed_cell_endpoints in posted_first_type as [_ mid_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ from_t) as [_ last_t].
  pose proof (unary_path_head_congruence_typed Σ Γ A Y _ _ _ _ _ _ _
    At Yt start_t mid_t end_t posted_first posted_last last_t pasted_post) as final.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry final)) as final_type.
  apply typed_cell_endpoints in final_type as [_ route_post].
  exact (PullbackConeComparison.square_chain_typed Σ Γ A Y _ _ _ _ _ _ _
    At Yt start_t end_t to_t from_t route_post backwards final).
Qed.
(* Cancel the source canonicalization to expose the coordinate path itself. *)
Definition pullback_chi_left_total_coordinate_readback :=
  unary_path_unrebase A Y (post (im source)) (direct source) (post (im projection)) (direct projection)
    source_path original_coordinate (through route) target_path pullback_chi_left_total_return_coordinate.
Definition pullback_chi_left_total_coordinate_route :=
  unary_path_unrebase_route A Y (post (im source)) (direct source) (post (im projection)) (direct projection)
    source_path (through route) target_path.
Definition pullback_chi_left_total_coordinate_readback_type :=
  unary_path_unrebase_type A Y (post (im source)) (direct source) (post (im projection)) (direct projection)
    source_path original_coordinate (through route) target_path.

Theorem pullback_chi_left_total_coordinate_readback_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_coordinate_readback pullback_chi_left_total_coordinate_readback_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_left_total_return_coordinate_typed Σ Γ registry St Xt tt family) as square.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square)) as square_type.
  apply typed_cell_endpoints in square_type as [direct_t through_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry direct_t)) as direct_type.
  apply typed_cell_endpoints in direct_type as [start_t finish_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ direct_t) as [first_t coord_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ through_t) as [route_t last_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as first_type.
  apply typed_cell_endpoints in first_type as [_ original_source_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_t)) as last_type.
  apply typed_cell_endpoints in last_type as [route_target_t _].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] Y)
    (Logic.proj2 (term_presupposition _ _ _ _ registry start_t))) as (_ & Yt & As).
  exact (unary_path_unrebase_typed Σ Γ A Y _ _ _ _ _ _ _ _ _
    (Forall_inv As) Yt start_t original_source_t route_target_t finish_t first_t coord_t route_t last_t square).
Qed.
End Return.
