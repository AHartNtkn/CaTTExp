(* A supplied level-one pair identifies the diagonal square with native
   posting of its projected comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalProjectedComparison DiagonalRetractionPasting
  PostUnaryEqComparison PullbackFormation RelativeOneObservationReflection RelativeOneProjectedRecovery
  RelativeOnePairTransport RelativeOneBaseCubeComparison RelativeOneObservationReadback RelativeOneObservationAction RelativeZeroNormalizedBaseCube RelativeZeroFieldTransport RelativeZeroOverTransport SphereBridgeTyping.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma observation_displacement_shape W X B p a b z0 z lambda mu lc rc :
  relative_one_base_cube_comparison_type W X B p a b z0 z lambda mu lc rc =
  relative_one_observation_displacement_type W X B p a b z0 z lambda mu lc rc.
Proof.
  unfold relative_one_base_cube_comparison_type, relative_one_observation_displacement_type,
    RelativeOneObservationReflection.cube_type, RelativeOneObservationReflection.transport,
    RelativeOneObservationReflection.left, RelativeOneObservationReflection.right,
    RelativeOneObservationReflection.cube, relative_one_observation_cube_type,
    relative_one_observation_transport, relative_one_observation_action,
    RelativeOneObservationAction.H, RelativeOneObservationAction.output, RelativeOneObservationAction.move,
    relative_one_observation_move, RelativeOneBaseCubeComparison.on_base,
    RelativeOneBaseCubeComparison.moved, RelativeOneBaseCubeComparison.left, RelativeOneBaseCubeComparison.right,
    normalized_base_move, normalized_base_leg_change, RelativeOneBaseCubeComparison.lcap,
    RelativeOneBaseCubeComparison.rcap, RelativeOneBaseCubeComparison.out,
    RelativeOneBaseCubeComparison.V, RelativeOneBaseCubeComparison.P, RelativeOneBaseCubeComparison.K,
    RelativeOneBaseCubeComparison.base, RelativeOneBaseCubeComparison.C4, RelativeOneBaseCubeComparison.cube,
    RelativeOneBaseCubeComparison.first_change, RelativeOneBaseCubeComparison.second_change,
    RelativeOneBaseCubeComparison.first, RelativeOneBaseCubeComparison.second, RelativeOneBaseCubeComparison.leg,
    RelativeZeroNormalizedBaseCube.K, RelativeZeroNormalizedBaseCube.projected,
    RelativeZeroNormalizedBaseCube.leg,
    RelativeOneObservationReadback.posted, RelativeOneObservationReadback.K, RelativeOneObservationReadback.P,
    RelativeOneObservationReadback.first, RelativeOneObservationReadback.second, RelativeOneObservationReadback.leg,
    RelativeOneObservationReadback.base, RelativeOneObservationReadback.A, RelativeOneObservationReadback.Z,
    RelativeOneObservationAction.K, RelativeOneObservationAction.A, RelativeOneObservationAction.Z,
    RelativeOneObservationAction.P, RelativeOneObservationAction.base, RelativeOneObservationAction.leg,
    RelativeOneObservationAction.post, RelativeOneObservationAction.post_cap.
  reflexivity.
Qed.

Section Reflect.
Context (W X B p a b h k lambda e0 r0 e r : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition H := diagonal_compared_seeded_hom W X B p a b h k lambda e0 r0.
Local Definition base := diagonal_compared_seeded_base W X B p a b h k lambda e0 r0.
Local Definition ih := DiagonalRetractionPasting.post W X D a b d h.
Local Definition ik := DiagonalRetractionPasting.post W X D a b d k.
Local Definition A := eqq W D (thenm W X D a d) (thenm W X D b d) ih ik.
Local Definition native := term (post_unary_eq_comparison W X D a b h k
  (diagonal_projected_comparison true W X B p a b h k lambda) d).
Local Definition center := RelativeOnePairTransport.open_center W X B p a.

Theorem diagonal_compared_pair_reflects Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda A) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma e (ty_of H)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p H base e)) ->
  exists path, derivable Sigma (j_tm Gamma path (eqT A lambda native)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt lambda_t e0t r0t et rt.
  destruct (relative_one_projected_recovery_typed W X B p a b h k lambda e0 r0 Sigma Gamma e r
    checked Wt Xt Bt pt at' bt ht kt lambda_t e0t r0t et rt)
    as (lc & rc & first & second & first_path & tail_path & cube_path &
      chosen_t & lc_t & rc_t & _ & _ & _ & _ & _ & _ & _ & agreement).
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt ht dt) as ih_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt kt dt) as ik_t.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k _ d
    checked Wt Xt Dt dt at' bt ht kt chosen_t) as native_t.
  cbv zeta in native_t. rewrite post_unary_eq_comparison_type in native_t.
  change (derivable Sigma (j_tm Gamma native A)) in native_t.
  change (derivable Sigma (j_tm Gamma cube_path
    (relative_one_base_cube_comparison_type W X B p a b ih ik lambda native lc rc))) in agreement.
  rewrite observation_displacement_shape in agreement.
  destruct (relative_one_observation_reflects W X B p a b ih ik lambda native lc rc Sigma Gamma cube_path
    checked Wt Xt Bt pt at' bt ih_t ik_t lambda_t native_t lc_t rc_t agreement) as [path path_t].
  exists path. exact path_t.
Qed.
End Reflect.
