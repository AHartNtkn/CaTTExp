(* Reading the base projection of a cone comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation JudgmentPresentations
  Presupposition ProductProjectionTyping PullbackConeBaseNaturality PullbackConeComparison PullbackConeProjectionBeta
  PullbackConeReadout PullbackConeUniqueness PullbackSquareNaturality PullbackEndpointProjectionPasting PullbackFormation SphereBridgeTyping
  RecoverProjectedConePath ResultTypeFormation TermFormation UnaryMapEquations.
Import ListNotations.

Local Lemma cone_comparison_arguments_typed Sigma Gamma E S X p t W e x z h :
  derivable Sigma (j_tm Gamma (pullback_cone_to_center E S X p t W e x z h)
    (eqm W (pull E S X p t) (into_pull E S X p t W e x z) (nth 3 h (var 0)))) ->
  derivable Sigma (j_args Gamma h (PullbackConeUniqueness.T E S X p t W e x z)).
Proof.
  intro comparison.
  apply term_derivation_iff in comparison as (ps & computed & typed).
  unfold pullback_cone_to_center in computed.
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ computed) as (K & _ & premises).
  destruct (Logic.proj1 premises typed) as [contracted checked].
  set (P := pull_sg E S X p t).
  set (params := [z; x; e; W]).
  change (telescope_contracts Sigma Gamma (eLift (Sg Last (entries P)) params) (telescope K) (point_ K)) in contracted.
  destruct (lift_contraction_inputs Sigma Gamma Last (entries P) params _ _ contracted) as (_ & _ & shape & _).
  change (derivable Sigma (j_args Gamma h (mor_ctx (Sg Last (entries P)) params (gens (Sg Last (entries P))) (one_mor Last (entries P) params)))).
  rewrite <- shape.
  exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail checked)))).
Qed.

Definition pullback_cone_square_comparison E S X p t W a b z k h1 h2 same :=
  let natural := pullback_square_naturality E S X p t W a b z
    (PullbackConeComparison.U E S X p t) (PullbackConeComparison.a E S X p t)
    (PullbackConeComparison.b E S X p t) k h1 h2 in
  PullbackConeComparison.square_chain W X
    (PullbackConeComparison.left_at E S X p t W k) (PullbackConeComparison.right_at E S X p t W k)
    (PullbackConeComparison.carried E S X p t W a b z k h1 h2)
    (PullbackConeComparison.pasted E S X p t W a b z k h1 h2)
    (PullbackConeComparison.restricted E S X p t W k) natural same.

Lemma pullback_cone_from_square_shape E S X p t W a b z k h1 h2 same :
  pullback_cone_to_center E S X p t W a b z
    [pullback_cone_square_comparison E S X p t W a b z k h1 h2 same; h2; h1; k] =
  pullback_cone_from_square E S X p t W a b z k h1 h2 same.
Proof. reflexivity. Qed.

Local Definition post_path := PullbackEndpointProjectionPasting.post_path.

Section Comparison.
Context (E S X p t W a b z k h1 h2 h3 beta : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition q := gen P 2.
Local Definition args := [z; b; a; W].
Local Definition h := [h3; h2; h1; k].
Local Definition cone := into_pull E S X p t W a b z.
Local Definition alpha := pullback_cone_to_center E S X p t W a b z h.
Local Definition center_base := thenm W U S cone q.
Local Definition map_base := thenm W U S k q.
Local Definition center_beta := cone_beta P args 2.
Local Definition carried_beta := PullbackConeBaseNaturality.projected_beta E S X p t W a b z k h1 h2.
Local Definition alpha_base := post_path W U S q cone k alpha.

Context (align_beta : tm).
Local Definition natural := pullback_cone_base_projection_naturality E S X p t W a b z k h1 h2 h3.

Definition pullback_cone_base_comparison :=
  recover_projected_cone_path W S center_base map_base b alpha_base carried_beta beta center_beta align_beta natural.
Definition pullback_cone_base_comparison_type :=
  eqq W S center_base map_base alpha_base (endpoint_projection_expected W S center_base map_base b center_beta beta).

Theorem pullback_cone_base_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (eqm W X (thenm W E X a p) (thenm W S X b t))) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W U cone k)) ->
  derivable Sigma (j_tm Gamma beta (eqm W S map_base b)) ->
  derivable Sigma (j_tm Gamma align_beta (eqq W S map_base b carried_beta beta)) ->
  derivable Sigma (j_tm Gamma pullback_cone_base_comparison pullback_cone_base_comparison_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type beta_type align_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  pose proof (into_pull_typed Sigma Gamma E S X p t W a b z registry E_type S_type X_type p_type t_type
    W_type a_type b_type z_type) as cone_type.
  pose proof (thenm_typed Sigma Gamma W U S cone q W_type U_type S_type cone_type q_type) as center_base_type.
  pose proof (thenm_typed Sigma Gamma W U S k q W_type U_type S_type k_type q_type) as map_base_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W a b z false
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type) as center_beta_type.
  pose proof (SphereBridgeTyping.sphere_post_equation_typed Sigma Gamma W U S cone k alpha q
    registry W_type U_type S_type cone_type k_type alpha_type q_type) as alpha_base_type.
  pose proof (cone_comparison_arguments_typed Sigma Gamma E S X p t W a b z h alpha_type) as h_type.
  pose proof (pullback_cone_base_projection_naturality_typed E S X p t W a b z k h1 h2 h3 Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type h_type) as natural_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry align_type)))
    as [carried_beta_type _].
  exact (recover_projected_cone_path_typed Sigma Gamma W S center_base map_base b alpha_base carried_beta beta center_beta
    align_beta natural W_type S_type center_base_type map_base_type b_type alpha_base_type carried_beta_type beta_type
    center_beta_type align_type natural_type).
Qed.
End Comparison.
