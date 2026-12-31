(* Reading a selected projection of a cone comparison. *)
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
Context (first : bool) (E S X p t W a b z k h1 h2 h3 beta : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition Y := if first then E else S.
Local Definition j := if first then 1 else 2.
Local Definition x := if first then a else b.
Local Definition q := gen P j.
Local Definition args := [z; b; a; W].
Local Definition h := [h3; h2; h1; k].
Local Definition cone := into_pull E S X p t W a b z.
Local Definition alpha := pullback_cone_to_center E S X p t W a b z h.
Local Definition center_image := thenm W U Y cone q.
Local Definition map_image := thenm W U Y k q.
Local Definition center_beta := cone_beta P args j.
Local Definition carried_beta := PullbackConeBaseNaturality.projection_beta first E S X p t W a b z k h1 h2.
Local Definition alpha_image := post_path W U Y q cone k alpha.

Context (align_beta : tm).
Local Definition natural := pullback_cone_projection_naturality first E S X p t W a b z k h1 h2 h3.

Definition pullback_cone_projection_comparison :=
  recover_projected_cone_path W Y center_image map_image x alpha_image carried_beta beta center_beta align_beta natural.
Definition pullback_cone_projection_comparison_type :=
  eqq W Y center_image map_image alpha_image (endpoint_projection_expected W Y center_image map_image x center_beta beta).

Theorem pullback_cone_projection_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (eqm W X (thenm W E X a p) (thenm W S X b t))) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W U cone k)) ->
  derivable Sigma (j_tm Gamma beta (eqm W Y map_image x)) ->
  derivable Sigma (j_tm Gamma align_beta (eqq W Y map_image x carried_beta beta)) ->
  derivable Sigma (j_tm Gamma pullback_cone_projection_comparison pullback_cone_projection_comparison_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type alpha_type beta_type align_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  assert (Y_type : derivable Sigma (j_tm Gamma Y star)) by (unfold Y; destruct first; assumption).
  assert (x_type : derivable Sigma (j_tm Gamma x (mapT W Y))) by (unfold x, Y; destruct first; assumption).
  assert (q_type : derivable Sigma (j_tm Gamma q (mapT U Y))).
  { unfold q, j, Y. destruct first.
    - exact (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type).
    - exact (Logic.proj1 (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)). }
  pose proof (into_pull_typed Sigma Gamma E S X p t W a b z registry E_type S_type X_type p_type t_type
    W_type a_type b_type z_type) as cone_type.
  pose proof (thenm_typed Sigma Gamma W U Y cone q W_type U_type Y_type cone_type q_type) as center_image_type.
  pose proof (thenm_typed Sigma Gamma W U Y k q W_type U_type Y_type k_type q_type) as map_image_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W a b z first
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type) as center_beta_type.
  pose proof (SphereBridgeTyping.sphere_post_equation_typed Sigma Gamma W U Y cone k alpha q
    registry W_type U_type Y_type cone_type k_type alpha_type q_type) as alpha_image_type.
  pose proof (cone_comparison_arguments_typed Sigma Gamma E S X p t W a b z h alpha_type) as h_type.
  pose proof (pullback_cone_projection_naturality_typed first E S X p t W a b z k h1 h2 h3 Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type a_type b_type z_type h_type) as natural_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry align_type)))
    as [carried_beta_type _].
  exact (recover_projected_cone_path_typed Sigma Gamma W Y center_image map_image x alpha_image carried_beta beta center_beta
    align_beta natural W_type Y_type center_image_type map_image_type x_type alpha_image_type carried_beta_type beta_type
    center_beta_type align_type natural_type).
Qed.
End Comparison.
