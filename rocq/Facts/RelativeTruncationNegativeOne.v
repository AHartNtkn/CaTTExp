(* Relative (-1)-truncation supplies the two coherent projection fields of Im. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ContractionReflexivity PullbackFormation ProductProjectionTyping
  PullbackSquareProjectionRestriction PullbackConeSquareEndpointRebase.
From CaTTExp.Facts Require Import DiagonalProjectionCompatibility DiagonalSquareRestriction.
Import ListNotations.
Local Opaque thenm wh postc glue pull_sg cone_beta.

Theorem negative_one_projection_fields Sigma Gamma X B p s c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let P := pull_sg X X B p p in let W := gen P 0 in
  let a := gen P 1 in let b := gen P 2 in
  derivable Sigma (j_tm Gamma s (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (eqm W W (thenm W X W s (diagonal X B p)) (id_ob W))) ->
  exists h v, derivable Sigma (j_tm Gamma h (eqm W X a b)) /\
    derivable Sigma (j_tm Gamma v (eqq W B (thenm W X B a p) (thenm W X B b p)
      (term (postc (Cel (Hm W X a b) h) B p)) (gen P 3))).
Proof.
  intros checked X_type B_type p_type P W a b s_type c_type.
  pose proof (pull_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type) as W_type.
  pose proof (pull_first_projection_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type) as a_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type)
    as [b_type z_type].
  pose proof (diagonal_typed Sigma Gamma X B p checked X_type B_type p_type) as d_type.
  pose proof (object_identity_typed _ _ _ X_type) as ix_type.
  assert (seed : derivable Sigma (j_tm Gamma (diagonal_square_seed X B p)
    (eqm X B (thenm X X B (id_ob X) p) (thenm X X B (id_ob X) p)))).
  { exact (DiagonalSquareRestriction.diagonal_square_seed_typed Sigma Gamma X B p checked X_type B_type p_type). }
  pose proof (pull_projection_beta_typed Sigma Gamma X X B p p X (id_ob X) (id_ob X)
    (diagonal_square_seed X B p) true checked X_type X_type B_type p_type p_type X_type ix_type ix_type seed)
    as da_type.
  pose proof (pull_projection_beta_typed Sigma Gamma X X B p p X (id_ob X) (id_ob X)
    (diagonal_square_seed X B p) false checked X_type X_type B_type p_type p_type X_type ix_type ix_type seed)
    as db_type.
  pose proof (diagonal_square_restriction_typed Sigma Gamma X B p W s
    checked X_type B_type p_type W_type s_type) as restricted.
  set (da := cone_beta P [diagonal_square_seed X B p;id_ob X;id_ob X;X] 1).
  set (db := cone_beta P [diagonal_square_seed X B p;id_ob X;id_ob X;X] 2).
  pose proof (diagonal_restriction_shape X B p s) as shape.
  cbv zeta in shape.
  fold P W a b da db in shape.
  rewrite <- shape in restricted.
  pose proof (diagonal_compatible_projection_typed W X B p a b (gen P 3) (diagonal X B p) s da db c Sigma Gamma _
    checked W_type X_type B_type p_type a_type b_type z_type d_type s_type da_type db_type c_type restricted) as [eqn over].
  do 2 eexists. exact (conj eqn over).
Qed.

From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition UnaryArrowTransport.
From CaTTExp.Facts Require Import DiagonalIdentityComparison DiagonalCompositeComparison.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition.

Definition negative_one_retraction X B p h v :=
  let P := pull_sg X X B p p in let W := gen P 0 in
  let k := thenm W X W (gen P 1) (diagonal X B p) in
  let lift := diagonal_matching_lift X B p in
  cylinder_endpoint_chain W W k lift (id_ob W)
    (reverse_map_equality W W lift k (diagonal_composite_comparison X B p))
    (diagonal_identity_comparison X B p h v).

Theorem negative_one_from_projection_fields Sigma Gamma X B p h v :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let P := pull_sg X X B p p in let W := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma v (eqq W B (thenm W X B a p) (thenm W X B b p)
    (term (postc (Cel (Hm W X a b) h) B p)) (gen P 3))) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) /\
  derivable Sigma (j_tm Gamma (negative_one_retraction X B p h v)
    (eqm W W (thenm W X W a (diagonal X B p)) (id_ob W))).
Proof.
  intros checked X_type B_type p_type P W a b h_type v_type.
  pose proof (pull_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type) as W_type.
  pose proof (pull_first_projection_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type) as a_type.
  split; [exact a_type|].
  pose proof (diagonal_typed Sigma Gamma X B p checked X_type B_type p_type) as d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type W_type a_type d_type) as k_type.
  pose proof (object_identity_typed _ _ _ W_type) as I_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as ap_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type B_type ap_type) as seed_type.
  pose proof (into_pull_typed _ _ _ _ _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type
    W_type a_type a_type seed_type) as lift_type.
  pose proof (diagonal_composite_comparison_typed X B p Sigma Gamma checked X_type B_type p_type) as comp.
  pose proof (diagonal_identity_comparison_typed X B p h v Sigma Gamma checked X_type B_type p_type h_type v_type) as ident.
  unfold negative_one_retraction. apply cylinder_endpoint_chain_typed.
  - exact W_type.
  - exact W_type.
  - exact k_type.
  - exact lift_type.
  - exact I_type.
  - exact (reverse_map_equality_typed _ _ _ _ _ _ _ W_type W_type lift_type k_type comp).
  - exact ident.
Qed.

From CaTTExp.Facts Require Import MerelyImageFormation Presupposition RelativeTruncationImageArguments
  ResidualFormation ResultTypeFormation
  SourceSubstitution SubstitutionJudgment.

Theorem negative_one_relative_signature_formed Sigma Gamma X B p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  first_signature_over Sigma Gamma (entries (Im_sg X B p)).
Proof. exact (im_signature_formed Sigma Gamma X B p). Qed.

Theorem negative_one_relative_raw_to_signature Sigma Gamma X B p s equations :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma s (fst (trunc_over 1 X B p))) ->
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 1 X B p) s) ->
  exists h v, derivable Sigma (j_args Gamma [v;h;unit_l X B p;id_ob X;p;X]
    (sg_ctx (entries (Im_sg X B p)))).
Proof.
  intros checked X_type B_type p_type s_type equations_typed.
  cbn [trunc_over diagonals snd fst] in s_type, equations_typed.
  inversion equations_typed as [|c A rest types c_type remaining]; subst.
  destruct (negative_one_projection_fields Sigma Gamma X B p s c checked X_type B_type p_type s_type c_type)
    as (h & v & h_type & v_type).
  exists h, v.
  exact (merely_image_self_arguments Sigma Gamma X B p h v checked X_type B_type p_type h_type v_type).
Qed.

Theorem negative_one_signature_to_relative_raw Sigma Gamma X B p i u h v :
  definitions_ok Sigma ->
  derivable Sigma (j_args Gamma [v;h;u;i;p;X] (sg_ctx (entries (Im_sg X B p)))) ->
  let s := gen (pull_sg X X B p p) 1 in
  derivable Sigma (j_tm Gamma s (fst (trunc_over 1 X B p))) /\
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A))
    [negative_one_retraction X B p h v] (snd (trunc_over 1 X B p) s).
Proof.
  intros checked model s.
  destruct (merely_image_self_fields Sigma Gamma X B p i u h v model) as [h_type v_type].
  rewrite RelativeTruncationImageArguments.merely_image_self_context_shape in model.
  unfold RelativeTruncationImageArguments.merely_image_self_context in model.
  apply arguments_ext_iff in model as [model _].
  apply arguments_ext_iff in model as [model _].
  apply arguments_ext_iff in model as [model _].
  apply arguments_ext_iff in model as [model _].
  apply arguments_ext_iff in model as [model p_type].
  apply arguments_ext_iff in model as [_ X_type].
  change (derivable Sigma (j_tm Gamma p (maps [X] (sub (at_ [X]) (wk 1 B))))) in p_type.
  rewrite (SourceSubstitution.subst_args_cancel_wk [X]) in p_type.
  pose proof (Logic.proj2 (ResultTypeFormation.term_presupposition _ _ _ _ checked p_type)) as p_formed.
  apply maps_formation_iff in p_formed as (_ & B_type & _).
  destruct (negative_one_from_projection_fields Sigma Gamma X B p h v checked X_type B_type p_type h_type v_type)
    as [s_type retraction].
  split; [exact s_type|]. now repeat constructor.
Qed.
