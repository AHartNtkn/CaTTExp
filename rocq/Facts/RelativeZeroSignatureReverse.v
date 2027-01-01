(* Recover a raw level-zero relative truncation witness from the original-base signature. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalIdentityComparison DiagonalPathComparison DiagonalPathReadbackChange
  DiagonalReadbackCoherentChange DiagonalRestrictedLegs DiagonalRetractionPasting
  ProductProjectionTyping PullbackFormation RelativeTruncation RelativeTruncationIterated
  RelativeTruncationNegativeOne RelativeZeroBaseComparison RelativeZeroRawSquare RelativeZeroReverseSquare
  RelativeZeroSignature RelativeZeroSignatureArguments SphereBridgeTyping.
Import ListNotations.
Local Definition post := DiagonalRetractionPasting.post.
Local Opaque postc glue thenm pull_sg diagonal_restricted_first diagonal_restricted_second common_start.

Theorem relative_zero_signature_to_raw Sigma Gamma X B p e eta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_args Gamma [eta;e;p;X] (sg_ctx (entries (relative_zero_signature B)))) ->
  exists s equations,
    derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X B p))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X B p) s).
Proof.
  intros checked X_type B_type p_type model.
  set (D := pull X X B p p).
  set (d := diagonal X B p).
  set (P := pull_sg X X D d d).
  set (W := gen P 0).
  set (a := gen P 1).
  set (b := gen P 2).
  set (z := gen P 3).
  assert (D_type : derivable Sigma (j_tm Gamma D star)).
  { exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type). }
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X D))).
  { exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type). }
  assert (W_type : derivable Sigma (j_tm Gamma W star)).
  { exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type). }
  assert (a_type : derivable Sigma (j_tm Gamma a (mapT W X))).
  { exact (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type). }
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type z_type].
  fold W b in b_type. fold W a b z in z_type.
  destruct (relative_zero_signature_fields _ _ _ _ _ _ _ model) as [e_type eta_type].
  fold W a b z in e_type, eta_type.
  destruct (relative_zero_reconstructed_normalized_square _ _ _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type e_type eta_type)
    as (beta & other & square & beta_type & other_type & square_type).
  set (h := relative_zero_first_path W X B p a b z).
  set (k := post W X D a b d h).
  pose proof (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type) as [h_type _].
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type D_type a_type b_type h_type d_type) as k_type.
  destruct (relative_zero_raw_square_reassembled W X B p a b Sigma Gamma k z beta other square
    checked W_type X_type B_type p_type a_type b_type k_type z_type beta_type other_type square_type)
    as (L & R & assembled & L_type & R_type & assembled_type).
  set (f := thenm W X D a d).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as f_type.
  destruct (diagonal_restricted_legs_typed X B p W b f k Sigma Gamma checked
    X_type B_type p_type W_type b_type f_type k_type) as [lk_type [rk_type hk_type]].
  destruct (diagonal_restricted_legs_typed X B p W b f z Sigma Gamma checked
    X_type B_type p_type W_type b_type f_type z_type) as [lz_type [rz_type hz_type]].
  destruct (diagonal_readback_coherent_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type lk_type rk_type lz_type rz_type hk_type hz_type
    L_type R_type assembled_type) as [compare compare_type].
  destruct (diagonal_path_readback_change W X B p b f Sigma Gamma k z compare checked
    W_type X_type B_type p_type b_type f_type k_type z_type compare_type) as [v v_type].
  destruct (negative_one_from_projection_fields Sigma Gamma X D d h v
    checked X_type D_type d_type h_type v_type) as [s_type retract_type].
  rewrite positive_relative_truncation_rebase.
  change (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 1 X D d))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 1 X D d) s)).
  exists a, [negative_one_retraction X D d h v].
  split; [exact s_type|]. constructor; [exact retract_type|constructor].
Qed.

Theorem relative_zero_truncation_iff_signature Sigma Gamma X B p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  (exists s equations,
    derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X B p))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X B p) s)) <->
  (exists e eta, derivable Sigma (j_args Gamma [eta;e;p;X] (sg_ctx (entries (relative_zero_signature B))))).
Proof.
  intros checked X_type B_type p_type. split.
  - intros (s & equations & s_type & equations_type).
    exact (relative_zero_raw_to_signature _ _ _ _ _ _ _ checked X_type B_type p_type s_type equations_type).
  - intros (e & eta & model).
    exact (relative_zero_signature_to_raw _ _ _ _ _ _ _ checked X_type B_type p_type model).
Qed.
