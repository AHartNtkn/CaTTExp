(* Compare the chosen carrier fields after transport along a posted square. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CubeComposition DiagonalRetractionPasting EqualityTelescopeFormation
  PostUnaryEqComparison ProductProjectionTyping PullbackFormation RelativeZeroBaseComparison
  RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport
  ResultTypeFormation SphereBridgeTyping UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Fields.
Context (W X B p a b h k lambda : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition q := fun e => DiagonalRetractionPasting.post W X D a b d e.
Local Definition H := q h.
Local Definition K := q k.
Local Definition transported :=
  let '(e,r) := relative_zero_carrier_fields W X B p a b h in
  relative_zero_transported_fields W X B p a b H K lambda e r.
Local Definition terminal := relative_zero_carrier_fields W X B p a b k.
Local Definition e := fst transported.
Local Definition f := fst terminal.
Local Definition l := relative_zero_first_path W X B p a b K.
Local Definition r := relative_zero_second_path W X B p a b K.
Local Definition span := Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,l,r)].
Definition diagonal_compared_hom := with_face span Eq e f.
Local Definition on_base := fun t => DiagonalRetractionPasting.post W X B a b p t.
Local Definition ap := thenm W X B a p.
Local Definition bp := thenm W X B b p.
Local Definition pe := term (post_unary_eq_comparison W X B a b l r e p).
Local Definition pf := term (post_unary_eq_comparison W X B a b l r f p).
Local Definition prescribed := relative_zero_base_comparison W X B p a b K.
Definition diagonal_compared_base :=
  cube_chain W B ap bp (on_base l) (on_base r) pe prescribed pf (snd transported)
    (cube_reverse W B ap bp (on_base l) (on_base r) pf prescribed (snd terminal)).

Theorem diagonal_compared_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqq W D (thenm W X D a d) (thenm W X D b d) H K)) ->
  derivable Sigma (j_ty Gamma (ty_of diagonal_compared_hom)) /\
  derivable Sigma (j_tm Gamma diagonal_compared_base (ty_of (unary_post_result_hom B p diagonal_compared_hom))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type.
  assert (D_type : derivable Sigma (j_tm Gamma D star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X D)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type h_type d_type) as H_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type k_type d_type) as K_type.
  pose proof (relative_zero_carrier_fields_typed W X B p a Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as carrier_h.
  pose proof (relative_zero_carrier_fields_typed W X B p a Sigma Gamma b k
    checked W_type X_type B_type p_type a_type b_type k_type) as carrier_k.
  assert (transported_type : let '(u,v) := transported in
    derivable Sigma (j_tm Gamma u (relative_zero_field_type W X B p a b K)) /\
    derivable Sigma (j_tm Gamma v (relative_zero_over_type W X B p a b K u))).
  { unfold transported. destruct (relative_zero_carrier_fields W X B p a b h) as [u v].
    destruct carrier_h as [u_type v_type].
    exact (relative_zero_transported_fields_typed W X B p a b H Sigma Gamma K lambda u v
      checked W_type X_type B_type p_type a_type b_type H_type K_type lambda_type u_type v_type). }
  assert (transported_first : derivable Sigma (j_tm Gamma e (eqq W X a b l r))).
  { unfold e. destruct transported. exact (Logic.proj1 transported_type). }
  assert (terminal_first : derivable Sigma (j_tm Gamma f (eqq W X a b l r))).
  { unfold f, terminal. destruct (relative_zero_carrier_fields W X B p a b k).
    exact (Logic.proj1 carrier_k). }
  split.
  - change (derivable Sigma (j_ty Gamma (eqT (eqq W X a b l r) e f))).
    apply equality_type_formation_at_last_gap; [|exact transported_first|exact terminal_first].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked transported_first)).
  - assert (transported_over : derivable Sigma (j_tm Gamma (snd transported)
      (relative_zero_over_type W X B p a b K e))).
    { unfold e. destruct transported. exact (Logic.proj2 transported_type). }
    assert (terminal_over : derivable Sigma (j_tm Gamma (snd terminal)
      (relative_zero_over_type W X B p a b K f))).
    { unfold f, terminal. destruct (relative_zero_carrier_fields W X B p a b k).
      exact (Logic.proj2 carrier_k). }
    unfold relative_zero_over_type in transported_over, terminal_over.
    cbv zeta in transported_over, terminal_over.
    rewrite post_unary_eq_comparison_type in transported_over, terminal_over.
    fold l r on_base ap bp pe pf prescribed in transported_over, terminal_over.
    destruct (relative_zero_base_comparison_typed W X B p a b K Sigma Gamma
      checked W_type X_type B_type p_type a_type b_type K_type) as [l_type [r_type prescribed_type]].
    pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as ap_type.
    pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as bp_type.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type) as pl_type.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type r_type p_type) as pr_type.
    destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked transported_over))) as [pe_type _].
    destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked terminal_over))) as [pf_type _].
    pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _
      W_type B_type ap_type bp_type pl_type pr_type pf_type prescribed_type terminal_over) as reversed.
    pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
      W_type B_type ap_type bp_type pl_type pr_type pe_type prescribed_type pf_type transported_over reversed) as composition.
    exact composition.
Qed.
End Fields.
