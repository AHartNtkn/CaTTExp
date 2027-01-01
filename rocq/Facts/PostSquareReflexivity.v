(* Native unary postcomposition preserves reflexivity of a path at its next equality level. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalPathSubstitution DiagonalRetractionPasting PasteSubstitution
  PostUnaryEqComparison Presupposition PullbackSquarePastingLaws RenamingSyntax SubstitutionJudgment.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5)].

Definition post_square_reflexivity_type W X B p a b h :=
  let t := DiagonalRetractionPasting.post W X B a b p h in
  let A := eqm W B (thenm W X B a p) (thenm W X B b p) in
  let posted := post_unary_eq_comparison W X B a b h h (reflT (eqm W X a b) h) p in
  eqT (eqT A t t) (term posted) (reflT A t).

Lemma post_square_reflexivity_type_substitution rho W X B p a b h :
  sub_ty rho (post_square_reflexivity_type W X B p a b h) =
  post_square_reflexivity_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h).
Proof.
  unfold post_square_reflexivity_type. cbv zeta.
  unfold DiagonalRetractionPasting.post.
  rewrite !subst_eqT, subst_reflT, !subst_eqm, !subst_thenm,
    !DiagonalPathSubstitution.post_equation_substitution.
  change (sub rho (term (post_unary_eq_comparison W X B a b h h (reflT (eqm W X a b) h) p)))
    with (term (sub_cel rho (post_unary_eq_comparison W X B a b h h (reflT (eqm W X a b) h) p))).
  now rewrite post_unary_eq_comparison_substitution, subst_reflT, subst_eqm.
Qed.

Definition post_square_reflexivity W X B p a b h :=
  gencoh parameters
    (post_square_reflexivity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;X;B;p;a;b;h].

Theorem post_square_reflexivity_typed Sigma Gamma W X B p a b h :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma (post_square_reflexivity W X B p a b h)
    (post_square_reflexivity_type W X B p a b h)).
Proof.
  intros W_type X_type B_type p_type a_type b_type h_type.
  set (D := tel_ctx parameters).
  set (T := post_square_reflexivity_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;b;a;p;B;X;W]).
  assert (specialize : T[^ args] = post_square_reflexivity_type W X B p a b h).
  { unfold T. rewrite post_square_reflexivity_type_substitution. reflexivity. }
  rewrite <- specialize.
  unfold post_square_reflexivity, gencoh.
  change (derivable Sigma (j_tm Gamma
    (coh D (lower_ty 7 (post_square_reflexivity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) args)
    (T[^ args]))).
  unfold lower_ty. rewrite ren_ty_as_sub, post_square_reflexivity_type_substitution.
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 32 24).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
