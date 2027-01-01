(* Cancelling a common posted endpoint of a pair of map identifications. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  ProductProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting PullbackSquarePastingLaws ResultTypeFormation RunSound SphereBridgeTyping UnaryArrowTransport UnaryMapEquations
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := PullbackSquarePastingLaws.chain.
Local Definition common_end W X a b c l r :=
  glue (mH W X) [a;c;b] [(0,1,l);(2,1,r)] 0 2.
Local Definition post W X B a b p h := term (postc (Cel (Hm W X a b) h) B p).

Local Definition cancel_context :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 4) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 6))].
Local Definition cancel_type W B a b c l r z :=
  eqq W B a b (common_end W B a b c l r) z.
Local Definition cancel W B a b c l r z e :=
  gencoh cancel_context (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W;B;a;b;c;l;r;z;e].

Local Ltac solve_template Sigma Gamma D C args W_type :=
  let formed := fresh in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 40 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  let target := lazymatch goal with |- ?goal => goal end in
  replace target with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 35); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma cancel_typed Sigma Gamma W B a b c l r z e :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B a c)) -> derivable Sigma (j_tm Gamma r (eqm W B b c)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma e (eqq W B a c l (chain W B a b c z r))) ->
  derivable Sigma (j_tm Gamma (cancel W B a b c l r z e) (cancel_type W B a b c l r z)).
Proof.
  intros W_type B_type a_type b_type c_type l_type r_type z_type e_type.
  set (D := tel_ctx cancel_context).
  set (C := cancel_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [e;z;r;l;c;b;a;B;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Local Definition natural_context :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 5) (v 6)].
Local Definition natural_type W X B p a b c l r :=
  let a' := thenm W X B a p in let b' := thenm W X B b p in let c' := thenm W X B c p in
  eqq W B a' b' (post W X B a b p (common_end W X a b c l r))
    (common_end W B a' b' c' (post W X B a c p l) (post W X B b c p r)).
Local Definition natural W X B p a b c l r :=
  gencoh natural_context (natural_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;B;p;a;b;c;l;r].

Local Lemma natural_typed Sigma Gamma W X B p a b c l r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma (natural W X B p a b c l r) (natural_type W X B p a b c l r)).
Proof.
  intros W_type X_type B_type p_type a_type b_type c_type l_type r_type.
  set (D := tel_ctx natural_context).
  set (C := natural_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;l;c;b;a;p;B;X;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Section PostedSpan.
Context (W X B p a b c l r z : tm).
Local Definition a' := thenm W X B a p.
Local Definition b' := thenm W X B b p.
Local Definition c' := thenm W X B c p.
Local Definition l' := post W X B a c p l.
Local Definition r' := post W X B b c p r.
Local Definition left := post W X B a b p (common_end W X a b c l r).
Local Definition mid := common_end W B a' b' c' l' r'.
Definition posted_span_cancellation_type := eqq W B a' b' left z.
Definition posted_span_commutes := eqq W B a' c' l' (chain W B a' b' c' z r').
Definition posted_span_cancellation e :=
  PullbackConeComparison.square_chain W B a' b' left mid z (natural W X B p a b c l r) (cancel W B a' b' c' l' r' z e).

Local Opaque thenm postc glue.
Theorem posted_span_cancellation_typed Sigma Gamma e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a' b')) ->
  derivable Sigma (j_tm Gamma e posted_span_commutes) ->
  derivable Sigma (j_tm Gamma (posted_span_cancellation e) posted_span_cancellation_type).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type c_type l_type r_type z_type e_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as a'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as b'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type c_type p_type) as c'_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type c_type l_type p_type) as l'_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type b_type c_type r_type p_type) as r'_type.
  pose proof (natural_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type B_type p_type a_type b_type c_type l_type r_type) as natural_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked natural_eq))) as [left_type mid_type].
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a'_type b'_type left_type mid_type z_type natural_eq
    (cancel_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a'_type b'_type c'_type l'_type r'_type z_type e_type)).
Qed.
End PostedSpan.

From CaTTExp.Facts Require Import CompleteSubstitution.
Local Definition span_context := tel_ctx
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 4)].
Local Lemma span_template Sigma :
  derivable Sigma (j_tm span_context (common_end (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (eqm (v 6) (v 5) (v 4) (v 3))).
Proof.
  change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
  apply (run_sound [] 36 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Theorem common_end_typed Sigma Gamma W X a b c l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma (common_end W X a b c l r) (eqm W X a b)).
Proof.
  intros checked W_type X_type a_type b_type c_type l_type r_type.
  assert (args : derivable Sigma (j_sub Gamma [r;l;c;b;a;X;W] span_context)).
  { apply substitution_iff. split.
    - exact (term_context _ _ _ _ (span_template Sigma)).
    - unfold span_context. repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  exact (substitute_complete_term Sigma checked _ _ _ _ _ args (span_template Sigma)).
Qed.
