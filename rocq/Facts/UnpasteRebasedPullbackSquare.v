(* A commutation after projection identifies the pasted pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping PullbackSquarePastingLaws
  Presupposition PullbackConeComparison ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition close W X a b A B d k_a k_b r h :=
  glue (mH W X) [A; a; d; b; B] [(1, 0, k_a); (1, 2, h); (3, 2, r); (3, 4, k_b)] 0 4.

Local Definition map_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 3) (v 6);
   eqm (v 0) (v 1) (v 2) (v 6); eqm (v 0) (v 1) (v 2) (v 6);
   eqq (v 0) (v 1) (v 2) (v 6) (v 10) (v 11)].

Local Definition close_type W X a b A B d k_a k_b r h h' :=
  eqq W X A B (close W X a b A B d k_a k_b r h) (close W X a b A B d k_a k_b r h').

Local Definition close_equation W X a b A B d k_a k_b r h h' same :=
  gencoh map_parameters
    (close_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; X; a; b; A; B; d; k_a; k_b; r; h; h'; same].

Local Definition restricted W X a b A B k_a k_b w := three (mH W X) a A B b k_a w k_b.
Local Definition prefixed W X a c d l z := PullbackSquarePastingLaws.chain W X a c d l z.

Local Definition left_type W X a b A B c d k_a k_b l r z L R :=
  eqq W X A B (three (mH W X) A c d B L z R)
    (close W X a b A B d k_a k_b r (prefixed W X a c d l z)).
Local Definition left_equation W X a b A B c d k_a k_b l r z L R L_eq R_eq :=
  gencoh (firstn 17 PullbackSquarePastingLaws.pasted_square_parameters)
    (left_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; X; a; b; A; B; c; d; k_a; k_b; l; r; z; L; R; L_eq; R_eq].

Local Definition suffixed W X a b A B d k_a k_b r w :=
  PullbackSquarePastingLaws.chain W X a b d (restricted W X a b A B k_a k_b w) r.
Local Definition right_type W X a b A B d k_a k_b r w :=
  eqq W X A B (close W X a b A B d k_a k_b r (suffixed W X a b A B d k_a k_b r w)) w.
Local Definition right_parameters :=
  firstn 10 map_parameters ++ [eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition right_equation W X a b A B d k_a k_b r w :=
  gencoh right_parameters
    (right_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; X; a; b; A; B; d; k_a; k_b; r; w].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma close_equation_typed Sigma Gamma W X a b A B d k_a k_b r h h' same :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma k_a (eqm W X a A)) -> derivable Sigma (j_tm Gamma k_b (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma r (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a d)) -> derivable Sigma (j_tm Gamma h' (eqm W X a d)) ->
  derivable Sigma (j_tm Gamma same (eqq W X a d h h')) ->
  derivable Sigma (j_tm Gamma (close_equation W X a b A B d k_a k_b r h h' same)
    (close_type W X a b A B d k_a k_b r h h')).
Proof.
  intros W_type X_type a_type b_type A_type B_type d_type ka_type kb_type r_type h_type h'_type same_type.
  set (D := tel_ctx map_parameters).
  set (C := close_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [same; h'; h; r; k_b; k_a; d; B; A; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 38 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 32). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma left_equation_typed Sigma Gamma W X a b A B c d k_a k_b l r z L R L_eq R_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma k_a (eqm W X a A)) -> derivable Sigma (j_tm Gamma k_b (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma z (eqm W X c d)) -> derivable Sigma (j_tm Gamma L (eqm W X A c)) ->
  derivable Sigma (j_tm Gamma R (eqm W X B d)) ->
  derivable Sigma (j_tm Gamma L_eq (eqq W X A c L (PullbackSquarePastingLaws.comparison_span W X a A c k_a l))) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W X B d R (PullbackSquarePastingLaws.comparison_span W X b B d k_b r))) ->
  derivable Sigma (j_tm Gamma (left_equation W X a b A B c d k_a k_b l r z L R L_eq R_eq)
    (left_type W X a b A B c d k_a k_b l r z L R)).
Proof.
  intros W_type X_type a_type b_type A_type B_type c_type d_type ka_type kb_type l_type r_type
    z_type L_type R_type Leq_type Req_type.
  set (D := tel_ctx (firstn 17 PullbackSquarePastingLaws.pasted_square_parameters)).
  set (C := left_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [R_eq; L_eq; R; L; z; r; l; k_b; k_a; d; c; B; A; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 38). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma right_equation_typed Sigma Gamma W X a b A B d k_a k_b r w :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma k_a (eqm W X a A)) -> derivable Sigma (j_tm Gamma k_b (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma r (eqm W X b d)) -> derivable Sigma (j_tm Gamma w (eqm W X A B)) ->
  derivable Sigma (j_tm Gamma (right_equation W X a b A B d k_a k_b r w)
    (right_type W X a b A B d k_a k_b r w)).
Proof.
  intros W_type X_type a_type b_type A_type B_type d_type ka_type kb_type r_type w_type.
  set (D := tel_ctx right_parameters).
  set (C := right_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [w; r; k_b; k_a; d; B; A; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 28). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Section Assembly.
Context (W X a b A B c d k_a k_b l r z L R L_eq R_eq w h : tm).
Local Definition step0 := three (mH W X) A c d B L z R.
Local Definition p := prefixed W X a c d l z.
Local Definition q := suffixed W X a b A B d k_a k_b r w.
Local Definition step1 := close W X a b A B d k_a k_b r p.
Local Definition step2 := close W X a b A B d k_a k_b r q.
Definition unpaste_rebased_pullback_square :=
  PullbackConeComparison.square_chain W X A B step0 step2 w
    (PullbackConeComparison.square_chain W X A B step0 step1 step2
      (left_equation W X a b A B c d k_a k_b l r z L R L_eq R_eq)
      (close_equation W X a b A B d k_a k_b r p q h))
    (right_equation W X a b A B d k_a k_b r w).
Definition unpaste_rebased_pullback_square_type :=
  eqq W X A B step0 w.

Theorem unpaste_rebased_pullback_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma k_a (eqm W X a A)) -> derivable Sigma (j_tm Gamma k_b (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a c)) -> derivable Sigma (j_tm Gamma r (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma z (eqm W X c d)) -> derivable Sigma (j_tm Gamma L (eqm W X A c)) ->
  derivable Sigma (j_tm Gamma R (eqm W X B d)) ->
  derivable Sigma (j_tm Gamma L_eq (eqq W X A c L (PullbackSquarePastingLaws.comparison_span W X a A c k_a l))) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W X B d R (PullbackSquarePastingLaws.comparison_span W X b B d k_b r))) ->
  derivable Sigma (j_tm Gamma w (eqm W X A B)) ->
  derivable Sigma (j_tm Gamma h (pasted_square_cancellation_type W X a b A B c d k_a k_b l r z w)) ->
  derivable Sigma (j_tm Gamma unpaste_rebased_pullback_square unpaste_rebased_pullback_square_type).
Proof.
  intros registry W_type X_type a_type b_type A_type B_type c_type d_type ka_type kb_type l_type r_type
    z_type L_type R_type Leq_type Req_type w_type h_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_type)))
    as [p_type q_type].
  pose proof (left_equation_typed Sigma Gamma W X a b A B c d k_a k_b l r z L R L_eq R_eq
    W_type X_type a_type b_type A_type B_type c_type d_type ka_type kb_type l_type r_type z_type L_type R_type
    Leq_type Req_type) as left_eq.
  pose proof (close_equation_typed Sigma Gamma W X a b A B d k_a k_b r p q h
    W_type X_type a_type b_type A_type B_type d_type ka_type kb_type r_type p_type q_type h_type) as close_eq.
  pose proof (right_equation_typed Sigma Gamma W X a b A B d k_a k_b r w
    W_type X_type a_type b_type A_type B_type d_type ka_type kb_type r_type w_type) as right_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry left_eq)))
    as [step0_type step1_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry right_eq)))
    as [step2_type _].
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W X A B step0 step1 step2 _ _
    W_type X_type A_type B_type step0_type step1_type step2_type left_eq close_eq) as middle_eq.
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W X A B step0 step2 w _ _
    W_type X_type A_type B_type step0_type step2_type w_type middle_eq right_eq).
Qed.
End Assembly.
