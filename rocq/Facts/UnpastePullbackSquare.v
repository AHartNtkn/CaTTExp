(* Pasting a square and then taking the inverse comparisons recovers the square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   eqq (v 0) (v 1) (v 4) (v 2) (v 9) (reverse_map_equality (v 0) (v 1) (v 2) (v 4) (v 6));
   eqq (v 0) (v 1) (v 5) (v 3) (v 10) (reverse_map_equality (v 0) (v 1) (v 3) (v 5) (v 7))].

Definition unpaste_pullback_square_type W X a b A B l r z L R :=
  eqq W X A B (three (mH W X) A a b B L (three (mH W X) a A B b l z r) R) z.

Definition unpaste_pullback_square W X a b A B l r z L R h k :=
  gencoh parameters
    (unpaste_pullback_square_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; X; a; b; A; B; l; r; z; L; R; h; k].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem unpaste_pullback_square_typed Sigma Gamma W X a b A B l r z L R h k :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a A)) -> derivable Sigma (j_tm Gamma r (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma z (eqm W X A B)) ->
  derivable Sigma (j_tm Gamma L (eqm W X A a)) -> derivable Sigma (j_tm Gamma R (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma h (eqq W X A a L (reverse_map_equality W X a A l))) ->
  derivable Sigma (j_tm Gamma k (eqq W X B b R (reverse_map_equality W X b B r))) ->
  derivable Sigma (j_tm Gamma (unpaste_pullback_square W X a b A B l r z L R h k)
    (unpaste_pullback_square_type W X a b A B l r z L R)).
Proof.
  intros W_type X_type a_type b_type A_type B_type l_type r_type z_type L_type R_type h_type k_type.
  set (D := tel_ctx parameters).
  set (M := unpaste_pullback_square_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [k; h; R; L; z; r; l; B; A; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D M)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 38 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D M args) (M[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
