(* Consecutive endpoint transports of a directed arrow compose. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); cellT side (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 6) (v 4); eqm (v 0) (v 1) (v 7) (v 5)].

Local Definition chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Definition directed_endpoint_transport_composition_type side W X a b A B C D z l r l' r' :=
  let move := move_unary_arrow (gap_at side) W X in
  eqT (cellT side W X C D)
    (move A B C D l' r' (move a b A B l r z))
    (move a b C D (chain W X C A a l' l) (chain W X D B b r' r) z).

Definition directed_endpoint_transport_composition side W X a b A B C D z l r l' r' :=
  gencoh (parameters side)
    (directed_endpoint_transport_composition_type side (v 0) (v 1) (v 2) (v 3)
      (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; X; a; b; A; B; C; D; z; l; r; l'; r'].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_endpoint_transport_composition_typed Σ Γ side W X a b A B C D z l r l' r' :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT side W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ l' (eqm W X C A)) -> derivable Σ (j_tm Γ r' (eqm W X D B)) ->
  derivable Σ (j_tm Γ (directed_endpoint_transport_composition side W X a b A B C D z l r l' r')
    (directed_endpoint_transport_composition_type side W X a b A B C D z l r l' r')).
Proof.
  intros W_type X_type a_type b_type A_type B_type C_type D_type z_type l_type r_type l'_type r'_type.
  set (K := tel_ctx (parameters side)).
  set (T := directed_endpoint_transport_composition_type side (v 12) (v 11) (v 10) (v 9)
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r'; l'; r; l; z; D; C; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty K T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (directed_endpoint_transport_composition_type side W X a b A B C D z l r l' r') with (T[^ args])
    by (now destruct side).
  replace (directed_endpoint_transport_composition side W X a b A B C D z l r l' r')
    with (coh K T args) by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
