(* Postcomposition commutes with moving the endpoints of a directed unary cell. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters side :=
  [star; star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 3); eqm (v 0) (v 1) (v 6) (v 4);
   cellT side (v 0) (v 1) (v 3) (v 4); mapT (v 1) (v 2)].

Local Definition post_cell side W E X a b r p :=
  term (postc (Cel (view (cellT side W E a b)) r) X p).
Local Definition post_path W E X a b r p :=
  term (postc (Cel (Hm W E a b) r) X p).

Definition moved_arrow_postcomposition_type side W E X a b A B l r z p :=
  let gap := gap_at side in
  let on t := thenm W E X t p in
  eqT (cellT side W X (on A) (on B))
    (post_cell side W E X A B (move_unary_arrow gap W E a b A B l r z) p)
    (move_unary_arrow gap W X (on a) (on b) (on A) (on B)
      (post_path W E X A a l p) (post_path W E X B b r p) (post_cell side W E X a b z p)).

Definition moved_arrow_postcomposition side W E X a b A B l r z p :=
  gencoh (parameters side)
    (moved_arrow_postcomposition_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; E; X; a; b; A; B; l; r; z; p].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem moved_arrow_postcomposition_typed Σ Γ side W E X a b A B l r z p :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W E)) ->
  derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ A (mapT W E)) ->
  derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A a)) ->
  derivable Σ (j_tm Γ r (eqm W E B b)) ->
  derivable Σ (j_tm Γ z (cellT side W E a b)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (moved_arrow_postcomposition side W E X a b A B l r z p)
    (moved_arrow_postcomposition_type side W E X a b A B l r z p)).
Proof.
  intros W_type E_type X_type a_type b_type A_type B_type l_type r_type z_type p_type.
  set (D := tel_ctx (parameters side)).
  set (C := moved_arrow_postcomposition_type side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; z; r; l; B; A; b; a; X; E; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (moved_arrow_postcomposition_type side W E X a b A B l r z p) with (C[^ args])
    by (destruct side; lazy; reflexivity).
  replace (moved_arrow_postcomposition side W E X a b A B l r z p)
    with (coh D C args) by (destruct side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
