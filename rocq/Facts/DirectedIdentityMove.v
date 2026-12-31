(* The directed cell transported along the two left-unit paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition on W X z := thenm W W X (id_ob W) z.
Local Definition whisk_identity g W X a b z :=
  term (pre W (id_ob W) (Cel (view (unary_arrow g W X a b)) z)).

Local Definition parameters side :=
  let g := gap_at side in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); unary_arrow g (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (on (v 0) (v 1) (v 2)) (v 2);
   eqm (v 0) (v 1) (on (v 0) (v 1) (v 3)) (v 3);
   eqq (v 0) (v 1) (on (v 0) (v 1) (v 2)) (v 2) (v 5) (unit_l (v 0) (v 1) (v 2));
   eqq (v 0) (v 1) (on (v 0) (v 1) (v 3)) (v 3) (v 6) (unit_l (v 0) (v 1) (v 3));
   unary_arrow g (v 0) (v 1) (on (v 0) (v 1) (v 2)) (on (v 0) (v 1) (v 3));
   unary_arrow_eq g (v 0) (v 1) (on (v 0) (v 1) (v 2)) (on (v 0) (v 1) (v 3))
     (v 9) (whisk_identity g (v 0) (v 1) (v 2) (v 3) (v 4))].

Definition directed_identity_move_type side W X a b z l r q :=
  let g := gap_at side in
  let A := on W X a in let B := on W X b in
  unary_arrow_eq g W X A B q (move_unary_arrow g W X a b A B l r z).

Definition directed_identity_move side W X a b z l r u_l u_r q q_id :=
  gencoh (parameters side)
    (directed_identity_move_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 9))
    [W; X; a; b; z; l; r; u_l; u_r; q; q_id].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_identity_move_typed Σ Γ side W X a b z l r u_l u_r q q_id :
  let g := gap_at side in
  let A := on W X a in let B := on W X b in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ u_l (eqq W X A a l (unit_l W X a))) ->
  derivable Σ (j_tm Γ u_r (eqq W X B b r (unit_l W X b))) ->
  derivable Σ (j_tm Γ q (unary_arrow g W X A B)) ->
  derivable Σ (j_tm Γ q_id (unary_arrow_eq g W X A B q (whisk_identity g W X a b z))) ->
  derivable Σ (j_tm Γ (directed_identity_move side W X a b z l r u_l u_r q q_id)
    (directed_identity_move_type side W X a b z l r q)).
Proof.
  intros g A B W_type X_type a_type b_type z_type l_type r_type u_l_type u_r_type q_type q_id_type.
  set (D := tel_ctx (parameters side)).
  set (C := directed_identity_move_type side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 1)).
  set (args := [q_id; q; u_r; u_l; r; l; z; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 38 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (directed_identity_move_type side W X a b z l r q) with (C[^ args])
    by (now destruct side).
  replace (directed_identity_move side W X a b z l r u_l u_r q q_id) with (coh D C args)
    by (now destruct side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 28). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
