(* Flattening four consecutive endpoint transports. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackLiftTotalArrow
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 8) (v 7);
   eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 9) (v 8);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 10) (v 9);
   eqm (v 0) (v 1) (v 6) (v 5); eqm (v 0) (v 1) (v 11) (v 10);
   arrv variance side (v 0) (v 1) (v 2) (v 7)].

Definition four_endpoint_paths W X a b c d e l m n p :=
  glue (mH W X) [a; b; c; d; e] [(1, 0, l); (2, 1, m); (3, 2, n); (4, 3, p)] 4 0.

Definition four_endpoint_transports_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  let z1 := move a0 b0 a1 b1 l1 r1 z in
  let z2 := move a1 b1 a2 b2 l2 r2 z1 in
  let z3 := move a2 b2 a3 b3 l3 r3 z2 in
  let z4 := move a3 b3 a4 b4 l4 r4 z3 in
  eqT (arrv variance side W X a4 b4) z4
    (move a0 b0 a4 b4 (four_endpoint_paths W X a0 a1 a2 a3 a4 l1 l2 l3 l4)
      (four_endpoint_paths W X b0 b1 b2 b3 b4 r1 r2 r3 r4) z).

Definition four_endpoint_transports variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z :=
  gencoh (parameters variance side)
    (four_endpoint_transports_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
      (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20))
    [W; X; a0; a1; a2; a3; a4; b0; b1; b2; b3; b4; l1; r1; l2; r2; l3; r3; l4; r4; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem four_endpoint_transports_typed Σ Γ variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a0 (mapT W X)) -> derivable Σ (j_tm Γ a1 (mapT W X)) ->
  derivable Σ (j_tm Γ a2 (mapT W X)) -> derivable Σ (j_tm Γ a3 (mapT W X)) ->
  derivable Σ (j_tm Γ a4 (mapT W X)) -> derivable Σ (j_tm Γ b0 (mapT W X)) ->
  derivable Σ (j_tm Γ b1 (mapT W X)) -> derivable Σ (j_tm Γ b2 (mapT W X)) ->
  derivable Σ (j_tm Γ b3 (mapT W X)) -> derivable Σ (j_tm Γ b4 (mapT W X)) ->
  derivable Σ (j_tm Γ l1 (eqm W X a1 a0)) -> derivable Σ (j_tm Γ r1 (eqm W X b1 b0)) ->
  derivable Σ (j_tm Γ l2 (eqm W X a2 a1)) -> derivable Σ (j_tm Γ r2 (eqm W X b2 b1)) ->
  derivable Σ (j_tm Γ l3 (eqm W X a3 a2)) -> derivable Σ (j_tm Γ r3 (eqm W X b3 b2)) ->
  derivable Σ (j_tm Γ l4 (eqm W X a4 a3)) -> derivable Σ (j_tm Γ r4 (eqm W X b4 b3)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a0 b0)) ->
  derivable Σ (j_tm Γ (four_endpoint_transports variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)
    (four_endpoint_transports_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)).
Proof.
  intros W_type X_type a0_type a1_type a2_type a3_type a4_type b0_type b1_type b2_type b3_type b4_type
    l1_type r1_type l2_type r2_type l3_type r3_type l4_type r4_type z_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := four_endpoint_transports_type variance side (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14)
    (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; r4; l4; r3; l3; r2; l2; r1; l1; b4; b3; b2; b1; b0; a4; a3; a2; a1; a0; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 42 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (four_endpoint_transports_type variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)
    with (C[^ args]) by (now destruct variance, side).
  replace (four_endpoint_transports variance side W X a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)
    with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 34). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
