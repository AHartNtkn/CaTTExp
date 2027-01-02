(* Composition of comparisons between directed factoring equations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  let edge := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let equation := eqT edge (v 4) (v 5) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   edge; edge; equation; equation; equation;
   eqT equation (v 6) (v 7); eqT equation (v 7) (v 8)].
Local Definition template variance side :=
  let equation := eqT (arrv variance side (v 10) (v 9) (v 8) (v 7)) (v 6) (v 5) in
  eqT equation (v 4) (v 2).

Definition directed_equation_chain variance side W X a b x y r0 r1 r2 h k :=
  coh (tel_ctx (parameters variance side)) (template variance side) [k;h;r2;r1;r0;y;x;b;a;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma template_typed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (run_sound [] 45 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. Qed.

Theorem directed_equation_chain_typed Σ Γ variance side W X a b x y r0 r1 r2 h k :
  let arrow := arrv variance side W X a b in let equation := eqT arrow x y in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x arrow) -> derivable Σ (j_tm Γ y arrow) ->
  derivable Σ (j_tm Γ r0 equation) -> derivable Σ (j_tm Γ r1 equation) -> derivable Σ (j_tm Γ r2 equation) ->
  derivable Σ (j_tm Γ h (eqT equation r0 r1)) -> derivable Σ (j_tm Γ k (eqT equation r1 r2)) ->
  derivable Σ (j_tm Γ (directed_equation_chain variance side W X a b x y r0 r1 r2 h k) (eqT equation r0 r2)).
Proof.
  intros arrow equation Wt Xt atype bt xt yt r0t r1t r2t ht kt.
  set (D := tel_ctx (parameters variance side)).
  set (T := template variance side).
  set (args := [k;h;r2;r1;r0;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { apply (derivable_registry_extension [] Σ), template_typed. }
  replace (eqT equation r0 r2) with (T[^ args]) by (now destruct variance, side).
  unfold directed_equation_chain.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 32). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Lemma directed_equation_path_endpoints Σ Γ v s W X a b x y r q :
  let A := eqT (arrv v s W X a b) x y in
  derivable Σ (j_ty Γ (eqT A r q)) ->
  derivable Σ (j_tm Γ r A) /\ derivable Σ (j_tm Γ q A).
Proof.
  cbv zeta. destruct v, s; intro formed; apply typed_cell_endpoints in formed; exact formed.
Qed.
