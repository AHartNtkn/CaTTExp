(* Normalize the observation of a square at a common endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition conjugate W X a b u v0 l r h :=
  chain W X a v0 b (chain W X a u v0 l h) (reverse W X b v0 r).
Local Definition conclusion W X a b x y L R l r e f sq cross :=
  eqq W X a b cross (conjugate W X a b L R (chain W X a x L l e) (chain W X b y R r f) sq).

Local Definition params :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6);
   eqm (v 0) (v 1) (v 5) (v 7);
   eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 4) (v 5) (v 13) (conjugate (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 10) (v 11) (v 12));
   eqq (v 0) (v 1) (v 2) (v 3) (v 14) (conjugate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 13))].
Local Definition template :=
  conclusion (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 2).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Definition binary_mixed_endpoint_square
  W X a b x y L R l r e f sq at_x cross inner_norm outer_norm :=
  coh (tel_ctx params) template [outer_norm;inner_norm;cross;at_x;sq;f;e;r;l;R;L;y;x;b;a;X;W].

Theorem binary_mixed_endpoint_square_typed Σ Γ
  W X a b x y L R l r e f sq at_x cross inner_norm outer_norm :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (mapT W X)) ->
  derivable Σ (j_tm Γ y (mapT W X)) ->
  derivable Σ (j_tm Γ L (mapT W X)) ->
  derivable Σ (j_tm Γ R (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a x)) ->
  derivable Σ (j_tm Γ r (eqm W X b y)) ->
  derivable Σ (j_tm Γ e (eqm W X x L)) ->
  derivable Σ (j_tm Γ f (eqm W X y R)) ->
  derivable Σ (j_tm Γ sq (eqm W X L R)) ->
  derivable Σ (j_tm Γ at_x (eqm W X x y)) ->
  derivable Σ (j_tm Γ cross (eqm W X a b)) ->
  derivable Σ (j_tm Γ inner_norm (eqq W X x y at_x (conjugate W X x y L R e f sq))) ->
  derivable Σ (j_tm Γ outer_norm (eqq W X a b cross (conjugate W X a b x y l r at_x))) ->
  derivable Σ (j_tm Γ (binary_mixed_endpoint_square W X a b x y L R l r e f sq at_x cross inner_norm outer_norm)
    (conclusion W X a b x y L R l r e f sq cross)).
Proof.
  intros W_t X_t a_t b_t x_t y_t L_t R_t l_t r_t e_t f_t sq_t at_x_t cross_t inner_norm_t outer_norm_t.
  set (args := [outer_norm;inner_norm;cross;at_x;sq;f;e;r;l;R;L;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty (tel_ctx params) template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 52 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh (tel_ctx params) template args) (template[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 55). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_t).
Qed.
