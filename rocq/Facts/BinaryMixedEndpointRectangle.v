(* Paste the normalized observations around a common pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition conjugate W X a b u v l r h :=
  chain W X a v b (chain W X a u v l h) (reverse W X b v r).
Local Definition conclusion W X a d cross_a cross_b :=
  eqq W X a d cross_a cross_b.

Local Definition params :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 6);
   eqm (v 0) (v 1) (v 3) (v 6);
   eqm (v 0) (v 1) (v 4) (v 7);
   eqm (v 0) (v 1) (v 5) (v 7);
   eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 2) (v 5);
   eqm (v 0) (v 1) (v 2) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 13) (chain (v 0) (v 1) (v 2) (v 6) (v 3) (v 8) (reverse (v 0) (v 1) (v 3) (v 6) (v 9)));
   eqq (v 0) (v 1) (v 4) (v 5) (v 14) (chain (v 0) (v 1) (v 4) (v 7) (v 5) (v 10) (reverse (v 0) (v 1) (v 5) (v 7) (v 11)));
   eqq (v 0) (v 1) (v 2) (v 4) (v 15) (conjugate (v 0) (v 1) (v 2) (v 4) (v 6) (v 7) (v 8) (v 10) (v 12));
   eqq (v 0) (v 1) (v 3) (v 5) (v 16) (conjugate (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 9) (v 11) (v 12));
   eqq (v 0) (v 1) (v 2) (v 5) (v 17) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 13) (v 16));
   eqq (v 0) (v 1) (v 2) (v 5) (v 18) (chain (v 0) (v 1) (v 2) (v 4) (v 5) (v 15) (v 14))].
Local Definition template :=
  conclusion (v 24) (v 23) (v 22) (v 19) (v 7) (v 6).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Definition binary_mixed_endpoint_rectangle
  W X a b c d L R l r u v0 middle h k sq0 sq1 cross_a cross_b normalize_h normalize_k normalize_0 normalize_1 normalize_a normalize_b :=
  coh (tel_ctx params) template [normalize_b;normalize_a;normalize_1;normalize_0;normalize_k;normalize_h;cross_b;cross_a;sq1;sq0;k;h;middle;v0;u;r;l;R;L;d;c;b;a;X;W].

Theorem binary_mixed_endpoint_rectangle_typed Σ Γ
  W X a b c d L R l r u v0 middle h k sq0 sq1 cross_a cross_b normalize_h normalize_k normalize_0 normalize_1 normalize_a normalize_b :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ L (mapT W X)) ->
  derivable Σ (j_tm Γ R (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a L)) ->
  derivable Σ (j_tm Γ r (eqm W X b L)) ->
  derivable Σ (j_tm Γ u (eqm W X c R)) ->
  derivable Σ (j_tm Γ v0 (eqm W X d R)) ->
  derivable Σ (j_tm Γ middle (eqm W X L R)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ k (eqm W X c d)) ->
  derivable Σ (j_tm Γ sq0 (eqm W X a c)) ->
  derivable Σ (j_tm Γ sq1 (eqm W X b d)) ->
  derivable Σ (j_tm Γ cross_a (eqm W X a d)) ->
  derivable Σ (j_tm Γ cross_b (eqm W X a d)) ->
  derivable Σ (j_tm Γ normalize_h (eqq W X a b h (chain W X a L b l (reverse W X b L r)))) ->
  derivable Σ (j_tm Γ normalize_k (eqq W X c d k (chain W X c R d u (reverse W X d R v0)))) ->
  derivable Σ (j_tm Γ normalize_0 (eqq W X a c sq0 (conjugate W X a c L R l u middle))) ->
  derivable Σ (j_tm Γ normalize_1 (eqq W X b d sq1 (conjugate W X b d L R r v0 middle))) ->
  derivable Σ (j_tm Γ normalize_a (eqq W X a d cross_a (chain W X a b d h sq1))) ->
  derivable Σ (j_tm Γ normalize_b (eqq W X a d cross_b (chain W X a c d sq0 k))) ->
  derivable Σ (j_tm Γ (binary_mixed_endpoint_rectangle W X a b c d L R l r u v0 middle h k sq0 sq1 cross_a cross_b normalize_h normalize_k normalize_0 normalize_1 normalize_a normalize_b)
    (conclusion W X a d cross_a cross_b)).
Proof.
  intros W_t X_t a_t b_t c_t d_t L_t R_t l_t r_t u_t v0_t middle_t h_t k_t sq0_t sq1_t cross_a_t cross_b_t normalize_h_t normalize_k_t normalize_0_t normalize_1_t normalize_a_t normalize_b_t.
  set (args := [normalize_b;normalize_a;normalize_1;normalize_0;normalize_k;normalize_h;cross_b;cross_a;sq1;sq0;k;h;middle;v0;u;r;l;R;L;d;c;b;a;X;W]).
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
