(* Cancel the canonical endpoint paths inside a posted cylinder comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition conclusion W X A L R post_z post_w actual :=
  eqq W X L R actual (chain W X L A R post_z (reverse W X R A post_w)).
Local Definition params :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2);
   eqm (v 0) (v 1) (v 6) (v 2);
   eqm (v 0) (v 1) (v 3) (v 2);
   eqm (v 0) (v 1) (v 4) (v 2);
   eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 6) (v 4);
   eqm (v 0) (v 1) (v 6) (v 5);
   eqm (v 0) (v 1) (v 5) (v 4);
   eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 5) (v 3) (v 11) (chain (v 0) (v 1) (v 5) (v 2) (v 3) (v 7) (reverse (v 0) (v 1) (v 3) (v 2) (v 9)));
   eqq (v 0) (v 1) (v 6) (v 4) (v 12) (chain (v 0) (v 1) (v 6) (v 2) (v 4) (v 8) (reverse (v 0) (v 1) (v 4) (v 2) (v 10)));
   eqq (v 0) (v 1) (v 6) (v 5) (v 13) (chain (v 0) (v 1) (v 6) (v 2) (v 5) (v 8) (reverse (v 0) (v 1) (v 5) (v 2) (v 7)));
   eqq (v 0) (v 1) (v 5) (v 4) (v 14) (unary_map_span (v 0) (v 1) (v 6) (v 5) (v 4) (v 13) (v 12));
   eqq (v 0) (v 1) (v 3) (v 4) (v 15) (unary_map_span (v 0) (v 1) (v 5) (v 3) (v 4) (v 11) (v 14))].
Local Definition template :=
  conclusion (v 20) (v 19) (v 18) (v 17) (v 16) (v 11) (v 10) (v 5).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Definition posted_canonical_cylinder_endpoint_pasting
  W X A L R U V canonical_z canonical_w post_z post_w post_z_path post_w_path middle inner actual normalize_z normalize_w normalize_mid normalize_inner normalize_outer :=
  coh (tel_ctx params) template [normalize_outer;normalize_inner;normalize_mid;normalize_w;normalize_z;actual;inner;middle;post_w_path;post_z_path;post_w;post_z;canonical_w;canonical_z;V;U;R;L;A;X;W].

Theorem posted_canonical_cylinder_endpoint_pasting_typed Σ Γ
  W X A L R U V canonical_z canonical_w post_z post_w post_z_path post_w_path middle inner actual normalize_z normalize_w normalize_mid normalize_inner normalize_outer :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ L (mapT W X)) ->
  derivable Σ (j_tm Γ R (mapT W X)) ->
  derivable Σ (j_tm Γ U (mapT W X)) ->
  derivable Σ (j_tm Γ V (mapT W X)) ->
  derivable Σ (j_tm Γ canonical_z (eqm W X U A)) ->
  derivable Σ (j_tm Γ canonical_w (eqm W X V A)) ->
  derivable Σ (j_tm Γ post_z (eqm W X L A)) ->
  derivable Σ (j_tm Γ post_w (eqm W X R A)) ->
  derivable Σ (j_tm Γ post_z_path (eqm W X U L)) ->
  derivable Σ (j_tm Γ post_w_path (eqm W X V R)) ->
  derivable Σ (j_tm Γ middle (eqm W X V U)) ->
  derivable Σ (j_tm Γ inner (eqm W X U R)) ->
  derivable Σ (j_tm Γ actual (eqm W X L R)) ->
  derivable Σ (j_tm Γ normalize_z (eqq W X U L post_z_path (chain W X U A L canonical_z (reverse W X L A post_z)))) ->
  derivable Σ (j_tm Γ normalize_w (eqq W X V R post_w_path (chain W X V A R canonical_w (reverse W X R A post_w)))) ->
  derivable Σ (j_tm Γ normalize_mid (eqq W X V U middle (chain W X V A U canonical_w (reverse W X U A canonical_z)))) ->
  derivable Σ (j_tm Γ normalize_inner (eqq W X U R inner (unary_map_span W X V U R middle post_w_path))) ->
  derivable Σ (j_tm Γ normalize_outer (eqq W X L R actual (unary_map_span W X U L R post_z_path inner))) ->
  derivable Σ (j_tm Γ
    (posted_canonical_cylinder_endpoint_pasting W X A L R U V canonical_z canonical_w post_z post_w post_z_path post_w_path middle inner actual normalize_z normalize_w normalize_mid normalize_inner normalize_outer)
    (conclusion W X A L R post_z post_w actual)).
Proof.
  intros W_t X_t A_t L_t R_t U_t V_t canonical_z_t canonical_w_t post_z_t post_w_t post_z_path_t post_w_path_t middle_t inner_t actual_t normalize_z_t normalize_w_t normalize_mid_t normalize_inner_t normalize_outer_t.
  set (args := [normalize_outer;normalize_inner;normalize_mid;normalize_w;normalize_z;actual;inner;middle;post_w_path;post_z_path;post_w;post_z;canonical_w;canonical_z;V;U;R;L;A;X;W]).
  assert (formed : derivable Σ (j_ty (tel_ctx params) template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 50 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh (tel_ctx params) template args) (template[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 45). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_t).
Qed.
