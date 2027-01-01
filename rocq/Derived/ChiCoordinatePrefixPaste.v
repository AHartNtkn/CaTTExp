(* Attach two map-path edges to a checked return of the final edge. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Definition parameters :=
  [star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 4) (v 6);
   eqq (v 0) (v 1) (v 4) (v 6) (chain (v 0) (v 1) (v 4) (v 5) (v 6) (v 9) (v 10)) (v 11)].

Definition chi_coordinate_prefix_paste_type W T a b c d e p q r s final :=
  eqq W T a e (chain W T a d e (chain_three_maps W T a b c d p q r) s)
    (chain_three_maps W T a b c e p q final).
Local Definition template :=
  lower_ty 13 (chi_coordinate_prefix_paste_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.

Definition chi_coordinate_prefix_paste W T a b c d e p q r s final agreement :=
  coh (tel_ctx parameters) template [agreement;final;s;r;q;p;e;d;c;b;a;T;W].

Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.

Theorem chi_coordinate_prefix_paste_typed Sigma Gamma W T a b c d e p q r s final agreement :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c d)) -> derivable Sigma (j_tm Gamma s (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma final (eqm W T c e)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T c e (chain W T c d e r s) final)) ->
  derivable Sigma (j_tm Gamma (chi_coordinate_prefix_paste W T a b c d e p q r s final agreement)
    (chi_coordinate_prefix_paste_type W T a b c d e p q r s final)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type p_type q_type r_type s_type final_type agreement_type.
  set (args := [agreement;final;s;r;q;p;e;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
