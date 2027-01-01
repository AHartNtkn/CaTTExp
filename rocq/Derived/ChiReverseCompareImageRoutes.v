(* Compare the two projected paths using the four boundary faces. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation pair := cylinder_endpoint_chain.
Local Abbreviation triple := chain_three_maps.
Definition chi_reverse_compare_image_type W T a b c d e f p q r s t u :=
  eqq W T a f (pair W T a e f (triple W T a b c e p q r) s)
    (triple W T a d e f t u s).
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 5) (v 6);eqm (v 0) (v 1) (v 5) (v 3);eqm (v 0) (v 1) (v 4) (v 6);
   eqm (v 0) (v 1) (v 3) (v 6);
   eqq (v 0) (v 1) (v 4) (v 6) (v 10) (v 15);
   eqq (v 0) (v 1) (v 3) (v 6) (pair (v 0) (v 1) (v 3) (v 4) (v 6) (v 9) (v 15)) (v 16);
   eqq (v 0) (v 1) (v 2) (v 3) (v 8) (pair (v 0) (v 1) (v 2) (v 5) (v 3) (v 12) (v 14));
   eqq (v 0) (v 1) (v 5) (v 6) (v 13) (pair (v 0) (v 1) (v 5) (v 3) (v 6) (v 14) (v 16))].
Local Definition template :=
  lower_ty 21 (chi_reverse_compare_image_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 100). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 90 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 90 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_compare_image W T a b c d e f p q r s t u v' w x eq_r eq_qw eq_p eq_u :=
  coh (tel_ctx parameters) template [eq_u;eq_p;eq_qw;eq_r;x;w;v';u;t;s;r;q;p;f;e;d;c;b;a;T;W].
Theorem chi_reverse_compare_image_typed Sigma Gamma W T a b c d e f p q r s t u v' w x
  eq_r eq_qw eq_p eq_u :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) -> derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c e)) -> derivable Sigma (j_tm Gamma s (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma t (eqm W T a d)) -> derivable Sigma (j_tm Gamma u (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T d b)) -> derivable Sigma (j_tm Gamma w (eqm W T c e)) ->
  derivable Sigma (j_tm Gamma x (eqm W T b e)) ->
  derivable Sigma (j_tm Gamma eq_r (eqq W T c e r w)) ->
  derivable Sigma (j_tm Gamma eq_qw (eqq W T b e (pair W T b c e q w) x)) ->
  derivable Sigma (j_tm Gamma eq_p (eqq W T a b p (pair W T a d b t v'))) ->
  derivable Sigma (j_tm Gamma eq_u (eqq W T d e u (pair W T d b e v' x))) ->
  derivable Sigma (j_tm Gamma (chi_reverse_compare_image W T a b c d e f p q r s t u v' w x eq_r eq_qw eq_p eq_u)
    (chi_reverse_compare_image_type W T a b c d e f p q r s t u)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type f_type p_type q_type r_type s_type t_type u_type
    v_type w_type x_type r_match qw_match p_match u_match.
  set (args := [eq_u;eq_p;eq_qw;eq_r;x;w;v';u;t;s;r;q;p;f;e;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
