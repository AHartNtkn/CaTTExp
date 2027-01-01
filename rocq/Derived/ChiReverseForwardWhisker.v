(* Whisker the forward coordinate triangle along the reverse map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (A W B T b f c d s z coord right left tail : tm).
Local Definition m := thenm A W B b f.
Local Definition on_a u := thenm A B T m u.
Local Definition on_w u := thenm W B T f u.
Local Definition pre u := thenm A W T b u.
Local Definition tail_left :=
  chain_three_maps A T (on_a d) (pre (on_w d)) (pre s) z
    (assoc3 A W B T b f d) (wh A W T b (on_w d) s left) tail.
Definition chi_reverse_forward_whisker_source := chain A T (on_a c) (on_a d) z (wh A B T m c d coord) tail_left.
Definition chi_reverse_forward_whisker_target :=
  chain_three_maps A T (on_a c) (pre (on_w c)) (pre s) z
    (assoc3 A W B T b f c) (wh A W T b (on_w c) s right) tail.
Definition chi_reverse_forward_whisker_type := eqq A T (on_a c) z
  chi_reverse_forward_whisker_source chi_reverse_forward_whisker_target.
End Return.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3);
   mapT (v 1) (v 3); mapT (v 0) (v 3); eqm (v 2) (v 3) (v 6) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 8);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 7)) (v 8);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 8)) (v 9);
   eqq (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 8) (v 11)
     (chain (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (thenm (v 1) (v 2) (v 3) (v 5) (v 7)) (v 8)
       (wh (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 10)) (v 12))].
Local Definition template := lower_ty 15 (chi_reverse_forward_whisker_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.


Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 85 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_forward_whisker A W B T b f c d s z coord right left tail agreement :=
  coh (tel_ctx parameters) template [agreement;tail;left;right;coord;z;s;d;c;f;b;T;B;W;A].

Theorem chi_reverse_forward_whisker_typed Sigma Gamma A W B T b f c d s z coord right left tail agreement :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT B T)) -> derivable Sigma (j_tm Gamma d (mapT B T)) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma coord (eqm B T c d)) ->
  derivable Sigma (j_tm Gamma right (eqm W T (thenm W B T f c) s)) ->
  derivable Sigma (j_tm Gamma left (eqm W T (thenm W B T f d) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T (thenm W B T f c) s right
    (chain W T (thenm W B T f c) (thenm W B T f d) s (wh W B T f c d coord) left))) ->
  derivable Sigma (j_tm Gamma (chi_reverse_forward_whisker A W B T b f c d s z coord right left tail agreement)
    (chi_reverse_forward_whisker_type A W B T b f c d s z coord right left tail)).
Proof.
  intros A_type W_type B_type T_type b_type f_type c_type d_type s_type z_type coord_type right_type left_type tail_type agreement_type.
  set (args := [agreement;tail;left;right;coord;z;s;d;c;f;b;T;B;W;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.
