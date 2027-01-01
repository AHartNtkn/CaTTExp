(* Regroup the image path so that the pullback square is the first edge. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapTriple.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_reverse_image_original A R a b c d e f x y z p q :=
  chain_three_maps A R a b e f x
    (chain_three_maps A R b c d e y (reverse_map_equality A R d c z) p) q.
Definition chi_reverse_image_regrouped A R a b c d e f x y z p q :=
  chain_three_maps A R a d e f (three (mH A R) a b c d x y z) p q.
Definition chi_reverse_image_pasting_type A R a b c d e f x y z p q :=
  eqq A R a f (chi_reverse_image_original A R a b c d e f x y z p q)
    (chi_reverse_image_regrouped A R a b c d e f x y z p q).

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition template :=
  lower_ty 13 (chi_reverse_image_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.
Definition chi_reverse_image_pasting A R a b c d e f x y z p q :=
  coh (tel_ctx parameters) template [q;p;z;y;x;f;e;d;c;b;a;R;A].

Theorem chi_reverse_image_pasting_typed Sigma Gamma A R a b c d e f x y z p q :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma a (mapT A R)) -> derivable Sigma (j_tm Gamma b (mapT A R)) ->
  derivable Sigma (j_tm Gamma c (mapT A R)) -> derivable Sigma (j_tm Gamma d (mapT A R)) ->
  derivable Sigma (j_tm Gamma e (mapT A R)) -> derivable Sigma (j_tm Gamma f (mapT A R)) ->
  derivable Sigma (j_tm Gamma x (eqm A R a b)) -> derivable Sigma (j_tm Gamma y (eqm A R b c)) ->
  derivable Sigma (j_tm Gamma z (eqm A R d c)) -> derivable Sigma (j_tm Gamma p (eqm A R d e)) ->
  derivable Sigma (j_tm Gamma q (eqm A R e f)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_pasting A R a b c d e f x y z p q)
    (chi_reverse_image_pasting_type A R a b c d e f x y z p q)).
Proof.
  intros A_type R_type a_type b_type c_type d_type e_type f_type x_type y_type z_type p_type q_type.
  set (args := [q;p;z;y;x;f;e;d;c;b;a;R;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.

Local Definition edge_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)].
Local Definition edge_type A R a b c d x x' y z :=
  eqq A R a d (chain_three_maps A R a b c d x y z) (chain_three_maps A R a b c d x' y z).
Local Definition edge_template :=
  lower_ty 11 (edge_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).
Local Lemma edge_coherent : side_holds (s_coherent (tel_ctx edge_parameters) edge_template).
Proof. apply (coherent_b_sound 65). vm_compute. reflexivity. Qed.
Local Lemma edge_context_formed : derivable [] (j_ctx (tel_ctx edge_parameters)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma edge_formed : derivable [] (j_ty (tel_ctx edge_parameters) edge_template).
Proof. apply (run_sound [] 60 _ _ edge_context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_image_change_first A R a b c d x x' y z agreement :=
  coh (tel_ctx edge_parameters) edge_template [agreement;z;y;x';x;d;c;b;a;R;A].

Theorem chi_reverse_image_change_first_typed Sigma Gamma A R a b c d x x' y z agreement :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma (chain_three_maps A R a b c d x y z) (eqm A R a d)) ->
  derivable Sigma (j_tm Gamma x' (eqm A R a b)) ->
  derivable Sigma (j_tm Gamma agreement (eqq A R a b x x')) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_change_first A R a b c d x x' y z agreement)
    (edge_type A R a b c d x x' y z)).
Proof.
  intros A_type R_type original x'_type agreement_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R a b c d x y z original)
    as (a_type & b_type & c_type & d_type & x_type & y_type & z_type).
  set (args := [agreement;z;y;x';x;d;c;b;a;R;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx edge_parameters) edge_template args) (edge_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ edge_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact edge_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.
