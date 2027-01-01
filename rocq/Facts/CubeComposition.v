(* Compose equalities between parallel square comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import PullbackSquarePastingLaws.
Import ListNotations.
Local Abbreviation v := var.

Local Definition base := eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   base; base; base; eqT base (v 6) (v 7); eqT base (v 7) (v 8)].

Definition cube_chain W X a b x y e f g h i :=
  gencoh parameters (eqT base (v 6) (v 8)) [W; X; a; b; x; y; e; f; g; h; i].


Lemma cube_chain_typed Σ Γ W X a b x y e f g h i :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ e (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ g (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ h (eqT (eqq W X a b x y) e f)) ->
  derivable Σ (j_tm Γ i (eqT (eqq W X a b x y) f g)) ->
  derivable Σ (j_tm Γ (cube_chain W X a b x y e f g h i) (eqT (eqq W X a b x y) e g)).
Proof.
  intros W_type X_type a_type b_type x_type y_type e_type f_type g_type h_type i_type.
  set (D := tel_ctx parameters).
  set (C := eqT (eqq (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)) (v 4) (v 2)).
  set (args := [i; h; g; f; e; y; x; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence Σ Γ D C args 28 19).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  -
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition append_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (v 8) (v 9)].
Definition cube_append_type W X a b x y z R e f :=
  eqT (eqq W X a b x z)
    (PullbackConeComparison.square_chain W X a b x y z e R)
    (PullbackConeComparison.square_chain W X a b x y z f R).
Definition cube_append W X a b x y z R e f h :=
  gencoh append_parameters
    (cube_append_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W;X;a;b;x;y;z;R;e;f;h].
Theorem cube_append_typed Σ Γ W X a b x y z R e f h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (eqm W X a b)) ->
  derivable Σ (j_tm Γ R (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ e (eqq W X a b x y)) -> derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ h (eqT (eqq W X a b x y) e f)) ->
  derivable Σ (j_tm Γ (cube_append W X a b x y z R e f h) (cube_append_type W X a b x y z R e f)).
Proof.
  intros W_type X_type a_type b_type x_type y_type z_type R_type e_type f_type h_type.
  set (D := tel_ctx append_parameters).
  set (C := cube_append_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;f;e;R;z;y;x;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence Σ Γ D C args 30 24).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  -
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition reverse_parameters := firstn 8 parameters ++ [eqT base (v 6) (v 7)].
Definition cube_reverse W X a b x y e f h :=
  gencoh reverse_parameters (eqT base (v 7) (v 6)) [W;X;a;b;x;y;e;f;h].
Theorem cube_reverse_typed Σ Γ W X a b x y e f h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ e (eqq W X a b x y)) -> derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ h (eqT (eqq W X a b x y) e f)) ->
  derivable Σ (j_tm Γ (cube_reverse W X a b x y e f h) (eqT (eqq W X a b x y) f e)).
Proof.
  intros W_type X_type a_type b_type x_type y_type e_type f_type h_type.
  set (D := tel_ctx reverse_parameters).
  set (C := eqT (eqq (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)) (v 1) (v 2)).
  set (args := [h;f;e;y;x;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence Σ Γ D C args 28 19).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  -
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
