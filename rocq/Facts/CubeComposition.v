(* Compose equalities between parallel square comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  DiagonalPathComparison PullbackConeComparison RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition base := eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   base; base; base; eqT base (v 6) (v 7); eqT base (v 7) (v 8)].

Definition cube_chain W X a b x y e f g h i :=
  gencoh parameters (eqT base (v 6) (v 8)) [W; X; a; b; x; y; e; f; g; h; i].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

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
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 19). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition whisker_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)) (v 10) (v 11)].
Local Definition sandwich W X a b x y z w L R e :=
  PullbackConeComparison.square_chain W X a b x y w L (PullbackConeComparison.square_chain W X a b y z w e R).
Local Definition whisker_type W X a b x y z w L R e f :=
  eqT (eqq W X a b x w) (sandwich W X a b x y z w L R e) (sandwich W X a b x y z w L R f).
Definition cube_whisker W X a b x y z w L R e f h :=
  gencoh whisker_parameters
    (whisker_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W;X;a;b;x;y;z;w;L;R;e;f;h].
Theorem cube_whisker_typed Σ Γ W X a b x y z w L R e f h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (eqm W X a b)) -> derivable Σ (j_tm Γ w (eqm W X a b)) ->
  derivable Σ (j_tm Γ L (eqq W X a b x y)) -> derivable Σ (j_tm Γ R (eqq W X a b z w)) ->
  derivable Σ (j_tm Γ e (eqq W X a b y z)) -> derivable Σ (j_tm Γ f (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ h (eqT (eqq W X a b y z) e f)) ->
  derivable Σ (j_tm Γ (cube_whisker W X a b x y z w L R e f h) (whisker_type W X a b x y z w L R e f)).
Proof.
  intros W_type X_type a_type b_type x_type y_type z_type w_type L_type R_type e_type f_type h_type.
  set (D := tel_ctx whisker_parameters).
  set (C := whisker_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
    (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;f;e;R;L;w;z;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition unwhisker_parameters := firstn 11 whisker_parameters.
Local Definition unsandwich W X a b x y z w L R e :=
  sandwich W X a b y x w z (reverse_path_comparison W X a b x y L)
    (reverse_path_comparison W X a b z w R) e.
Local Definition unwhisker_type W X a b x y z w L R e :=
  eqT (eqq W X a b y z)
    (unsandwich W X a b x y z w L R (sandwich W X a b x y z w L R e)) e.
Definition cube_whisker_cancel W X a b x y z w L R e :=
  gencoh unwhisker_parameters
    (unwhisker_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;X;a;b;x;y;z;w;L;R;e].
Theorem cube_whisker_cancel_typed Σ Γ W X a b x y z w L R e :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (eqm W X a b)) -> derivable Σ (j_tm Γ w (eqm W X a b)) ->
  derivable Σ (j_tm Γ L (eqq W X a b x y)) -> derivable Σ (j_tm Γ R (eqq W X a b z w)) ->
  derivable Σ (j_tm Γ e (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ (cube_whisker_cancel W X a b x y z w L R e)
    (unwhisker_type W X a b x y z w L R e)).
Proof.
  intros W_type X_type a_type b_type x_type y_type z_type w_type L_type R_type e_type.
  set (D := tel_ctx unwhisker_parameters).
  set (C := unwhisker_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
    (v 2) (v 1) (v 0)).
  set (args := [e;R;L;w;z;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition append_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqT (eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (v 8) (v 9)].
Local Definition append_type W X a b x y z R e f :=
  eqT (eqq W X a b x z)
    (PullbackConeComparison.square_chain W X a b x y z e R)
    (PullbackConeComparison.square_chain W X a b x y z f R).
Definition cube_append W X a b x y z R e f h :=
  gencoh append_parameters
    (append_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W;X;a;b;x;y;z;R;e;f;h].
Theorem cube_append_typed Σ Γ W X a b x y z R e f h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (eqm W X a b)) ->
  derivable Σ (j_tm Γ R (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ e (eqq W X a b x y)) -> derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ h (eqT (eqq W X a b x y) e f)) ->
  derivable Σ (j_tm Γ (cube_append W X a b x y z R e f h) (append_type W X a b x y z R e f)).
Proof.
  intros W_type X_type a_type b_type x_type y_type z_type R_type e_type f_type h_type.
  set (D := tel_ctx append_parameters).
  set (C := append_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;f;e;R;z;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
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
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 19). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
