(* The reflexive computation for changing the total coordinate of a right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport ProductProjectionTyping ResultTypeFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.

Definition right_total_first_moved variance side W E a b B q z :=
  move variance side W E a b a B (reflT (mapT W E) a) (inv W E b B q) z.
Definition right_total_second_moved variance side W E X p a b B q z :=
  let on x := thenm W E X x p in
  move variance side W X (on a) (on b) (on a) (on B) (reflT (mapT W X) (on a))
    (post W E X p B b (inv W E b B q)) z.

Local Definition first_unit_type variance side W E a b z :=
  eqT (arrv variance side W E a b) z (right_total_first_moved variance side W E a b b (reflT (mapT W E) b) z).
Local Definition first_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition first_template variance side := lower_ty 5
  (first_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Lemma first_coherent variance side : side_holds (s_coherent (tel_ctx (first_parameters variance side)) (first_template variance side)).
Proof. apply (coherent_b_sound 55). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma first_formed variance side : derivable [] (j_ty (tel_ctx (first_parameters variance side)) (first_template variance side)).
Proof.
  apply (run_sound [] 55 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition right_total_first_unit variance side W E a b z :=
  coh (tel_ctx (first_parameters variance side)) (first_template variance side) [z;b;a;E;W].
Theorem right_total_first_unit_typed Sigma Gamma variance side W E a b z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (right_total_first_unit variance side W E a b z) (first_unit_type variance side W E a b z)).
Proof.
  intros W_type E_type a_type b_type z_type.
  set (args := [z;b;a;E;W]).
  replace (first_unit_type variance side W E a b z) with ((first_template variance side)[^args])
    by (unfold first_template, args; now destruct variance, side).
  unfold right_total_first_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (first_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply first_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, first_parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Definition second_unit_type variance side W E X p a b z :=
  let on x := thenm W E X x p in
  eqT (arrv variance side W X (on a) (on b)) z
    (right_total_second_moved variance side W E X p a b b (reflT (mapT W E) b) z).
Local Definition posted_unit_type W E X p b :=
  let B := thenm W E X b p in
  eqq W X B B (post W E X p b b (inv W E b b (reflT (mapT W E) b))) (reflT (mapT W X) B).
Local Definition posted_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1)].
Local Definition posted_template :=
  lower_ty 5 (posted_unit_type (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Lemma posted_coherent : side_holds (s_coherent (tel_ctx posted_parameters) posted_template).
Proof. apply (coherent_b_sound 65). vm_compute. reflexivity. Qed.
Local Lemma posted_formed : derivable [] (j_ty (tel_ctx posted_parameters) posted_template).
Proof.
  apply (run_sound [] 55 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Definition posted_unit W E X p b := coh (tel_ctx posted_parameters) posted_template [b;p;X;E;W].
Local Lemma posted_unit_typed Sigma Gamma W E X p b :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma (posted_unit W E X p b) (posted_unit_type W E X p b)).
Proof.
  intros W_type E_type X_type p_type b_type.
  set (args := [b;p;X;E;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx posted_parameters) posted_template args) (posted_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ posted_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact posted_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition second_path_unit_type variance side W X a b z l :=
  eqT (arrv variance side W X a b) z
    (move variance side W X a b a b (reflT (mapT W X) a) l z).
Local Definition second_parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 3);eqq (v 0) (v 1) (v 3) (v 3) (v 5) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition second_template variance side := lower_ty 7
  (second_path_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)).
Local Lemma second_coherent variance side :
  side_holds (s_coherent (tel_ctx (second_parameters variance side)) (second_template variance side)).
Proof. apply (coherent_b_sound 65). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma second_formed variance side :
  derivable [] (j_ty (tel_ctx (second_parameters variance side)) (second_template variance side)).
Proof.
  apply (run_sound [] 55 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Local Definition posted_refl_inverse W E X p b :=
  post W E X p b b (inv W E b b (reflT (mapT W E) b)).
Definition right_total_second_unit variance side W E X p a b z :=
  coh (tel_ctx (second_parameters variance side)) (second_template variance side)
    [posted_unit W E X p b;posted_refl_inverse W E X p b;z;thenm W E X b p;thenm W E X a p;X;W].
Theorem right_total_second_unit_typed Sigma Gamma variance side W E X p a b z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X (thenm W E X a p) (thenm W E X b p))) ->
  derivable Sigma (j_tm Gamma (right_total_second_unit variance side W E X p a b z)
    (second_unit_type variance side W E X p a b z)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as on_a.
  pose proof (thenm_typed Sigma Gamma W E X b p W_type E_type X_type b_type p_type) as on_b.
  pose proof (posted_unit_typed Sigma Gamma W E X p b W_type E_type X_type p_type b_type) as unit.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry unit)) as unit_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ unit_formed) as (_ & inverse & _ & _).
  set (args := [posted_unit W E X p b;posted_refl_inverse W E X p b;z;thenm W E X b p;thenm W E X a p;X;W]).
  replace (second_unit_type variance side W E X p a b z) with ((second_template variance side)[^args])
    by (unfold second_template, args; now destruct variance, side).
  unfold right_total_second_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (second_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply second_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, second_parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
