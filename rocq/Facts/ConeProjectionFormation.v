(* The second map field of a two-legged cone, in a morphism with typed first leg. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConePartsSubstitution ConeSubstitution
  PasteSubstitution Presupposition RunSound SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition cone_map_signature E X := Sg Last
  [field (maps [v 1] (wk 2 X)) [Some 1]; field (maps [v 0] (wk 1 E)) [Some 1]; carrier].

Local Definition map_part E X W a b n := part_at (cone_map_signature E X) [b; a; W] n.

Local Lemma map_signature_substitution f E X :
  sub_sg f (cone_map_signature E X) = cone_map_signature (sub f E) (sub f X).
Proof.
  change (Sg Last [field (maps [v 1] (sub (up_sub 2 f) (wk 2 X))) [Some 1];
    field (maps [v 0] (sub (up_sub 1 f) (wk 1 E))) [Some 1]; carrier] =
    cone_map_signature (sub f E) (sub f X)).
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma first_map_part_substitution f E X W a b :
  cone_part_substituted f (map_part E X W a b 1)
    (map_part (sub f E) (sub f X) (sub f W) (sub f a) (sub f b) 1).
Proof.
  unfold map_part. rewrite <- map_signature_substitution.
  exact (part_at_selected_substitution f Last [field (maps [v 1] (wk 2 X)) [Some 1]] [b] []
    (maps [v 0] (wk 1 E)) (wk 1 E) a [W] eq_refl carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _) eq_refl).
Qed.

Local Lemma second_map_part_substitution f E X W a b :
  cone_part_substituted f (map_part E X W a b 2)
    (map_part (sub f E) (sub f X) (sub f W) (sub f a) (sub f b) 2).
Proof.
  unfold map_part. rewrite <- map_signature_substitution.
  pose proof (carrier_cone_field [] (maps [v 0] (wk 1 E)) (wk 1 E) carrier_cone_base
    eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  exact (part_at_selected_substitution f Last [] [] [field (maps [v 0] (wk 1 E)) [Some 1]]
    (maps [v 1] (wk 2 X)) (wk 2 X) b [a; W] eq_refl first eq_refl (Nat.le_0_l _) (Nat.le_0_l _) eq_refl).
Qed.

Local Definition first_map_comp E X W a b U t k :=
  eqm W E (carried_ (map_part E X W a b 1) [k; U]) (thenm W U E k t).

Local Lemma first_map_comp_substitution f E X W a b U t k :
  sub_ty f (first_map_comp E X W a b U t k) =
  first_map_comp (sub f E) (sub f X) (sub f W) (sub f a) (sub f b) (sub f U) (sub f t) (sub f k).
Proof.
  unfold first_map_comp, eqm. rewrite subst_eqT, subst_thenm.
  rewrite (carried_substitution _ _ _ (first_map_part_substitution f E X W a b)). reflexivity.
Qed.

Local Definition map_part_arguments : list ty :=
  [first_map_comp (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   mapT (v 4) (v 1); mapT (v 0) (v 5); star;
   mapT (v 1) (v 2); mapT (v 0) (v 2); star; star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma map_part_templates Σ :
  let D := map_part (v 8) (v 7) (v 6) (v 5) (v 4) 2 in
  let args := [v 0; v 1; v 2; v 3] in
  derivable Σ (j_tm map_part_arguments (carried_ D args) (mapT (v 6) (v 7))) /\
  derivable Σ (j_tm map_part_arguments (drop_ D args) (eqm (v 6) (v 7) (carried_ D args) (v 4))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). split; apply derivable_registry_extension;
    apply (run_sound [] 65 [] _ empty_context); vm_compute; reflexivity.
Qed.

Theorem pull_second_part_drop_typed Σ Γ E X p W a b i U t k h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ a (mapT W E)) ->
  derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ t (mapT U E)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  let P := pull_sg E X X p (id_ob X) in let σ := [i; b; a; W] in
  derivable Σ (j_tm Γ h (eqm W E (carried_ (part_at P σ 1) [k; U]) (thenm W U E k t))) ->
  let D := part_at P σ 2 in let args := [h; k; t; U] in
  derivable Σ (j_tm Γ (carried_ D args) (mapT W X)) /\
  derivable Σ (j_tm Γ (drop_ D args) (eqm W X (carried_ D args) b)).
Proof.
  intros registry E_typed X_typed W_typed a_typed b_typed U_typed t_typed k_typed P σ h_typed D args.
  destruct (map_part_templates Σ) as [carried_template drop_template].
  assert (input : derivable Σ (j_sub Γ [h; k; t; U; b; a; W; X; E] map_part_arguments)).
  { apply substitution_iff. split.
    - eapply term_context. exact carried_template.
    - apply arguments_ext_iff. split.
      + do 4 (apply arguments_ext_iff; split; [|assumption]).
        do 4 (apply arguments_ext_iff; split; [|assumption]).
        apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed).
      + rewrite first_map_comp_substitution. exact h_typed. }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input carried_template) as carried_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input drop_template) as drop_typed.
  pose proof (second_map_part_substitution (at_ [h; k; t; U; b; a; W; X; E])
    (v 8) (v 7) (v 6) (v 5) (v 4)) as substitution.
  cbv zeta in carried_typed, drop_typed.
  unfold eqm in drop_typed. rewrite subst_eqT in drop_typed.
  rewrite (carried_substitution _ _ _ substitution) in carried_typed, drop_typed.
  rewrite (drop_substitution _ _ _ substitution) in drop_typed.
  exact (conj carried_typed drop_typed).
Qed.

Local Definition first_part_arguments : list ty :=
  [mapT (v 2) (v 0); star; mapT (v 0) (v 1); star; star].

Local Lemma first_part_templates Σ :
  let D := map_part (v 4) (v 4) (v 3) (v 2) (v 2) 1 in let args := [v 0; v 1] in
  derivable Σ (j_tm first_part_arguments (carried_ D args) (mapT (v 3) (v 4))) /\
  derivable Σ (j_tm first_part_arguments (drop_ D args) (eqm (v 3) (v 4) (carried_ D args) (v 2))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). split; apply derivable_registry_extension;
    apply (run_sound [] 45 [] _ empty_context); vm_compute; reflexivity.
Qed.

Theorem pull_first_part_drop_typed Σ Γ E X p W a b i U k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ k (mapT W U)) ->
  let P := pull_sg E X X p (id_ob X) in let σ := [i; b; a; W] in
  let D := part_at P σ 1 in let args := [k; U] in
  derivable Σ (j_tm Γ (carried_ D args) (mapT W E)) /\
  derivable Σ (j_tm Γ (drop_ D args) (eqm W E (carried_ D args) a)).
Proof.
  intros registry E_typed W_typed a_typed U_typed k_typed P σ D args.
  destruct (first_part_templates Σ) as [carried_template drop_template].
  assert (input : derivable Σ (j_sub Γ [k; U; a; W; E] first_part_arguments)).
  { apply substitution_iff. split.
    - eapply term_context. exact carried_template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input carried_template) as carried_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input drop_template) as drop_typed.
  pose proof (first_map_part_substitution (at_ [k; U; a; W; E])
    (v 4) (v 4) (v 3) (v 2) (v 2)) as substitution.
  cbv zeta in carried_typed, drop_typed.
  unfold eqm in drop_typed. rewrite subst_eqT in drop_typed.
  rewrite (carried_substitution _ _ _ substitution) in carried_typed, drop_typed.
  rewrite (drop_substitution _ _ _ substitution) in drop_typed.
  exact (conj carried_typed drop_typed).
Qed.
