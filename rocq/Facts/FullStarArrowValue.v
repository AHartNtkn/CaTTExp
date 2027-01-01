(* Typing of the chosen arrow's family value (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments FullStar.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution Def19FamilyBoundaryActions
  PasteSubstitution NamedTermSubstitution ProductProjectionTyping PullbackFormation RunSound
  SubstitutionJudgment TermFormation.

Local Definition parameters :=
  tel_ctx
    [star; star; star; star; star;
     maps [var 3] (var 4); maps [var 2] (var 4); maps [var 0] (var 1);
     maps [var 1] (var 3); maps [var 1] (var 2); maps [var 0] (var 2);
     eqm (var 1) (var 4) (thenm (var 1) (var 3) (var 4) (var 8) (var 5))
       (thenm (var 1) (var 2) (var 4) (var 9) (var 6));
     eqm (var 0) (var 2) (thenm (var 0) (var 1) (var 2) (var 7) (var 9))
       (var 10)].

Local Definition template :=
  full_star_value_from_projections (var 12) (var 11) (var 10) (var 9) (var 8)
    (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma template_typed Σ :
  derivable Σ (j_tm parameters (snd template)
    (eqm (var 12) (var 8) (thenm (var 12) (var 9) (var 8) (fst template) (var 7))
      (thenm (var 12) (var 10) (var 8) (var 2) (var 6)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 32 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma projection_square_typed Σ Γ P Q H E X p a g q qa qb square over_g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ P star) -> derivable Σ (j_tm Γ Q star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) -> derivable Σ (j_tm Γ a (maps [H] X)) ->
  derivable Σ (j_tm Γ g (maps [P] Q)) -> derivable Σ (j_tm Γ q (maps [Q] E)) ->
  derivable Σ (j_tm Γ qa (maps [Q] H)) -> derivable Σ (j_tm Γ qb (maps [P] H)) ->
  derivable Σ (j_tm Γ square (eqm Q X (thenm Q E X q p) (thenm Q H X qa a))) ->
  derivable Σ (j_tm Γ over_g (eqm P H (thenm P Q H g qa) qb)) ->
  let value := full_star_value_from_projections P Q H E X p a g q qa qb square over_g in
  derivable Σ (j_tm Γ (snd value) (eqm P X (thenm P E X (fst value) p) (thenm P H X qb a))).
Proof.
  intros registry P_type Q_type H_type E_type X_type p_type a_type g_type q_type
    qa_type qb_type square_type over_g_type value.
  set (args := [over_g; square; qb; qa; q; g; a; p; X; E; H; Q; P]).
  assert (arguments : derivable Σ (j_sub Γ args parameters)).
  { apply substitution_iff. split.
    - eapply Presupposition.term_context. exact (template_typed Σ).
    - unfold args, parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (Presupposition.term_context _ _ _ _ P_type). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ arguments (template_typed Σ)) as instance.
  unfold value, template, full_star_value_from_projections in *; cbn beta iota zeta in *.
  cbn [fst snd] in instance. unfold eqm in instance. rewrite subst_eqT, subst_glue, filler_h1_substitution in instance.
  cbn [sub_args map] in instance.
  rewrite filler_post_eqT_substitution, !filler_assoc_substitution, filler_whisk_eq_substitution,
    !subst_thenm in instance.
  exact instance.
Qed.

Theorem full_star_arrow_value_typed Σ Γ F X H a b g over_g :
  let E := fam_total F in let p := fam_map F in
  let A := pull_sg E H X p a in let B := pull_sg E H X p b in
  let P := gen B 0 in let Q := gen A 0 in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ a (maps [H] X)) -> derivable Σ (j_tm Γ b (maps [H] X)) ->
  derivable Σ (j_tm Γ g (maps [P] Q)) ->
  derivable Σ (j_tm Γ over_g (eqm P H (thenm P Q H g (gen A 2)) (gen B 2))) ->
  let value := full_star_arrow_value F X H a b g over_g in
  derivable Σ (j_tm Γ (fst value) (maps [P] E)) /\
  derivable Σ (j_tm Γ (snd value)
    (eqm P X (thenm P E X (fst value) p) (thenm P H X (gen B 2) a))).
Proof.
  intros E p A B P Q registry H_type E_type X_type p_type a_type b_type g_type over_g_type value.
  pose proof (pull_typed _ _ _ _ _ _ _ registry E_type H_type X_type p_type a_type) as Q_type.
  pose proof (pull_typed _ _ _ _ _ _ _ registry E_type H_type X_type p_type b_type) as P_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ registry E_type H_type X_type p_type a_type) as q_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ registry E_type H_type X_type p_type a_type)
    as [qa_type square_type].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ registry E_type H_type X_type p_type b_type)
    as [qb_type _].
  split.
  - exact (thenm_typed _ _ _ _ _ _ _ P_type Q_type E_type g_type q_type).
  - exact (projection_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ registry
      P_type Q_type H_type E_type X_type p_type a_type g_type q_type qa_type qb_type square_type over_g_type).
Qed.
