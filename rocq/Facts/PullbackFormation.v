(* Formation, the lift, and the diagonal of an ordinary pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution PasteSubstitution Presupposition PullConeSubstitution
  RunSound SignatureProjectionTyping SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* The reflected judgments have variable parameters. Typed substitution
   instantiates them over arbitrary well-typed inputs. *)
Local Definition pull_parameters : list ty :=
  [maps [var 2] (var 1); maps [var 2] (var 0); star; star; star].

Local Lemma pull_template_typed Σ :
  derivable Σ (j_tm pull_parameters (pull (var 4) (var 3) (var 2) (var 1) (var 0)) star).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma pull_substitution f E S X p q :
  sub f (pull E S X p q) = pull (sub f E) (sub f S) (sub f X) (sub f p) (sub f q).
Proof. apply subst_pull_part. Qed.

Local Lemma pull_parameters_typed Σ Γ E S X p q :
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_sub Γ [q; p; X; S; E] pull_parameters).
Proof.
  intros E_typed S_typed X_typed p_typed q_typed.
  apply substitution_iff. split.
  - eapply term_context. exact (pull_template_typed Σ).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed).
Qed.

Theorem pull_typed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ (pull E S X p q) star).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed.
  pose proof (pull_template_typed Σ) as template.
  pose proof (pull_parameters_typed _ _ _ _ _ _ _ E_typed S_typed X_typed p_typed q_typed) as args.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ (sub (at_ [q;p;X;S;E]) (pull (var 4) (var 3) (var 2) (var 1) (var 0))) star)) in instance.
  now rewrite pull_substitution in instance.
Qed.

Theorem pull_signature_formed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  last_signature_over Σ Γ (entries (pull_sg E S X p q)).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed.
  apply (generated_signature_over Σ Γ (pull_sg E S X p q) 0 star).
  now apply pull_typed.
Qed.

Local Lemma pull_first_projection_template Σ :
  let P := pull_sg (var 4) (var 3) (var 2) (var 1) (var 0) in
  derivable Σ (j_tm pull_parameters (gen P 1) (maps [gen P 0] (var 4))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem pull_first_projection_typed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  let P := pull_sg E S X p q in
  derivable Σ (j_tm Γ (gen P 1) (maps [gen P 0] E)).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed P.
  pose proof (pull_parameters_typed _ _ _ _ _ _ _ E_typed S_typed X_typed p_typed q_typed) as args.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args (pull_first_projection_template Σ)) as instance.
  change (derivable Σ (j_tm Γ (sub (at_ [q; p; X; S; E])
    (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) 1))
    (maps [sub (at_ [q; p; X; S; E]) (pull (var 4) (var 3) (var 2) (var 1) (var 0))] E))) in instance.
  now rewrite subst_pull_part, pull_substitution in instance.
Qed.

Local Lemma pull_second_projection_and_cell_template Σ :
  let P := pull_sg (var 4) (var 3) (var 2) (var 1) (var 0) in
  let W := gen P 0 in let e := gen P 1 in let x := gen P 2 in
  derivable Σ (j_tm pull_parameters x (maps [W] (var 3))) /\
  derivable Σ (j_tm pull_parameters (gen P 3)
    (eqm W (var 2) (thenm W (var 4) (var 2) e (var 1)) (thenm W (var 3) (var 2) x (var 0)))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). split; apply derivable_registry_extension;
    apply (run_sound [] 30 [] _ empty_context); vm_compute; reflexivity.
Qed.

Theorem pull_second_projection_and_cell_typed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  let P := pull_sg E S X p q in let W := gen P 0 in let e := gen P 1 in let x := gen P 2 in
  derivable Σ (j_tm Γ x (maps [W] S)) /\
  derivable Σ (j_tm Γ (gen P 3) (eqm W X (thenm W E X e p) (thenm W S X x q))).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed P W e x.
  pose proof (pull_parameters_typed _ _ _ _ _ _ _ E_typed S_typed X_typed p_typed q_typed) as args.
  destruct (pull_second_projection_and_cell_template Σ) as [projection cell_typed].
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args projection) as projection_instance.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args cell_typed) as cell_instance.
  set (P0 := pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) in *.
  change (derivable Σ (j_tm Γ (sub (at_ [q; p; X; S; E]) (gen P0 2))
    (maps [sub (at_ [q; p; X; S; E]) (gen P0 0)] S))) in projection_instance.
  unfold eqm in cell_instance. rewrite ConeSubstitution.subst_eqT in cell_instance.
  repeat rewrite subst_thenm in cell_instance.
  change (derivable Σ (j_tm Γ (sub (at_ [q; p; X; S; E]) (gen P0 3))
    (eqm (sub (at_ [q; p; X; S; E]) (gen P0 0)) X
      (thenm (sub (at_ [q; p; X; S; E]) (gen P0 0)) E X (sub (at_ [q; p; X; S; E]) (gen P0 1)) p)
      (thenm (sub (at_ [q; p; X; S; E]) (gen P0 0)) S X (sub (at_ [q; p; X; S; E]) (gen P0 2)) q))))
    in cell_instance.
  unfold P0 in projection_instance, cell_instance.
  repeat rewrite subst_pull_part in projection_instance.
  repeat rewrite subst_pull_part in cell_instance.
  exact (conj projection_instance cell_instance).
Qed.

Local Definition lift_parameters : list ty :=
  [eqT (maps [var 2] (var 5))
     (thenm (var 2) (var 7) (var 5) (var 1) (var 4))
     (thenm (var 2) (var 6) (var 5) (var 0) (var 3));
   maps [var 1] (var 5); maps [var 0] (var 5); star] ++ pull_parameters.

Local Lemma pull_lift_template_typed Σ :
  derivable Σ (j_tm lift_parameters
    (into_pull (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))
    (maps [var 3] (pull (var 8) (var 7) (var 6) (var 5) (var 4)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma pull_lift_arguments Σ Γ E S X p q W e x i :
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (maps [W] E)) ->
  derivable Σ (j_tm Γ x (maps [W] S)) ->
  derivable Σ (j_tm Γ i (eqT (maps [W] X) (thenm W E X e p) (thenm W S X x q))) ->
  derivable Σ (j_sub Γ [i; x; e; W; q; p; X; S; E] lift_parameters).
Proof.
  intros E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed.
  apply substitution_iff. split.
  - eapply term_context. exact (pull_lift_template_typed Σ).
  - do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 5 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed).
Qed.

Theorem into_pull_typed Σ Γ E S X p q W e x i :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (maps [W] E)) ->
  derivable Σ (j_tm Γ x (maps [W] S)) ->
  derivable Σ (j_tm Γ i (eqT (maps [W] X) (thenm W E X e p) (thenm W S X x q))) ->
  derivable Σ (j_tm Γ (into_pull E S X p q W e x i) (maps [W] (pull E S X p q))).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed.
  pose proof (pull_lift_template_typed Σ) as template.
  pose proof (pull_lift_arguments Σ Γ E S X p q W e x i
    E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed) as args.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ
    (sub (at_ [i;x;e;W;q;p;X;S;E]) (into_pull (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)))
    (maps [W] (sub (at_ [i;x;e;W;q;p;X;S;E]) (pull (var 8) (var 7) (var 6) (var 5) (var 4)))))) in instance.
  now rewrite subst_into_pull, pull_substitution in instance.
Qed.

(* Each projection comparison is checked with variable objects and cone data. *)
Local Lemma pull_projection_beta_template Σ (first : bool) :
  let E := var 8 in let S := var 7 in let X := var 6 in let p := var 5 in let q := var 4 in
  let W := var 3 in let e := var 2 in let x := var 1 in let i := var 0 in
  let P := pull_sg E S X p q in
  let j := if first then 1 else 2 in let Y := if first then E else S in
  derivable Σ (j_tm lift_parameters (cone_beta P [i; x; e; W] j)
    (eqm W Y (thenm W (gen P 0) Y (into_pull E S X p q W e x i) (gen P j)) (if first then e else x))).
Proof.
  destruct first; cbn zeta; change Σ with ([] ++ Σ); apply derivable_registry_extension;
    apply (run_sound [] 55 [] _ empty_context); vm_compute; reflexivity.
Qed.

Theorem pull_projection_beta_typed Σ Γ E S X p q W e x i (first : bool) :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (maps [W] E)) ->
  derivable Σ (j_tm Γ x (maps [W] S)) ->
  derivable Σ (j_tm Γ i (eqT (maps [W] X) (thenm W E X e p) (thenm W S X x q))) ->
  let P := pull_sg E S X p q in
  let j := if first then 1 else 2 in let Y := if first then E else S in
  derivable Σ (j_tm Γ (cone_beta P [i; x; e; W] j)
    (eqm W Y (thenm W (gen P 0) Y (into_pull E S X p q W e x i) (gen P j)) (if first then e else x))).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed P.
  pose proof (pull_lift_arguments Σ Γ E S X p q W e x i
    E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed) as args.
  destruct first;
    [pose proof (substitute_complete_term Σ registry _ _ _ _ _ args
       (pull_projection_beta_template Σ true)) as instance|
     pose proof (substitute_complete_term Σ registry _ _ _ _ _ args
       (pull_projection_beta_template Σ false)) as instance].
  all: cbv zeta iota in instance.
  all: rewrite pull_cone_beta_substitution in instance by (split; repeat constructor).
  all: unfold eqm, mapT in instance; rewrite ConeSubstitution.subst_eqT in instance.
  all: rewrite subst_thenm, !subst_pull_part, subst_into_pull in instance.
  all: exact instance.
Qed.

Theorem pull_first_beta_typed Σ Γ E S X p q W e x i :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (maps [W] E)) ->
  derivable Σ (j_tm Γ x (maps [W] S)) ->
  derivable Σ (j_tm Γ i (eqT (maps [W] X) (thenm W E X e p) (thenm W S X x q))) ->
  let P := pull_sg E S X p q in
  derivable Σ (j_tm Γ (cone_beta P [i; x; e; W] 1)
    (eqm W E (thenm W (gen P 0) E (into_pull E S X p q W e x i) (gen P 1)) e)).
Proof. intros. now apply (pull_projection_beta_typed Σ Γ E S X p q W e x i true). Qed.

Lemma diagonal_substitution f G Y g :
  sub f (diagonal G Y g) = diagonal (sub f G) (sub f Y) (sub f g).
Proof. unfold diagonal. now rewrite subst_into_pull. Qed.

Local Definition diagonal_parameters : list ty := [maps [var 1] (var 0); star; star].

Local Lemma diagonal_template_typed Σ :
  derivable Σ (j_tm diagonal_parameters (diagonal (var 2) (var 1) (var 0))
    (maps [var 2] (pull (var 2) (var 2) (var 1) (var 0) (var 0)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem diagonal_typed Σ Γ G Y g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ g (maps [G] Y)) ->
  derivable Σ (j_tm Γ (diagonal G Y g) (maps [G] (pull G G Y g g))).
Proof.
  intros registry G_typed Y_typed g_typed.
  pose proof (diagonal_template_typed Σ) as template.
  assert (args : derivable Σ (j_sub Γ [g;Y;G] diagonal_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ
    (sub (at_ [g;Y;G]) (diagonal (var 2) (var 1) (var 0)))
    (maps [G] (sub (at_ [g;Y;G]) (pull (var 2) (var 2) (var 1) (var 0) (var 0)))))) in instance.
  now rewrite diagonal_substitution, pull_substitution in instance.
Qed.
