(* Typing the components of the reverse composite as a cone morphism. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeProjectionFormation ConeSubstitution PasteSubstitution Presupposition
  ProductProjectionTyping PullbackFormation SelfPullFormation SelfPullProjectionCoherences
  RunSound SelfPullDataSubstitution SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition self_parameters : list ty := [maps [var 1] (var 0); star; star].

Local Lemma self_e_template Σ :
  let E := var 2 in let X := var 1 in let p := var 0 in
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let u := gen P 1 in
  let k := thenm B E B u (self_m E X p) in
  derivable Σ (j_tm self_parameters (self_e E X p)
    (eqm B E (carried_ (part_at P (gens P) 1) [k; B]) (thenm B B E k u))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 55 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Theorem self_e_typed Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let u := gen P 1 in
  let k := thenm B E B u (self_m E X p) in
  derivable Σ (j_tm Γ (self_e E X p)
    (eqm B E (carried_ (part_at P (gens P) 1) [k; B]) (thenm B B E k u))).
Proof.
  intros registry total base projection P B u k.
  pose proof (self_e_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [p; X; E] self_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ E star total). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  cbv zeta in instance. rewrite self_e_substitution in instance.
  unfold eqm, mapT in instance. rewrite subst_eqT in instance.
  set (P0 := pull_sg (var 2) (var 1) (var 1) (var 0) (id_ob (var 1))) in instance.
  change (gens P0) with [gen P0 3; gen P0 2; gen P0 1; gen P0 0] in instance.
  unfold P0 in instance.
  rewrite subst_self_carried in instance by (cbn [length]; repeat constructor).
  cbn [sub_args map] in instance.
  repeat rewrite PasteSubstitution.subst_thenm in instance.
  repeat rewrite subst_pull_part in instance.
  repeat rewrite PasteSubstitution.subst_identity in instance.
  rewrite self_m_substitution in instance. exact instance.
Qed.

Theorem self_x_typed Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let u := gen P 1 in let q := gen P 2 in
  let υ := gens P in let k := thenm B E B u (self_m E X p) in
  derivable Σ (j_tm Γ (self_x E X p)
    (eqm B X (carried_ (part_at P υ 2) [self_e E X p; k; u; B]) (thenm B B X k q))).
Proof.
  intros registry total base projection P B u q υ k.
  pose proof (object_identity_typed _ _ _ base) as one.
  pose proof (object_identity_typed _ _ _ total) as total_one.
  pose proof (swap_one_typed _ _ _ _ _ total base projection) as swap.
  pose proof (self_e_typed _ _ _ _ _ registry total base projection) as h_typed.
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (u_typed : derivable Σ (j_tm Γ u (maps [B] E))) by (unfold u, B, P; now apply pull_first_projection_typed).
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ registry total base base projection one)
    as [q_typed i_typed].
  pose proof (self_m_typed _ _ _ _ _ registry total base projection) as m_typed.
  set (m := self_m E X p) in *.
  assert (k_typed : derivable Σ (j_tm Γ k (maps [B] B))) by (unfold k; now apply thenm_typed).
  set (i := gen P 3).
  change (derivable Σ (j_tm Γ (self_e E X p)
    (eqm B E (carried_ (part_at P [i; q; u; B] 1) [k; B]) (thenm B B E k u)))) in h_typed.
  destruct (pull_second_part_drop_typed Σ Γ E X p B u q i B u k (self_e E X p)
    registry total base B_typed u_typed q_typed B_typed u_typed k_typed h_typed)
    as [carried_typed drop_typed].
  pose proof (pull_projection_beta_typed Σ Γ E X X p (id_ob X) E (id_ob E) p (swap_one E X p) false
    registry total base base projection one total total_one projection swap) as beta.
  set (f := thenm B E X u p).
  assert (f_typed : derivable Σ (j_tm Γ f (maps [B] X))) by (unfold f; now apply thenm_typed).
  pose proof (strip_typed Σ Γ B X f q i B_typed base f_typed q_typed i_typed) as stripped.
  set (σ := [swap_one E X p; p; id_ob E; E]) in beta.
  assert (boundary : type_ (part_at P σ 2) = mH E X).
  { change (mH E ((wk (length [id_ob E; E]) X)[! [id_ob E; E]]) = mH E X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold cone_beta in beta. cbv zeta iota in beta. fold P in beta.
  rewrite boundary in beta.
  exact (Hc_typed Σ Γ B E B X u m q p _ q _ _ _ B_typed total B_typed base
    u_typed m_typed q_typed projection beta q_typed stripped carried_typed drop_typed).
Qed.
