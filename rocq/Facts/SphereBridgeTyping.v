(* Typing of the sphere comparison and of postcomposition on a map equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Definition sphere_map_equation W X a b e := Cel (Hom (Some ([W], X)) 1 [(Eq,a,b)]) e.

Local Definition post_equation_parameters :=
  [maps [var 4] (var 3); cell Eq 1 (maps [var 4] (var 3)) (var 1) (var 0);
   maps [var 3] (var 2); maps [var 2] (var 1); star; star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma post_equation_template Σ :
  let W := var 6 in let X := var 5 in let Z := var 4 in let a := var 3 in let b := var 2 in
  let e := var 1 in let p := var 0 in
  derivable Σ (j_tm post_equation_parameters (term (postc (sphere_map_equation W X a b e) Z p))
    (eqT (maps [W] Z) (thenm W X Z a p) (thenm W X Z b p))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 24 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem sphere_post_equation_typed Σ Γ W X Z a b e p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ a (maps [W] X)) -> derivable Σ (j_tm Γ b (maps [W] X)) ->
  derivable Σ (j_tm Γ e (eqT (maps [W] X) a b)) -> derivable Σ (j_tm Γ p (maps [X] Z)) ->
  derivable Σ (j_tm Γ (term (postc (sphere_map_equation W X a b e) Z p))
    (eqT (maps [W] Z) (thenm W X Z a p) (thenm W X Z b p))).
Proof.
  intros checked W_typed X_typed Z_typed a_typed b_typed e_typed p_typed.
  pose proof (post_equation_template Σ) as template. cbn zeta in template.
  assert (args : derivable Σ (j_sub Γ [p; e; b; a; Z; X; W] post_equation_parameters)).
  { apply substitution_iff. split; [exact (term_context Σ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.

Definition sphere_boundary X N p f := thenm X X N (thenm X N X p f) p.

Definition sphere_bridge X N p n s u on os :=
  let side f := [sphere_boundary X N p f; thenm X N N p (thenm N X N f p)] in
  let a f := assoc X N X N p f p in
  let w f o := whisk_eq X N N p (thenm N X N f p) u o in
  glue (H1 X N) (side n ++ [thenm X N N p u] ++ side s)
    [(1, 0, a n); (1, 2, w n on); (4, 3, a s); (4, 2, w s os)] 0 3.

Local Definition sphere_bridge_parameters := let v := var in
  tel_ctx [star; star; maps [v 0] (v 1); maps [v 1] (v 0); maps [v 1] (v 0); maps [v 1] (v 1);
    eqT (maps [v 1] (v 1)) (thenm (v 1) (v 0) (v 1) (v 3) (v 2)) (v 5);
    eqT (maps [v 1] (v 1)) (thenm (v 1) (v 0) (v 1) (v 4) (v 2)) (v 5)].

Local Lemma sphere_bridge_template Σ :
  let X := var 7 in let N := var 6 in let p := var 5 in let n := var 4 in let s := var 3 in
  let u := var 2 in let on := var 1 in let os := var 0 in
  derivable Σ (j_tm sphere_bridge_parameters (sphere_bridge X N p n s u on os)
    (eqT (maps [X] N) (sphere_boundary X N p n) (sphere_boundary X N p s))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem sphere_bridge_typed Σ Γ X N p n s u on os :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ p (maps [X] N)) -> derivable Σ (j_tm Γ n (maps [N] X)) ->
  derivable Σ (j_tm Γ s (maps [N] X)) -> derivable Σ (j_tm Γ u (maps [N] N)) ->
  derivable Σ (j_tm Γ on (eqT (maps [N] N) (thenm N X N n p) u)) ->
  derivable Σ (j_tm Γ os (eqT (maps [N] N) (thenm N X N s p) u)) ->
  derivable Σ (j_tm Γ (sphere_bridge X N p n s u on os)
    (eqT (maps [X] N) (sphere_boundary X N p n) (sphere_boundary X N p s))).
Proof.
  intros checked X_typed N_typed p_typed n_typed s_typed u_typed on_typed os_typed.
  pose proof (sphere_bridge_template Σ) as template. cbn zeta in template.
  assert (args : derivable Σ (j_sub Γ [os; on; u; s; n; p; N; X] sphere_bridge_parameters)).
  { apply substitution_iff. split; [exact (term_context Σ _ _ _ template)|].
    unfold sphere_bridge_parameters. cbn [tel_ctx tel_ctx_from].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ X star X_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.
