(* Associativity and the action on equations of binary postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition RunSound
  SubstitutionJudgment TermFormation TensorUnit.
Import ListNotations.

Definition binary_map_equation A B X p q e :=
  Cel (Hom (Some ([A; B], X)) 2 [(Eq, p, q)]) e.

Definition binary_post_equation A B X Y p q e f :=
  term (postc (binary_map_equation A B X p q e) Y f).

Definition binary_whisk_equation A B X Y p f g e :=
  let c := Cel (Hom (Some ([X], Y)) 1 [(Eq, f, g)]) e in
  term (whisk [Some ([A; B], p)] None c).

Local Definition binary_assoc_context :=
  [maps [var 3] (var 2); maps [var 3] (var 2); maps [var 4;var 3] (var 2); star;star;star;star;star].

Local Definition binary_assoc_type :=
  let A := var 7 in let B := var 6 in let X := var 5 in let Y := var 4 in let Z := var 3 in
  let p := var 2 in let f := var 1 in let g := var 0 in
  eqT (maps [A; B] Z) (binary_comp A B Y Z (binary_comp A B X Y p f) g)
    (binary_comp A B X Z p (thenm X Y Z f g)).

Definition binary_assoc A B X Y Z p f g :=
  coh binary_assoc_context binary_assoc_type [g; f; p; Z; Y; X; B; A].

Local Definition binary_post_equation_context :=
  [maps [var 4] (var 3); eqT (maps [var 5; var 4] (var 3)) (var 1) (var 0);
   maps [var 4; var 3] (var 2); maps [var 3; var 2] (var 1); star;star;star;star].

Local Definition binary_whisk_equation_context :=
  [eqT (maps [var 4] (var 3)) (var 1) (var 0); maps [var 3] (var 2); maps [var 2] (var 1);
   maps [var 3; var 2] (var 1); star;star;star;star].

Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma binary_assoc_template :
  derivable [] (j_tm binary_assoc_context (binary_assoc (var 7) (var 6) (var 5) (var 4) (var 3)
    (var 2) (var 1) (var 0)) binary_assoc_type).
Proof. apply (run_sound [] 20 [] _ empty_ctx); vm_compute; reflexivity. Qed.

Local Lemma binary_post_equation_template :
  let A := var 7 in let B := var 6 in let X := var 5 in let Y := var 4 in
  let p := var 3 in let q := var 2 in let e := var 1 in let f := var 0 in
  derivable [] (j_tm binary_post_equation_context (binary_post_equation A B X Y p q e f)
    (eqT (maps [A; B] Y) (binary_comp A B X Y p f) (binary_comp A B X Y q f))).
Proof. cbn zeta. apply (run_sound [] 20 [] _ empty_ctx); vm_compute; reflexivity. Qed.

Local Lemma binary_whisk_equation_template :
  let A := var 7 in let B := var 6 in let X := var 5 in let Y := var 4 in
  let p := var 3 in let f := var 2 in let g := var 1 in let e := var 0 in
  derivable [] (j_tm binary_whisk_equation_context (binary_whisk_equation A B X Y p f g e)
    (eqT (maps [A; B] Y) (binary_comp A B X Y p f) (binary_comp A B X Y p g))).
Proof. cbn zeta. apply (run_sound [] 20 [] _ empty_ctx); vm_compute; reflexivity. Qed.

Theorem binary_assoc_typed Σ Γ A B X Y Z p f g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ p (maps [A; B] X)) -> derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ g (maps [Y] Z)) ->
  derivable Σ (j_tm Γ (binary_assoc A B X Y Z p f g)
    (eqT (maps [A; B] Z) (binary_comp A B Y Z (binary_comp A B X Y p f) g)
      (binary_comp A B X Z p (thenm X Y Z f g)))).
Proof.
  intros checked A_typed B_typed X_typed Y_typed Z_typed p_typed f_typed g_typed.
  pose proof (derivable_registry_extension [] Σ _ binary_assoc_template) as template.
  assert (args : derivable Σ (j_sub Γ [g; f; p; Z; Y; X; B; A] binary_assoc_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.

Theorem binary_post_equation_typed Σ Γ A B X Y p q e f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ p (maps [A; B] X)) -> derivable Σ (j_tm Γ q (maps [A; B] X)) ->
  derivable Σ (j_tm Γ e (eqT (maps [A; B] X) p q)) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ (binary_post_equation A B X Y p q e f)
    (eqT (maps [A; B] Y) (binary_comp A B X Y p f) (binary_comp A B X Y q f))).
Proof.
  intros checked A_typed B_typed X_typed Y_typed p_typed q_typed e_typed f_typed.
  pose proof (derivable_registry_extension [] Σ _ binary_post_equation_template) as template.
  assert (args : derivable Σ (j_sub Γ [f; e; q; p; Y; X; B; A] binary_post_equation_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.

Theorem binary_whisk_equation_typed Σ Γ A B X Y p f g e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ p (maps [A; B] X)) -> derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ g (maps [X] Y)) ->
  derivable Σ (j_tm Γ e (eqT (maps [X] Y) f g)) ->
  derivable Σ (j_tm Γ (binary_whisk_equation A B X Y p f g e)
    (eqT (maps [A; B] Y) (binary_comp A B X Y p f) (binary_comp A B X Y p g))).
Proof.
  intros checked A_typed B_typed X_typed Y_typed p_typed f_typed g_typed e_typed.
  pose proof (derivable_registry_extension [] Σ _ binary_whisk_equation_template) as template.
  assert (args : derivable Σ (j_sub Γ [e; g; f; p; Y; X; B; A] binary_whisk_equation_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.
