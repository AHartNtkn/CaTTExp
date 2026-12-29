(* Formation of ordinary comma signatures and binary products. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution PlacesAmbientComma
  NamedTermSubstitution Presupposition RunSound SignatureProjectionTyping
  SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* The reflected templates have only variable parameters. Typed substitution
   instantiates the checked derivations in an arbitrary ambient context. *)
Local Definition comma_parameters : list ty :=
  [maps [var 2] (var 1); maps [var 2] (var 0); star; star; star].

Local Definition comma_template flip g :=
  gen (comma_ob_sg flip g (var 4) (var 3) (var 2) (var 1) (var 0)) 0.

Local Lemma comma_parameter_context Σ : derivable Σ (j_ctx comma_parameters).
Proof.
  change (derivable ([] ++ Σ) (j_ctx comma_parameters)).
  apply derivable_registry_extension.
  apply (run_sound [] 15 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma comma_template_typed Σ flip g :
  g <= 1 -> derivable Σ (j_tm comma_parameters (comma_template flip g) star).
Proof.
  intros gap. change (derivable ([] ++ Σ) (j_tm comma_parameters (comma_template flip g) star)).
  apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context).
  destruct g as [|[|g]]; [| |lia]; destruct flip; vm_compute; reflexivity.
Qed.

Local Lemma comma_arguments Σ Γ N X P n x :
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ n (maps [N] P)) ->
  derivable Σ (j_tm Γ x (maps [X] P)) ->
  derivable Σ (j_sub Γ [x;n;P;X;N] comma_parameters).
Proof.
  intros N_typed X_typed P_typed n_typed x_typed.
  apply substitution_iff. split; [apply comma_parameter_context|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context Σ Γ N star N_typed).
Qed.

Theorem comma_object_typed Σ Γ flip g N X P n x :
  definitions_ok Σ ->
  g <= 1 ->
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ n (maps [N] P)) ->
  derivable Σ (j_tm Γ x (maps [X] P)) ->
  derivable Σ (j_tm Γ (gen (comma_ob_sg flip g N X P n x) 0) star).
Proof.
  intros registry gap N_typed X_typed P_typed n_typed x_typed.
  pose proof (comma_arguments Σ Γ N X P n x N_typed X_typed P_typed n_typed x_typed) as args.
  pose proof (substitute_complete_term Σ registry comma_parameters Γ [x;n;P;X;N]
    (comma_template flip g) star args (comma_template_typed Σ flip g gap)) as instance.
  change (derivable Σ (j_tm Γ
    (gen (sub_sg (at_ [x;n;P;X;N]) (comma_ob_sg flip g (var 4) (var 3) (var 2) (var 1) (var 0))) 0)
    star)) in instance.
  now rewrite comma_ob_sg_ambient_substitution in instance.
Qed.

Theorem comma_signature_formed Σ Γ flip g N X P n x :
  definitions_ok Σ ->
  g <= 1 ->
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ n (maps [N] P)) ->
  derivable Σ (j_tm Γ x (maps [X] P)) ->
  last_signature_over Σ Γ (entries (comma_ob_sg flip g N X P n x)).
Proof.
  intros registry gap N_typed X_typed P_typed n_typed x_typed.
  apply (generated_signature_over Σ Γ (comma_ob_sg flip g N X P n x) 0 star).
  now apply comma_object_typed.
Qed.

Lemma times_signature_substitution f A B :
  sub_sg f (times_sg A B) = times_sg (sub f A) (sub f B).
Proof. unfold times_sg. now rewrite comma_ob_sg_ambient_substitution. Qed.

Lemma times_substitution f A B :
  sub f (times A B) = times (sub f A) (sub f B).
Proof.
  change (gen (sub_sg f (times_sg A B)) 0 = times (sub f A) (sub f B)).
  now rewrite times_signature_substitution.
Qed.

Local Lemma product_parameter_context Σ : derivable Σ (j_ctx [star;star]).
Proof.
  change (derivable ([] ++ Σ) (j_ctx [star;star])).
  apply derivable_registry_extension.
  apply (run_sound [] 8 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma times_template_typed Σ :
  derivable Σ (j_tm [star;star] (times (var 1) (var 0)) star).
Proof.
  change (derivable ([] ++ Σ) (j_tm [star;star] (times (var 1) (var 0)) star)).
  apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem times_typed Σ Γ A B :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (times A B) star).
Proof.
  intros registry A_typed B_typed.
  assert (args : derivable Σ (j_sub Γ [B;A] [star;star])).
  { apply substitution_iff. split; [apply product_parameter_context|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ A star A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args
    (times_template_typed Σ)) as instance.
  change (derivable Σ (j_tm Γ (sub (at_ [B;A]) (times (var 1) (var 0))) star)) in instance.
  now rewrite times_substitution in instance.
Qed.

Theorem times_signature_formed Σ Γ A B :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  last_signature_over Σ Γ (entries (times_sg A B)).
Proof.
  intros registry A_typed B_typed.
  apply (generated_signature_over Σ Γ (times_sg A B) 0 star).
  now apply times_typed.
Qed.

Local Lemma to_bang_substitution f X t :
  sub f (to_bang X t) = to_bang (sub f X) (sub f t).
Proof.
  unfold to_bang.
  change (con (eLift top_sg [sub f X])
    (eqT (maps [sub (up_sub 1 f) (wk 1 X)] top)
      (bang (sub (up_sub 1 f) (wk 1 X))) (var 0))
    (reflT (maps [sub f X] top) (bang (sub f X))) [sub f t] =
   con (eLift top_sg [sub f X])
    (eqT (maps [wk 1 (sub f X)] top) (bang (wk 1 (sub f X))) (var 0))
    (reflT (maps [sub f X] top) (bang (sub f X))) [sub f t]).
  now rewrite sub_wk_ambient.
Qed.

Local Lemma top_eq_substitution f X t u :
  sub f (top_eq X t u) = top_eq (sub f X) (sub f t) (sub f u).
Proof.
  unfold top_eq, glue.
  rewrite subst_gencoh.
  cbn [shape_args face_args last_gap view set_gap base_of faces flat_map app sub_args map snd].
  now rewrite !to_bang_substitution.
Qed.

Lemma pairing_substitution f A B W a b :
  sub f (pairing A B W a b) =
  pairing (sub f A) (sub f B) (sub f W) (sub f a) (sub f b).
Proof.
  unfold pairing at 1.
  set (H := set_gap 1 (view (maps [W] top))).
  set (t := thenm W A top a (bang A)).
  set (u := thenm W B top b (bang B)).
  change (lft (sub_sg f (times_sg A B))
    [sub f (arrow_of H t u (top_eq W t u)); sub f b; sub f a; sub f W] 0 =
    pairing (sub f A) (sub f B) (sub f W) (sub f a) (sub f b)).
  rewrite times_signature_substitution, subst_arrow_of, top_eq_substitution.
  reflexivity.
Qed.

Local Definition pair_parameters : list ty :=
  [maps [var 1] (var 2); maps [var 0] (var 2); star; star; star].

Local Lemma pair_parameter_context Σ : derivable Σ (j_ctx pair_parameters).
Proof.
  change (derivable ([] ++ Σ) (j_ctx pair_parameters)).
  apply derivable_registry_extension.
  apply (run_sound [] 15 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma pairing_template_typed Σ :
  derivable Σ (j_tm pair_parameters (pairing (var 4) (var 3) (var 2) (var 1) (var 0))
    (maps [var 2] (times (var 4) (var 3)))).
Proof.
  change (derivable ([] ++ Σ) (j_tm pair_parameters
    (pairing (var 4) (var 3) (var 2) (var 1) (var 0)) (maps [var 2] (times (var 4) (var 3))))).
  apply derivable_registry_extension.
  apply (run_sound [] 35 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem pairing_typed Σ Γ A B W a b :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (maps [W] A)) ->
  derivable Σ (j_tm Γ b (maps [W] B)) ->
  derivable Σ (j_tm Γ (pairing A B W a b) (maps [W] (times A B))).
Proof.
  intros registry A_typed B_typed W_typed a_typed b_typed.
  assert (args : derivable Σ (j_sub Γ [b;a;W;B;A] pair_parameters)).
  { apply substitution_iff. split; [apply pair_parameter_context|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ A star A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args
    (pairing_template_typed Σ)) as instance.
  change (derivable Σ (j_tm Γ
      (sub (at_ [b;a;W;B;A]) (pairing (var 4) (var 3) (var 2) (var 1) (var 0)))
      (maps [W] (sub (at_ [b;a;W;B;A]) (times (var 4) (var 3)))))) in instance.
  now rewrite pairing_substitution, times_substitution in instance.
Qed.
