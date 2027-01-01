(* The pseudo pushout recursor used in the equivalence case of descent. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions Scope.
From CaTTExp.Facts Require Import CompleteSubstitution InverseResidualSubstitution
  Presupposition RunSound ScopeReflection ConeSubstitution PasteSubstitution TypedSliceProjectionSources SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Definition pushout_rec C A B f g X a b c :=
  lft (pushout_sg C A B f g) [c;b;a;X] 0.

Local Definition recursor_parameters :=
  tel_ctx [star;star;star;mapT (var 0) (var 1);mapT (var 0) (var 2);star;
    mapT (var 1) (var 5);mapT (var 2) (var 5);
    eqm (var 0) (var 5)
      (thenm (var 0) (var 1) (var 5) (var 3) (var 6))
      (thenm (var 0) (var 2) (var 5) (var 4) (var 7))].

Local Definition recursor_template :=
  pushout_rec (var 8) (var 7) (var 6) (var 5) (var 4)
    (var 3) (var 2) (var 1) (var 0).

Local Lemma recursor_template_typed Σ :
  derivable Σ (j_tm recursor_parameters recursor_template
    (mapT (gen (pushout_sg (var 8) (var 7) (var 6) (var 5) (var 4)) 0) (var 3))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 45 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma pushout_signature_substitution ρ C A B f g :
  sub_sg ρ (pushout_sg C A B f g) =
  pushout_sg (sub ρ C) (sub ρ A) (sub ρ B) (sub ρ f) (sub ρ g).
Proof.
  set (template := gen (pushout_sg (var 4) (var 3) (var 2) (var 1) (var 0)) 0).
  assert (scoped : scoped_tm 5 template).
  { apply check_tm_scope_sound. vm_compute. reflexivity. }
  pose proof (subst_scoped_macro ρ template [g;f;B;A;C] scoped) as action.
  exact (f_equal (fun u => match u with gen Q _ => Q | _ => Sg First [] end) action).
Qed.

Local Lemma pushout_rec_substitution C A B f g X a b c :
  recursor_template[! [c;b;a;X;g;f;B;A;C]] = pushout_rec C A B f g X a b c.
Proof.
  unfold recursor_template, pushout_rec.
  change (lft (sub_sg (at_ [c;b;a;X;g;f;B;A;C])
    (pushout_sg (var 8) (var 7) (var 6) (var 5) (var 4))) [c;b;a;X] 0 =
    lft (pushout_sg C A B f g) [c;b;a;X] 0).
  now rewrite pushout_signature_substitution.
Qed.

Theorem pushout_rec_typed Σ Γ C A B f g X a b c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ f (mapT C A)) ->
  derivable Σ (j_tm Γ g (mapT C B)) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT A X)) -> derivable Σ (j_tm Γ b (mapT B X)) ->
  derivable Σ (j_tm Γ c (eqm C X (thenm C A X f a) (thenm C B X g b))) ->
  derivable Σ (j_tm Γ (pushout_rec C A B f g X a b c) (mapT (gen (pushout_sg C A B f g) 0) X)).
Proof.
  intros checked Ct At Bt ft gt Xt atype btype ct.
  pose proof (recursor_template_typed Σ) as template.
  assert (arguments : derivable Σ (j_sub Γ [c;b;a;X;g;f;B;A;C] recursor_parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments template) as action.
  rewrite pushout_rec_substitution in action.
  change (derivable Σ (j_tm Γ (pushout_rec C A B f g X a b c)
    (mapT (gen (sub_sg (at_ [c;b;a;X;g;f;B;A;C])
      (pushout_sg (var 8) (var 7) (var 6) (var 5) (var 4))) 0) X))) in action.
  now rewrite pushout_signature_substitution in action.
Qed.

Local Definition pushout_parameters :=
  tel_ctx [star;star;star;mapT (var 0) (var 1);mapT (var 0) (var 2)].
Local Definition pushout_template := pushout_sg (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma pushout_template_typed Σ :
  derivable Σ (j_tm pushout_parameters (gen pushout_template 0) star).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.

Theorem pushout_generators_typed Σ Γ C A B f g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ f (mapT C A)) -> derivable Σ (j_tm Γ g (mapT C B)) ->
  let P := pushout_sg C A B f g in
  let V := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  derivable Σ (j_tm Γ V star) /\
  derivable Σ (j_tm Γ a (mapT A V)) /\
  derivable Σ (j_tm Γ b (mapT B V)) /\
  derivable Σ (j_tm Γ (gen P 3) (eqm C V (thenm C A V f a) (thenm C B V g b))).
Proof.
  intros checked Ct At Bt ft gt P V a b.
  pose proof (pushout_template_typed Σ) as template.
  assert (args : derivable Σ (j_sub Γ [g;f;B;A;C] pushout_parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as object.
  change (derivable Σ (j_tm Γ (gen (sub_sg (at_ [g;f;B;A;C]) pushout_template) 0) star)) in object.
  unfold pushout_template in object.
  rewrite pushout_signature_substitution in object.
  change (derivable Σ (j_tm Γ V star)) in object.
  split; [exact object|].
  assert (size : sg_size P = 4) by reflexivity.
  repeat split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object;
    try solve [rewrite size; lia].
  - change (mapT ((wk (length [V]) A)[! [V]]) V = mapT A V).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change (mapT ((wk (length [a;V]) B)[! [a;V]]) V = mapT B V).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change ((eqm (wk 3 C) (var 2)
      (thenm (wk 3 C) (wk 3 A) (var 2) (wk 3 f) (var 1))
      (thenm (wk 3 C) (wk 3 B) (var 2) (wk 3 g) (var 0)))[^ [b;a;V]] =
      eqm C V (thenm C A V f a) (thenm C B V g b)).
    unfold eqm, mapT. rewrite subst_eqT, InverseResidualSubstitution.subst_maps, !subst_thenm.
    assert (cancel : forall u, (wk 3 u)[! [b;a;V]] = u)
      by exact (SourceSubstitution.subst_args_cancel_wk [b;a;V]).
    unfold sub_args. cbn [map]. now rewrite !cancel.
Qed.
