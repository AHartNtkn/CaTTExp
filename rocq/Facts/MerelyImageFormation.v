(* Formation and generators for the signature of points merely in an image. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition RunSound ScopeReflection
  SignatureProjectionTyping SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition im_level_entries :=
  let M := v 3 in let p := v 4 in let P := pull_sg M M (v 1) p p in let MM := gen P 0 in
  [carrier; proj (v 1); op_ (maps [v 0] M); over (v 2);
   op_ (eqT (maps [MM] M) (gen P 1) (gen P 2)); over (gen P 3)].

Local Definition im_template_signature :=
  Sg First (fold_left (fun prior e =>
    record prior (lower_entry (3 + total entry_size prior) e) :: prior) im_level_entries []).

Local Lemma im_template_scoped : scoped_sg 3 im_template_signature.
Proof. apply check_sg_scope_sound. vm_compute. reflexivity. Qed.

Lemma im_signature_substitution f G H a :
  sub_sg f (Im_sg G H a) = Im_sg (sub f G) (sub f H) (sub f a).
Proof.
  assert (objects : sub f (gen (Im_sg G H a) 0) =
    gen (Im_sg (sub f G) (sub f H) (sub f a)) 0).
  { change (sub f ((gen im_template_signature 0)[! [a;H;G]]) =
      (gen im_template_signature 0)[! sub_args f [a;H;G]]).
    now apply subst_scoped_macro, im_template_scoped. }
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) objects).
Qed.

Lemma im_generator_substitution f G H a i :
  sub f (gen (Im_sg G H a) i) = gen (Im_sg (sub f G) (sub f H) (sub f a)) i.
Proof.
  change (gen (sub_sg f (Im_sg G H a)) i = gen (Im_sg (sub f G) (sub f H) (sub f a)) i).
  now rewrite im_signature_substitution.
Qed.

Local Definition im_parameters : list ty := [maps [v 1] (v 0); star; star].
Local Definition im_template := Im_sg (v 2) (v 1) (v 0).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* The reflected judgments are over a fixed variable context. *)
Local Lemma im_template_object_typed Σ : derivable Σ (j_tm im_parameters (gen im_template 0) star).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma im_template_projection_typed Σ :
  derivable Σ (j_tm im_parameters (gen im_template 1) (maps [gen im_template 0] (v 1))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma im_arguments Σ Γ G H a :
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ a (maps [G] H)) ->
  derivable Σ (j_sub Γ [a;H;G] im_parameters).
Proof.
  intros G_typed H_typed a_typed.
  apply substitution_iff. split.
  - exact (term_context Σ _ _ _ (im_template_object_typed Σ)).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed).
Qed.

Theorem im_object_typed Σ Γ G H a :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ a (maps [G] H)) ->
  derivable Σ (j_tm Γ (gen (Im_sg G H a) 0) star).
Proof.
  intros registry G_typed H_typed a_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _
    (im_arguments Σ Γ G H a G_typed H_typed a_typed) (im_template_object_typed Σ)) as typed.
  unfold im_template in typed. now rewrite im_generator_substitution in typed.
Qed.

Theorem im_signature_formed Σ Γ G H a :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ a (maps [G] H)) ->
  first_signature_over Σ Γ (entries (Im_sg G H a)).
Proof.
  intros registry G_typed H_typed a_typed.
  exact (generated_signature_over Σ Γ _ 0 star (im_object_typed Σ Γ G H a registry G_typed H_typed a_typed)).
Qed.

Theorem im_projection_typed Σ Γ G H a :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ a (maps [G] H)) ->
  derivable Σ (j_tm Γ (gen (Im_sg G H a) 1) (maps [gen (Im_sg G H a) 0] H)).
Proof.
  intros registry G_typed H_typed a_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _
    (im_arguments Σ Γ G H a G_typed H_typed a_typed) (im_template_projection_typed Σ)) as typed.
  change (derivable Σ (j_tm Γ (sub (at_ [a;H;G]) (gen im_template 1))
    (maps [sub (at_ [a;H;G]) (gen im_template 0)] H))) in typed.
  unfold im_template in typed. now rewrite !im_generator_substitution in typed.
Qed.
