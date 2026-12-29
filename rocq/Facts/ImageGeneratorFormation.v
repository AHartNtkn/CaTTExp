(* Build the context of the displayed image signature and type its carrier
   and the universal map from the source. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping
  EqualityTelescopeFormation ImageDeclarationTyping ImageDeclarationTypes ImageOperationSubstitution
  ImageSignatureContextShape ImageSignaturePlacement JudgmentPresentations ProductProjectionTyping
  Presupposition RenamingSyntax ResidualFormation SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters := [maps [v 1] (v 0); star; star].
Local Definition with_object := star :: parameters.
Local Definition with_projection := maps [v 0] (v 2) :: with_object.
Local Definition with_arrow := image_lifting_arrow (v 1) (v 3) (v 0) :: with_projection.
Local Definition with_arrow_over := image_arrow_over (v 2) (v 4) (v 1) (v 0) :: with_arrow.
Local Definition with_comparison := image_lifting_comparison (v 3) (v 5) (v 2) (v 1) :: with_arrow_over.
Local Definition with_comparison_over :=
  image_comparison_over (v 4) (v 6) (v 3) (v 2) (v 1) (v 0) :: with_comparison.
Local Definition with_map := maps [v 8] (v 5) :: with_comparison_over.

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Ltac image_variable formed i A :=
  let typed := fresh "typed" in
  pose proof (variable_derivable Σ _ i A formed eq_refl) as typed;
  unfold wk_ty in typed;
  rewrite ren_ty_as_sub, ?image_lifting_arrow_substitution, ?image_arrow_over_substitution,
    ?image_lifting_comparison_substitution in typed;
  exact typed.

Local Lemma image_unary_map_formed Γ X L :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_ty Γ (maps [X] L)).
Proof.
  intros X_typed L_typed. apply maps_formation_iff.
  split; [exact (term_context Σ Γ X star X_typed)|]. split; [exact L_typed|now constructor].
Qed.

Local Lemma parameters_formed : holds (j_ctx parameters).
Proof.
  assert (objects : holds (j_ctx [star;star])).
  { do 2 (apply reflexivity_context_extend; eapply derive; [apply r_star|constructor; [|constructor]]).
    eapply derive; [apply r_empty|constructor]. }
  apply reflexivity_context_extend, image_unary_map_formed.
  - image_variable objects 1 star.
  - image_variable objects 0 star.
Qed.

Local Lemma object_stage_formed : holds (j_ctx with_object).
Proof.
  apply reflexivity_context_extend.
  eapply derive; [apply r_star|now constructor; [exact parameters_formed|constructor]].
Qed.

Local Lemma projection_stage_formed : holds (j_ctx with_projection).
Proof.
  apply reflexivity_context_extend, image_unary_map_formed.
  - image_variable object_stage_formed 0 star.
  - image_variable object_stage_formed 2 star.
Qed.

Local Lemma arrow_stage_formed : holds (j_ctx with_arrow).
Proof.
  apply reflexivity_context_extend, (image_lifting_arrow_formed Σ registry).
  - image_variable projection_stage_formed 1 star.
  - image_variable projection_stage_formed 3 star.
  - image_variable projection_stage_formed 0 (maps [v 0] (v 2)).
Qed.

Local Lemma arrow_over_stage_formed : holds (j_ctx with_arrow_over).
Proof.
  apply reflexivity_context_extend, (image_arrow_over_formed Σ registry).
  - image_variable arrow_stage_formed 2 star.
  - image_variable arrow_stage_formed 4 star.
  - image_variable arrow_stage_formed 1 (maps [v 0] (v 2)).
  - image_variable arrow_stage_formed 0 (image_lifting_arrow (v 1) (v 3) (v 0)).
Qed.

Local Lemma comparison_stage_formed : holds (j_ctx with_comparison).
Proof.
  apply reflexivity_context_extend, (image_lifting_comparison_formed Σ registry).
  - image_variable arrow_over_stage_formed 3 star.
  - image_variable arrow_over_stage_formed 5 star.
  - image_variable arrow_over_stage_formed 2 (maps [v 0] (v 2)).
  - image_variable arrow_over_stage_formed 1 (image_lifting_arrow (v 1) (v 3) (v 0)).
Qed.

Local Lemma comparison_over_stage_formed : holds (j_ctx with_comparison_over).
Proof.
  apply reflexivity_context_extend, (image_comparison_over_formed Σ registry).
  - image_variable comparison_stage_formed 4 star.
  - image_variable comparison_stage_formed 6 star.
  - image_variable comparison_stage_formed 3 (maps [v 0] (v 2)).
  - image_variable comparison_stage_formed 2 (image_lifting_arrow (v 1) (v 3) (v 0)).
  - image_variable comparison_stage_formed 1 (image_arrow_over (v 2) (v 4) (v 1) (v 0)).
  - image_variable comparison_stage_formed 0 (image_lifting_comparison (v 3) (v 5) (v 2) (v 1)).
Qed.

Local Lemma map_stage_formed : holds (j_ctx with_map).
Proof.
  apply reflexivity_context_extend, image_unary_map_formed.
  - image_variable comparison_over_stage_formed 8 star.
  - image_variable comparison_over_stage_formed 5 star.
Qed.

Local Lemma image_declarations_formed : holds (j_ctx (image_declarations ++ parameters)).
Proof.
  change (holds (j_ctx (image_last_comparison :: with_map))).
  apply reflexivity_context_extend.
  apply equality_type_formation_at_last_gap.
  - apply image_unary_map_formed.
    + image_variable map_stage_formed 9 star.
    + image_variable map_stage_formed 8 star.
  - apply thenm_typed.
    + image_variable map_stage_formed 9 star.
    + image_variable map_stage_formed 6 star.
    + image_variable map_stage_formed 8 star.
    + image_variable map_stage_formed 0 (maps [v 8] (v 5)).
    + image_variable map_stage_formed 5 (maps [v 0] (v 2)).
  - image_variable map_stage_formed 7 (maps [v 1] (v 0)).
Qed.

Local Definition image_template := Img_sg (v 2) (v 1) (v 0).

Local Lemma image_template_signature :
  first_signature_over Σ parameters (entries image_template).
Proof.
  constructor.
  - exact (image_signature_placed (v 2) (v 1) (v 0)).
  - change (Forall holds (sg_ok parameters image_template)).
    unfold image_template, sg_ok. rewrite image_template_entry_premises_empty, image_declarations_shape.
    now constructor; [exact image_declarations_formed|constructor].
Qed.

Local Lemma image_parameter_arguments Γ G L g :
  holds (j_tm Γ G star) -> holds (j_tm Γ L star) -> holds (j_tm Γ g (maps [G] L)) ->
  holds (j_sub Γ [g;L;G] parameters).
Proof.
  intros G_typed L_typed g_typed.
  apply substitution_iff. split; [exact parameters_formed|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed).
Qed.

Theorem image_signature_formed Γ G L g :
  holds (j_tm Γ G star) -> holds (j_tm Γ L star) -> holds (j_tm Γ g (maps [G] L)) ->
  first_signature_over Σ Γ (entries (Img_sg G L g)).
Proof.
  intros G_typed L_typed g_typed.
  pose proof (substitute_complete_signature Σ registry parameters Γ [g;L;G] First _
    (image_parameter_arguments Γ G L g G_typed L_typed g_typed) image_template_signature) as signature.
  change (first_signature_over Σ Γ (entries (sub_sg (at_ [g;L;G]) image_template))) in signature.
  pose proof (image_generator_substitution (at_ [g;L;G]) (v 2) (v 1) (v 0) 0) as same.
  pose proof (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) same) as signatures.
  change (sub_sg (at_ [g;L;G]) image_template = Img_sg G L g) in signatures.
  now rewrite <- signatures.
Qed.

Local Lemma image_template_generator_premises :
  Forall holds (j_side (s_signature image_template) :: sg_ok parameters image_template).
Proof.
  pose proof image_template_signature as formed.
  apply signature_over_iff in formed. exact formed.
Qed.

Local Lemma image_template_object_typed : holds (j_tm parameters (gen image_template 0) star).
Proof.
  apply (derive Σ _ (j_side (s_signature image_template) :: sg_ok parameters image_template));
    [|exact image_template_generator_premises].
  apply r_tm. cbn [rule_tm]. unfold image_template.
  rewrite image_generators_count, image_declarations_shape. reflexivity.
Qed.

Local Lemma image_template_map_typed :
  holds (j_tm parameters (gen image_template 6) (maps [v 2] (gen image_template 0))).
Proof.
  apply (derive Σ _ (j_side (s_signature image_template) :: sg_ok parameters image_template));
    [|exact image_template_generator_premises].
  apply r_tm. cbn [rule_tm]. unfold image_template.
  rewrite image_generators_count, image_declarations_shape. reflexivity.
Qed.

Theorem image_object_typed Γ G L g :
  holds (j_tm Γ G star) -> holds (j_tm Γ L star) -> holds (j_tm Γ g (maps [G] L)) ->
  holds (j_tm Γ (Img G L g) star).
Proof.
  intros G_typed L_typed g_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _
    (image_parameter_arguments Γ G L g G_typed L_typed g_typed) image_template_object_typed) as image.
  change (holds (j_tm Γ (sub (at_ [g;L;G]) (gen (Img_sg (v 2) (v 1) (v 0)) 0)) star)) in image.
  now rewrite image_generator_substitution in image.
Qed.

Theorem image_map_typed Γ G L g :
  holds (j_tm Γ G star) -> holds (j_tm Γ L star) -> holds (j_tm Γ g (maps [G] L)) ->
  holds (j_tm Γ (gen (Img_sg G L g) 6) (maps [G] (Img G L g))).
Proof.
  intros G_typed L_typed g_typed.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _
    (image_parameter_arguments Γ G L g G_typed L_typed g_typed) image_template_map_typed) as image.
  change (holds (j_tm Γ (sub (at_ [g;L;G]) (gen (Img_sg (v 2) (v 1) (v 0)) 6))
    (maps [G] (sub (at_ [g;L;G]) (Img (v 2) (v 1) (v 0)))))) in image.
  now rewrite image_generator_substitution, image_object_substitution in image.
Qed.
End Formation.
