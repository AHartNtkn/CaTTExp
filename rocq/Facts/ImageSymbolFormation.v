(* Thm 6(6). Formation of the image result types and their applications. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoreFormation
  ContractionReflexivityTyping EqualityTelescopeFormation ImageArityFormation
  ImageGeneratorFormation ImageOperationSubstitution ObjectArrowTyping ProductProjectionTyping RenamingSyntax
  ResidualFormation RuleResultScope TypedSubstitutionLaws.
Import ListNotations.

Local Abbreviation v := var.

Local Lemma image_first_result_shape :
  snd (kernel_symbol 4) = fst (img_type (v 4) (v 3) (v 2) (op 4 (ids 5))).
Proof.
  change (lower_ty 5 (fst (img_type (v 0) (v 1) (v 2) (op 4 [v 4;v 3;v 2;v 1;v 0]))) =
    fst (img_type (v 4) (v 3) (v 2) (op 4 (ids 5)))).
  unfold lower_ty. now rewrite ren_ty_as_sub, image_type_first_substitution.
Qed.

Local Lemma image_second_result_shape :
  snd (kernel_symbol 5) = snd (img_type (v 4) (v 3) (v 2) (op 4 (ids 5))).
Proof.
  change (lower_ty 5 (snd (img_type (v 0) (v 1) (v 2) (op 4 [v 4;v 3;v 2;v 1;v 0]))) =
    snd (img_type (v 4) (v 3) (v 2) (op 4 (ids 5)))).
  unfold lower_ty. now rewrite ren_ty_as_sub, image_type_second_substitution.
Qed.

Section Formation.
Context (Σ : list opaque) (checked : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Definition img_input_context := fst (kernel_symbol 4).
Local Definition img_input_map := thenm (v 3) (core (v 4)) (v 4) (v 2) (incl (v 4)).
Local Definition img_output_object := Img (v 3) (v 4) img_input_map.

Local Lemma image_input_map_typed : holds (j_tm img_input_context img_input_map (maps [v 3] (v 4))).
Proof.
  destruct (image_parameters_typed Σ checked) as (L_typed & G_typed & g_typed).
  unfold img_input_map. apply thenm_typed.
  - exact G_typed.
  - exact (core_typed Σ checked _ _ L_typed).
  - exact L_typed.
  - exact g_typed.
  - exact (incl_typed Σ checked _ _ L_typed).
Qed.

Local Lemma image_output_object_typed : holds (j_tm img_input_context img_output_object star).
Proof.
  destruct (image_parameters_typed Σ checked) as (L_typed & G_typed & _).
  exact (image_object_typed Σ checked _ _ _ _ G_typed L_typed image_input_map_typed).
Qed.

Local Lemma image_first_result_formed : holds (j_ty img_input_context (snd (kernel_symbol 4))).
Proof.
  destruct (image_parameters_typed Σ checked) as (_ & G_typed & _).
  rewrite image_first_result_shape.
  change (holds (j_ty img_input_context (Inv1 (core (v 3)) (core img_output_object)))).
  apply equality_type_formation_at_last_gap.
  - eapply derive; [apply r_star|now constructor; [exact (image_arity_formed Σ checked)|constructor]].
  - exact (core_typed Σ checked _ _ G_typed).
  - exact (core_typed Σ checked _ _ image_output_object_typed).
Qed.

Theorem image_first_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 4))) /\ holds (j_ty (fst (kernel_symbol 4)) (snd (kernel_symbol 4))).
Proof. split; [exact (image_arity_formed Σ checked)|exact image_first_result_formed]. Qed.

Local Lemma image_inverse_typed :
  holds (j_tm img_input_context (op 4 (ids 5)) (Inv1 (core (v 3)) (core img_output_object))).
Proof.
  pose proof (typed_substitution_identity Σ checked _ (image_arity_formed Σ checked)) as identity.
  change (holds (j_sub img_input_context (ids 5) img_input_context)) in identity.
  pose proof (typed_ty_identity Σ checked _ _ image_first_result_formed) as instance.
  change ((snd (kernel_symbol 4))[^ ids 5] = snd (kernel_symbol 4)) in instance.
  assert (application : holds (j_tm img_input_context (op 4 (ids 5)) ((snd (kernel_symbol 4))[^ ids 5]))).
  { apply (derive Σ _ [j_sub img_input_context (ids 5) img_input_context]).
    - apply r_tm. cbn [rule_tm]. rewrite symbol_check_equation. reflexivity.
    - now constructor. }
  rewrite instance, image_first_result_shape in application.
  exact application.
Qed.

Local Lemma image_second_result_formed : holds (j_ty img_input_context (snd (kernel_symbol 5))).
Proof.
  rewrite image_second_result_shape.
  set (G := v 3). set (L := v 4).
  set (P := Img_sg G L img_input_map). set (I := img_output_object).
  change (holds (j_ty img_input_context
    (Inv2 (core G) (core I) (core_map G I (gen P 6)) (op 4 (ids 5))))).
  destruct (image_parameters_typed Σ checked) as (L_typed & G_typed & _).
  pose proof (image_map_typed Σ checked _ _ _ _ G_typed L_typed image_input_map_typed) as map_typed.
  pose proof (core_typed Σ checked _ _ G_typed) as source.
  pose proof (core_typed Σ checked _ _ image_output_object_typed) as target.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact (image_arity_formed Σ checked)|].
    split; [exact target|now constructor].
  - exact (object_arrow_typed Σ _ _ _ _ source target image_inverse_typed).
  - exact (core_map_typed Σ _ _ _ _ checked G_typed image_output_object_typed map_typed).
Qed.

Theorem image_second_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 5))) /\ holds (j_ty (fst (kernel_symbol 5)) (snd (kernel_symbol 5))).
Proof.
  rewrite <- image_symbol_arities_agree. split.
  - exact (image_arity_formed Σ checked).
  - exact image_second_result_formed.
Qed.

Theorem image_symbols_formation h :
  4 <= h < 6 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  intros range. assert (which : h = 4 \/ h = 5) by lia.
  destruct which as [-> | ->]; [exact image_first_symbol_formation|exact image_second_symbol_formation].
Qed.

Theorem image_rule_formation Γ h s A ps :
  4 <= h < 6 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  intros range row premises. cbn [rule_tm] in row.
  assert (builtin : (h <? symbol_count) = true) by (apply Nat.ltb_lt; unfold symbol_count; lia).
  rewrite symbol_check_equation, builtin in row.
  pose proof (Logic.proj2 (image_symbols_formation h range)) as formed.
  destruct (kernel_symbol h) as [D B]. cbn [fst snd] in formed.
  injection row as <- <-.
  exact (substitute_complete_type Σ checked D Γ s B (Forall_inv premises) formed).
Qed.
End Formation.
