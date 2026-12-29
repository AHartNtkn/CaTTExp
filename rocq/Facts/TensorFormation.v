(* Formation, generators, and the carrier lift of the tensor signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping JudgmentPresentations
  Presupposition RenamingSound ResidualFormation SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma tensor_signature_shape A B :
  tensor_sg A B = Sg First [field (maps [wk 1 A; wk 1 B] (var 0)) [None; None]; carrier].
Proof. reflexivity. Qed.

Local Lemma tensor_signature_placed A B : first_or_last (tensor_sg A B).
Proof.
  rewrite tensor_signature_shape. apply ordinary_signature, placed_sg.
  - constructor; [repeat constructor|]. apply ok_field.
    + exact I.
    + exact I.
    + change (Forall2 (recorded [carrier]) [wk 1 A; wk 1 B] [None; None]).
      constructor; [now exists A|]. constructor; [now exists B|constructor].
    + apply (between_first FirstOnly [] [] None [carrier] [wk 1 A; wk 1 B] 0 eq_refl).
      * constructor; [apply cov_fixed, fixed_over; now exists A|].
        constructor; [apply cov_fixed, fixed_over; now exists B|constructor].
      * exact (carrier_at_prefix [] []).
    + intros impossible. exact (False_rect _ (impossible eq_refl)).
  - repeat constructor.
  - now split.
Qed.

Theorem tensor_signature_formed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  first_signature_over Σ Γ (entries (tensor_sg A B)).
Proof.
  intros registry left_typed right_typed. constructor.
  - pose proof (tensor_signature_placed A B) as placed.
    now rewrite tensor_signature_shape in placed |- *.
  - change (Forall (derivable Σ) [j_ctx (maps [wk 1 A; wk 1 B] (var 0) :: star :: Γ)]).
    assert (formed : derivable Σ (j_ctx (star :: Γ))).
    { apply reflexivity_context_extend. eapply derive; [apply r_star|].
      constructor; [exact (term_context Σ Γ A star left_typed)|constructor]. }
    constructor; [|constructor]. apply reflexivity_context_extend, maps_formation_iff.
    split; [exact formed|]. split.
    + exact (variable_derivable Σ (star :: Γ) 0 star formed eq_refl).
    + constructor; [|constructor; [|constructor]].
      * exact (weaken_typed_term_aligned Σ Γ [star] A star registry formed left_typed).
      * exact (weaken_typed_term_aligned Σ Γ [star] B star registry formed right_typed).
Qed.

Theorem tensor_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (tensor A B) star).
Proof.
  intros registry left_typed right_typed.
  pose proof (tensor_signature_formed Σ Γ A B registry left_typed right_typed) as signature.
  apply signature_over_iff in signature.
  eapply derive; [apply r_tm; reflexivity|]. now rewrite tensor_signature_shape in signature |- *.
Qed.

Theorem tensor_generator_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (gen (tensor_sg A B) 1) (maps [A; B] (tensor A B))).
Proof.
  intros registry left_typed right_typed.
  pose proof (tensor_signature_formed Σ Γ A B registry left_typed right_typed) as signature.
  pose proof (generated_structure_typed Σ Γ First _ signature) as generators.
  change (derivable Σ (j_args Γ [gen (tensor_sg A B) 1; tensor A B]
    [maps [wk 1 A; wk 1 B] (var 0); star])) in generators.
  apply arguments_ext_iff in generators as [_ generator].
  change (derivable Σ (j_tm Γ (gen (tensor_sg A B) 1)
    (maps [(wk 1 A)[! [tensor A B]]; (wk 1 B)[! [tensor A B]]] (tensor A B)))) in generator.
  now rewrite !drop_object_weaken in generator.
Qed.

Theorem tensor_lift_typed Σ Γ A B C m :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ m (maps [A; B] C)) ->
  derivable Σ (j_tm Γ (lft (tensor_sg A B) [m; C] 0) (maps [tensor A B] C)).
Proof.
  intros registry left_typed right_typed target_typed map_typed.
  pose proof (tensor_signature_formed Σ Γ A B registry left_typed right_typed) as signature.
  apply signature_over_iff in signature. eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable Σ) ((j_side (s_signature (tensor_sg A B)) ::
    sg_ok Γ (tensor_sg A B)) ++ [j_args Γ [m; C] [maps [wk 1 A; wk 1 B] (var 0); star]])).
  apply Forall_app. split; [now rewrite tensor_signature_shape in signature |- *|].
  constructor; [|constructor]. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [|exact target_typed].
    apply arguments_empty_iff. exact (term_context Σ Γ C star target_typed).
  - change (derivable Σ (j_tm Γ m (maps [(wk 1 A)[! [C]]; (wk 1 B)[! [C]]] C))).
    now rewrite !drop_object_weaken.
Qed.
