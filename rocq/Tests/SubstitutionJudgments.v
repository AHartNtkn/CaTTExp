(* A complete substitution replaces the ambient object by a closed generator.
   Neither the equality contraction nor its point has a motive premise. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations PlacesAmbientPlacement.
From CaTTExp.Facts Require Import TypedRenaming.
From CaTTExp.Tests Require Import StandaloneJudgments.
Import ListNotations.

Local Definition generated_object := gen (Sg First [carrier]) 0.

Local Lemma generated_in_formed_context Γ :
  derivable [] (j_ctx Γ) -> derivable [] (j_tm Γ generated_object star).
Proof.
  intros formed. eapply derive; [apply r_tm; reflexivity|].
  constructor.
  - eapply derive; [apply r_side, StandaloneJudgments.placed_carrier|constructor].
  - constructor; [now apply StandaloneJudgments.object_context|constructor].
Qed.

Local Lemma generated_object_typed : derivable [] (j_tm [star] generated_object star).
Proof.
  apply generated_in_formed_context, StandaloneJudgments.object_context, StandaloneJudgments.empty_context.
Qed.

Local Lemma generated_argument : derivable [] (j_sub [star] [generated_object] [star]).
Proof.
  eapply derive; [apply r_sub|]. constructor.
  - apply StandaloneJudgments.object_context, StandaloneJudgments.empty_context.
  - constructor; [|constructor].
    eapply derive; [apply r_args_ext|]. constructor.
    + eapply derive; [apply r_args_empty|]. constructor; [|constructor].
      apply StandaloneJudgments.object_context, StandaloneJudgments.empty_context.
    + constructor; [exact generated_object_typed|constructor].
Qed.

Example substitution_changes_standalone_equality_point (slices : aligned_slice_ambient_transport) :
  telescope_contracts [] [star] (ePt true 0 star generated_object)
    [cell Eq 0 star generated_object (var 0); star] [refl (view star) generated_object; generated_object].
Proof.
  exact (substitute_complete_telescope [] no_definitions slices
    [star] [star] [generated_object] _ _ _ generated_argument equality_contraction_source).
Qed.

Example substitution_changes_last_lift_structure (slices : aligned_slice_ambient_transport) :
  telescope_contracts [] [star] (eLift (Sg Last [carrier]) [generated_object])
    [maps [generated_object] (gen (Sg Last [carrier]) 0)]
    [lft (Sg Last [carrier]) [generated_object] 0].
Proof.
  exact (substitute_complete_telescope [] no_definitions slices
    [star] [star] [generated_object] _ _ _ generated_argument last_lift_contraction).
Qed.

Example substitution_changes_standalone_morphism_point (slices : aligned_slice_ambient_transport) :
  telescope_contracts [] [star] (eMor (Sg First [carrier]) [generated_object])
    [maps [generated_object] (var 0); star] [id_ob generated_object; generated_object].
Proof.
  exact (substitute_complete_telescope [] no_definitions slices
    [star] [star] [generated_object] _ _ _ generated_argument morphism_contraction_at_identity).
Qed.

(* The ambient map is typed at the point. Its motive mentions the target
   carrier, whose variable must stay bound during substitution. *)
Local Definition morphism_signature := Sg First [carrier].
Local Definition source_context := [maps [var 0] (var 0); star].
Local Definition target_context := [maps [generated_object] generated_object].
Local Definition morphism := eMor morphism_signature [var 1].
Local Definition display := [maps [var 2] (var 0); star].
Local Definition motive := maps [var 3] (var 1).
Local Definition at_source := [id_ob (var 1); var 1].
Local Definition at_target := [id_ob generated_object; generated_object].
Local Definition target_morphism := eMor morphism_signature [generated_object].
Local Definition target_motive := maps [generated_object] (var 1).

Local Lemma formed_maps Γ X Z :
  derivable [] (j_ctx Γ) ->
  derivable [] (j_tm Γ X star) -> derivable [] (j_tm Γ Z star) ->
  derivable [] (j_ty Γ (maps [X] Z)).
Proof.
  intros formed input output. eapply derive; [apply r_maps|now repeat constructor].
Qed.

Local Lemma extend_context Γ A :
  derivable [] (j_ty Γ A) -> derivable [] (j_ctx (A :: Γ)).
Proof. intros formed. eapply derive; [apply r_ext|now constructor]. Qed.

Local Lemma source_formed : derivable [] (j_ctx source_context).
Proof.
  apply extend_context, formed_maps.
  - apply StandaloneJudgments.object_context, StandaloneJudgments.empty_context.
  - exact StandaloneJudgments.object_variable.
  - exact StandaloneJudgments.object_variable.
Qed.

Local Lemma target_formed : derivable [] (j_ctx target_context).
Proof.
  apply extend_context, formed_maps.
  - exact StandaloneJudgments.empty_context.
  - apply generated_in_formed_context, StandaloneJudgments.empty_context.
  - apply generated_in_formed_context, StandaloneJudgments.empty_context.
Qed.

Local Lemma morphism_motive_typed : derivable [] (j_ty (display ++ source_context) motive).
Proof.
  assert (base : derivable [] (j_ctx (star :: source_context))).
  { apply StandaloneJudgments.object_context, source_formed. }
  assert (context : derivable [] (j_ctx (display ++ source_context))).
  { apply extend_context, formed_maps.
    - exact base.
    - exact (variable_derivable [] (star :: source_context) 2 star base eq_refl).
    - exact (variable_derivable [] (star :: source_context) 0 star base eq_refl). }
  apply formed_maps; [exact context| |].
  - exact (variable_derivable [] (display ++ source_context) 3 star context eq_refl).
  - exact (variable_derivable [] (display ++ source_context) 1 star context eq_refl).
Qed.

Local Lemma morphism_motive_natural :
  derivable [] (j_natural (display ++ source_context) morphism_signature motive).
Proof.
  eapply derive; [eapply r_natural with (fs := [])|constructor].
  apply natural_maps.
  - exact I.
  - constructor; [exists (var 1); reflexivity|constructor].
  - apply cov_carrier. unfold is_place. discriminate.
Qed.

Local Lemma original_morphism_beta :
  derivable [] (j_tm source_context (conb morphism motive (var 0))
    (eqT (maps [var 1] (var 1)) (con morphism motive (var 0) at_source) (var 0))).
Proof.
  eapply derive; [apply r_tm; reflexivity|].
  constructor.
  - eapply derive; [apply r_side|constructor].
    change (any_signature morphism_signature). split; [|constructor].
    constructor; [constructor|apply ok_carrier; exact I].
  - constructor; [apply StandaloneJudgments.object_context, source_formed|].
    constructor; [exact (variable_derivable [] source_context 1 star source_formed eq_refl)|].
    constructor; [exact source_formed|].
    constructor; [exact morphism_motive_typed|].
    constructor; [exact morphism_motive_natural|].
    constructor; [|constructor].
    exact (variable_derivable [] source_context 0 (maps [var 0] (var 0)) source_formed eq_refl).
Qed.

Local Lemma substitute_ambient_object :
  derivable [] (j_sub target_context [var 0; generated_object] source_context).
Proof.
  eapply derive; [apply r_sub|]. constructor; [exact source_formed|constructor; [|constructor]].
  eapply derive; [apply r_args_ext|]. constructor.
  - eapply derive; [apply r_args_ext|]. constructor.
    + eapply derive; [apply r_args_empty|constructor; [exact target_formed|constructor]].
    + constructor; [exact (generated_in_formed_context target_context target_formed)|constructor].
  - constructor; [|constructor].
    exact (variable_derivable [] target_context 0 (maps [generated_object] generated_object)
      target_formed eq_refl).
Qed.

Example substitution_transports_morphism_beta_guard (slices : aligned_slice_ambient_transport) :
  derivable [] (j_tm target_context (conb target_morphism target_motive (var 0))
    (eqT (maps [generated_object] generated_object)
      (con target_morphism target_motive (var 0) at_target) (var 0))).
Proof.
  exact (substitute_complete_term [] no_definitions slices _ _ _
    _ _ substitute_ambient_object original_morphism_beta).
Qed.
