(* The source, target and projection in the premise of fill. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation CubesFormation FillPremiseSubstitution GapMapTyping LiftsFormation
  MerelyImageFormation NaturalNumberFormation.
Import ListNotations.

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Theorem fill_premise_formed Γ X Y a :
  holds (j_tm Γ X star) -> holds (j_tm Γ Y star) -> holds (j_tm Γ a (maps [X] Y)) ->
  holds (j_tm Γ (fill_source X Y a) star) /\
  holds (j_tm Γ (fill_target X Y a) star) /\
  holds (j_tm Γ (fill_inclusion X Y a) (maps [fill_source X Y a] (fill_target X Y a))).
Proof.
  intros X_typed Y_typed a_typed.
  pose proof (Cube_typed Σ Γ X registry X_typed) as source.
  pose proof (Cube_typed Σ Γ Y registry Y_typed) as target.
  pose proof (Cube_map_typed Σ Γ X Y a registry X_typed Y_typed a_typed) as map_typed.
  assert (numbers : holds (j_tm Γ N_ star)).
  { apply (N_typed Σ Γ registry). exact (Presupposition.term_context Σ Γ X star X_typed). }
  pose proof (lifts_object_typed Σ Γ _ _ _ registry source target map_typed) as lifted.
  pose proof (gap_map_typed Σ Γ _ _ _ registry source target map_typed) as gap.
  pose proof (times_typed Σ Γ _ _ registry source numbers) as inputs.
  split; [exact (im_object_typed Σ Γ _ _ _ registry inputs lifted gap)|].
  split; [exact lifted|exact (im_projection_typed Σ Γ _ _ _ registry inputs lifted gap)].
Qed.
End Formation.
