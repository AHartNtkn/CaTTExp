(* Conditional ambient renaming for checked derivations. The naturality row
   protects its morphism telescope. Standalone side judgments retain their
   original judgment, as specified by [renaming_preserves_at]. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import RenamingInduction RenamingInductionRows
  RenamingSignatureContractions RenamingSignatureRows SignatureSourceSubstitution
  PlacesAmbientPlacement.

Theorem derivable_renaming_aligned Σ :
  definitions_ok Σ -> aligned_slice_ambient_transport ->
  forall J, derivable Σ J -> renaming_preserves_at Σ J.
Proof.
  intros checked slices. apply derivable_renaming_induction; [exact checked|].
  constructor.
  - intros Ω P s C p e A ps. now apply rename_lift_con_aligned.
  - intros Ω P s C p e A ps. now apply rename_morphism_con_aligned.
  - intros Ω P s C p A ps. now apply rename_lift_conb_aligned.
  - intros Ω P s C p A ps. now apply rename_morphism_conb_aligned.
  - intros Ω P i A ps. now apply rename_generator_aligned.
  - intros Ω P s i A ps. now apply rename_lift_aligned.
  - intros Ω P C fs. now apply rename_natural_aligned.
Qed.
