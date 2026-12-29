(* Each positive fuel uses the sound check suite at the preceding fuel. *)
From CaTTExp.Facts Require Import PlaceChecks EntryChecks PullbackWitnesses SliceChecks.

Theorem checks_at_sound fuel : signature_checks_sound (checks_at fuel).
Proof.
  induction fuel as [|fuel previous].
  - constructor; discriminate.
  - constructor.
    + exact (cov_step_sound _ previous).
    + exact (fixed_step_sound _ fuel previous).
    + exact (placed_step_sound _ previous).
    + exact (entries_step_sound _ previous).
    + exact (entry_step_sound _ previous).
    + exact (from_step_sound _ fuel previous).
    + exact (term_step_sound _ previous).
    + exact (family_step_sound _ previous).
    + exact (lies_step_sound _ previous).
    + exact (sliced_step_sound _ previous fuel).
Qed.

Theorem term_places_sound fuel vis hid bz w :
  term_b fuel vis hid bz w = true -> star_term vis hid bz w.
Proof. exact (check_term_sound _ (checks_at_sound fuel) vis hid bz w). Qed.

Theorem covariant_places_sound fuel vis hid bz t :
  cov_b fuel vis hid bz t = true -> cov vis hid bz t.
Proof. exact (check_cov_sound _ (checks_at_sound fuel) vis hid bz t). Qed.
