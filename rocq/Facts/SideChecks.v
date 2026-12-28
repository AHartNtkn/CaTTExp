(* The side-condition tests for the kernel rule table. *)
From CaTTExp.Facts Require Import Equality PlaceChecks PlacesSound.
Import ListNotations.

Local Lemma directed_b_sound A : directed_b A = true -> directed A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [directed_b directed]; try exact (fun _ => I).
  rewrite andb_true_iff, eqk_eq. intros [kind checked]. split; [exact kind|now apply IH].
Qed.

Lemma cut_entry_b_sound e : cut_entry_b e = true -> cut_entry e.
Proof.
  destruct e; try solve [apply full_entry_b_sound];
    destruct n as [|[|n]]; try solve [apply full_entry_b_sound]; exact (fun _ => I).
Qed.

Theorem side_b_sound
    (coherent_test_sound : forall Θ A, coherent_b depth Θ A = true -> coherent Θ A) s :
  side_b s = true -> side_holds s.
Proof.
  destruct s as [k g A|Θ A|A|A|P|P]; cbn [side_b side_holds].
  - rewrite andb_true_iff, orb_true_iff. intros [direction gap]. split.
    + intros ->. destruct direction as [impossible|checked]; [discriminate|].
      now apply directed_b_sound.
    + destruct A as [|Xs Z|k' g' A t u].
      * now rewrite andb_true_iff, eqk_eq, Nat.eqb_eq in gap.
      * now apply Nat.leb_le.
      * now apply Nat.eqb_eq.
  - apply coherent_test_sound.
  - destruct A; discriminate.
  - apply of_maps_b_sound.
  - exact (check_placed_sound _ (checks_at_sound depth) (dir_mode P) [] [] None P).
  - rewrite andb_true_iff. intros [checked complete]. split.
    + exact (check_entries_sound _ (checks_at_sound depth) AnySignature [] [] None (entries P) checked).
    + destruct (entries P) as [|e es]; [exact I|].
      apply andb_true_iff in complete as [cut full].
      split; [now apply cut_entry_b_sound|].
      exact (forallb_sound full_entry_b full_entry full_entry_b_sound es full).
Qed.
