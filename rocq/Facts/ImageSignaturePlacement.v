From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import ImageOmegaSubstitution ImageOperationSubstitution PlacesAmbientPlacement RenamingSyntax SideChecks SignaturePlacedContextSubstitution SourceSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Definition image_entries_with w :=
  let X := v 3 in let L := v 1 in let p := v 4 in
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in
  [carrier; proj L; op_ (cell To 1 (maps [H] X) a b); over (gen P 3);
   op_ (eqc (pre W (gen Q 1) (Hc H X a b (v 5)))
      (Hc W X (thenm W H X (gen Q 1) a) (thenm W H X (gen Q 1) b) (gen Q 2)));
   over w; op_ (maps [v 0] X); over (v 2)].
Local Definition image_with w := sig First 3 (image_entries_with w) [v 2;v 1;v 0].
Local Lemma image_stub_placed : first_or_last (image_with (v 1)).
Proof.
  change (side_holds (s_signature (image_with (v 1)))).
  apply side_b_sound. vm_compute. reflexivity.
Qed.

Local Definition prefix := entries (sig First 3 (firstn 5 (image_entries_with (v 0))) [v 2;v 1;v 0]).
Local Definition image_witness w := sub (up_sub 5 (at_ [v 0;v 1;v 2])) (lower 8 w).
Local Definition image_last_field := field (maps [v 8] (v 5)) [None].

Local Lemma image_with_entries w :
  entries (image_with w) = [over (v 7); image_last_field; over (image_witness w)] ++ prefix.
Proof. reflexivity. Qed.

Local Lemma placed_entries m vis hid bz P :
  placed m vis hid bz P -> all_entries m vis hid bz (entries P).
Proof. destruct 1; assumption. Qed.

Local Lemma image_prefix_placed : all_entries FirstOnly [] [] None prefix.
Proof.
  pose proof image_stub_placed as stub_placement.
  change (placed FirstOnly [] [] None (image_with (v 1))) in stub_placement.
  pose proof (placed_entries _ _ _ _ _ stub_placement) as checked.
  rewrite image_with_entries in checked.
  exact (SignaturePlacedContextSubstitution.all_entries_suffix _ _ _ _ [over (v 7); image_last_field; over (image_witness (v 1))] _ checked).
Qed.

Local Lemma image_with_placed w : over_ctx 1 (image_witness w) -> first_or_last (image_with w).
Proof.
  intros earlier.
  change (placed FirstOnly [] [] None (image_with w)).
  apply placed_sg; rewrite image_with_entries.
  - apply more_entries.
    + apply more_entries.
      * apply more_entries; [exact image_prefix_placed|].
        apply ok_over; [discriminate|discriminate|exact earlier].
      * apply ok_field.
        -- repeat split.
        -- exact I.
        -- constructor; [exists (v 2); reflexivity|constructor].
        -- apply between_first.
           ++ reflexivity.
           ++ constructor; [apply cov_fixed, fixed_over; exists (v 2); reflexivity|constructor].
           ++ exact (carrier_at_prefix (firstn 5 (over (image_witness w) :: prefix)) []).
        -- intros impossible. exfalso. apply impossible. reflexivity.
    + apply ok_over; [discriminate|discriminate|exists (v 6); reflexivity].
  - repeat constructor.
  - repeat split.
Qed.

Theorem image_signature_placed G L g : first_or_last (Img_sg G L g).
Proof.
  assert (generic : first_or_last (Img_sg (v 2) (v 1) (v 0))).
  { apply (image_with_placed (full_omega (v 3) (v 1) (v 4) (v 5) (v 6))).
    unfold image_witness, lower. rewrite ren_tm_as_sub, !full_omega_substitution.
    exists (full_omega (v 3) (v 5) (v 2) (v 1) (v 0)).
    now rewrite wk_as_sub, full_omega_substitution. }
  pose proof (first_or_last_ambient_substitution (at_ [g;L;G]) _ generic) as stub_placement.
  pose proof (image_generator_substitution (at_ [g;L;G]) (v 2) (v 1) (v 0) 0) as image.
  change (gen (sub_sg (at_ [g;L;G]) (Img_sg (v 2) (v 1) (v 0))) 0 = gen (Img_sg G L g) 0) in image.
  pose proof (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) image) as signatures.
  now rewrite signatures in stub_placement.
Qed.
