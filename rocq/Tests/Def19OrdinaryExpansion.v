(* Check the general constructor shape, FirstOnly placement and closure in all four orientations. *)
From Stdlib Require Import Bool List PeanoNat.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FullStarDeclarations FullStarFillerPlacement.
Import ListNotations.

Local Definition prefix v s := [el v s;carrier].

Local Definition expansion_width v s :=
  match full_star_chosen_entries (prefix v s) fib_size with
  | Some (over_cell _ _ [] _ :: field (cell Eq ge (cell To gr _ _ _) _ _) [_] ::
          over_cell _ _ [] _ :: field (cell To gd _ _ _) [_] :: el _ _ :: carrier :: []) =>
      andb (Nat.eqb ge (gap_at s)) (andb (Nat.eqb gr (gap_at s)) (Nat.eqb gd (gap_at s)))
  | _ => false
  end.

Example general_full_star_declaration_shape v s : expansion_width v s = true.
Proof. now destruct v, s. Qed.

Example general_full_star_first_placement v s :
  match full_star_chosen_entries (prefix v s) fib_size with
  | Some filled => all_entries FirstOnly [] [] None filled /\ closed filled
  | None => False
  end.
Proof.
  assert (placed_prefix : all_entries FirstOnly [] [] None (prefix v s)).
  { apply more_entries.
    - apply more_entries; [constructor|apply ok_carrier; exact I].
    - apply ok_el; [discriminate|exact I]. }
  set (F := Fam v s (vs 0 fib_size)).
  assert (lookup : el_of (prefix v s) fib_size = Some F) by reflexivity.
  destruct (full_star_chosen_entries_present (prefix v s) fib_size F lookup) as [filled selected].
  rewrite selected.
  exact (full_star_chosen_entries_placed FirstOnly (prefix v s) fib_size v s (vs 0 fib_size) filled
    ltac:(discriminate) placed_prefix I lookup eq_refl eq_refl selected).
Qed.
