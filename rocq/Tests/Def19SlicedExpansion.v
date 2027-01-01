(* Check the sliced constructor's explicit Core and El rows in every orientation. *)
From Stdlib Require Import Bool List PeanoNat.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FullStarCoreBoundaries FullStarCoreDeclarations FullStarCoreFillerDeclarationPlacement.
Import ListNotations.

Local Definition prefix v s :=
  [el v s; proj (core_at [carrier] top); carrier].

Local Definition expansion_width v s :=
  match full_star_core_chosen_entries (prefix v s) (S fib_size) with
  | Some (over_cell _ _ [] _ :: over _ ::
          field (cell Eq ge (cell To gr _ _ _) _ _) [_] ::
          over_cell _ _ [] _ :: over _ :: field (cell To gd _ _ _) [_] ::
          el _ _ :: proj _ :: carrier :: []) =>
      andb (Nat.eqb ge (gap_at s)) (andb (Nat.eqb gr (gap_at s)) (Nat.eqb gd (gap_at s)))
  | _ => false
  end.

Example sliced_full_star_declaration_shape v s : expansion_width v s = true.
Proof. now destruct v, s. Qed.

Example sliced_full_star_first_placement v s :
  match full_star_core_chosen_entries (prefix v s) (S fib_size) with
  | Some filled => all_entries FirstOnly [] [] (Some top) filled /\ sliced [] top [] filled /\ closed filled
  | None => False
  end.
Proof.
  set (es := prefix v s).
  set (i := S fib_size).
  set (C := core_at es top).
  set (p := var fib_size).
  set (G := vs 0 fib_size).
  assert (placed : all_entries FirstOnly [] [] (Some top) es).
  { unfold es, prefix. apply more_entries.
    - apply more_entries.
      + apply more_entries; [constructor|apply ok_carrier; exact I].
      + apply ok_proj; [discriminate|apply fixed_core].
    - apply ok_el; discriminate. }
  assert (slice : sliced [] top [] es).
  { apply sliced_star; [exact I|]. apply sliced_carrier; [constructor|now left]. }
  assert (carrier : carrier_at es i) by exact (carrier_at_prefix [el v s;proj (core_at [carrier] top)] []).
  assert (projection : proj_of es i = Some (p,C)) by (destruct v; vm_compute; reflexivity).
  assert (lookup : el_of es i = Some (Fam v s G)) by (destruct v; vm_compute; reflexivity).
  assert (present : exists chosen, full_star_core_chosen_arrow es i = Some chosen).
  { unfold full_star_core_chosen_arrow. rewrite projection, lookup.
    lazymatch goal with
    | |- context [full_star_core_classifier_value ?H ?X ?F] =>
      destruct (full_star_core_classifier_value H X F)
    end. eexists; reflexivity. }
  destruct present as [chosen selected].
  unfold full_star_core_chosen_entries. rewrite projection, lookup, selected.
  exact (full_star_core_filler_placed es [] top i p C v s G chosen
    placed I slice carrier projection lookup selected).
Qed.
