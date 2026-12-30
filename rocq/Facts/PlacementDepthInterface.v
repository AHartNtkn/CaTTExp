(* A production step has one smaller placement budget and a separate
   projection search with that budget. *)
From CaTTExp.Facts Require Import PlaceChecks PlacementDepth.
Import ListNotations.

Definition depth_fuel depth := 8 * depth + 1.
Definition cov_fuel t := depth_fuel (tm_depth t) + 3.
Definition fixed_fuel t := depth_fuel (tm_depth t) + 2.
Definition origin_fuel E := depth_fuel (tm_depth E) + 1.
Definition placed_fuel P := depth_fuel (sg_depth P).
Definition entries_fuel es := depth_fuel (entries_depth es).
Definition entry_fuel e := depth_fuel (entry_depth e).
Definition from_fuel t := depth_fuel (tm_depth t).
Definition term_fuel w := depth_fuel (value_depth w).
Definition family_fuel F := depth_fuel (family_depth F).
Definition slice_fuel es := entries_fuel es.

Record placement_bounds_at n : Prop := {
  bounded_cov : forall vis hid bz t,
    (bz = None -> hid = []) -> cov vis hid bz t -> cov_fuel t <= n ->
    cov_b n vis hid bz t = true;
  bounded_fixed : forall vis hid bz t,
    fixed vis hid bz t -> fixed_fuel t <= n -> fixed_b n vis hid bz t = true;
  bounded_placed : forall m vis hid bz P,
    (bz = None -> hid = []) -> placed m vis hid bz P -> placed_fuel P <= n ->
    placed_b n m vis hid bz P = true;
  bounded_entries : forall m vis hid bz es,
    (bz = None -> hid = []) -> all_entries m vis hid bz es -> entries_fuel es <= n ->
    entries_b n m vis hid bz es = true;
  bounded_entry : forall m vis hid bz es e,
    (bz = None -> hid = []) -> entry_ok m vis hid bz es e -> entry_fuel e <= n ->
    entry_b n m vis hid bz es e = true;
  bounded_from : forall vis hid bz es t,
    (bz = None -> hid = []) -> from_carrier vis hid bz es t -> from_fuel t <= n ->
    from_b n vis hid bz es t = true;
  bounded_term : forall vis hid bz w,
    (bz = None -> hid = []) -> star_term vis hid bz w -> term_fuel w <= n ->
    term_b n vis hid bz w = true;
  bounded_family : forall vis hid bz N F,
    (bz = None -> hid = []) -> family_ok vis hid bz N F -> family_fuel F <= n ->
    family_b n vis hid bz N F = true;
  bounded_slice : forall m hid Z vis es,
    (m = FirstOnly \/ m = LastOnly) -> all_entries m vis hid (Some Z) es ->
    sliced hid Z vis es -> slice_fuel es <= n -> sliced_b n hid Z vis es = true
}.

Definition matched_origin_bound :=
  forall n, placement_bounds_at n -> forall hid Z N E p,
  slice_value_origin hid Z N E p -> origin_fuel E <= n ->
  recover_slice_value_origin n (checks_at n) hid Z N E p = true.

Definition matched_slice_step :=
  forall n, placement_bounds_at n ->
  forall m hid Z vis es, (m = FirstOnly \/ m = LastOnly) ->
    all_entries m vis hid (Some Z) es -> sliced hid Z vis es ->
    slice_fuel es <= S n -> sliced_step (checks_at n) n hid Z vis es = true.
