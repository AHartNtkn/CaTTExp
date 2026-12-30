(* The joint placement bound supplies precisely the recursive calls of a slice. *)
From CaTTExp.Facts Require Import PlaceChecks PlacementDepth PlacementDepthInterface
  SliceDemandComplete SliceProjectionSelection SliceStepComplete.

Theorem matched_origin_bound_holds : matched_origin_bound.
Proof.
  intros n checked hid Z N E p origin enough.
  unfold origin_fuel, depth_fuel in enough.
  apply (recover_slice_value_origin_depth hid Z N E p origin (checks_at n) n); [lia|].
  intros Y P depth placed.
  apply (bounded_term n checked [] hid (Some Z) (structure Y P));
    [discriminate|exact placed|unfold term_fuel, depth_fuel; lia].
Qed.

Local Lemma all_entries_suffix m vis hid bz past prefix :
  all_entries m vis hid bz (past ++ prefix) -> all_entries m vis hid bz prefix.
Proof.
  induction past as [|e past IH]; cbn [app]; [trivial|].
  intro placed. apply IH. now inversion placed.
Qed.

Local Lemma mode_of_direction P : mode_of P = FirstOnly \/ mode_of P = LastOnly.
Proof. unfold mode_of. destruct (dir_of P); auto. Qed.

Local Lemma demand_below_slice n hid Z vis es S_ p :
  placement_bounds_at n -> slice_fuel es <= S n ->
  tm_depth S_ < entries_depth es -> lies_over hid Z vis S_ p ->
  recursive_demanded_projection n (checks_at n) hid Z vis S_ p = true.
Proof.
  intros checked enough depth projected.
  unfold slice_fuel, entries_fuel, depth_fuel in enough.
  apply (recursive_demanded_projection_depth hid Z vis S_ p projected (checks_at n) n); [lia| |].
  - intros Y P size placed.
    apply (bounded_term n checked [] hid (Some Z) (structure Y P));
      [discriminate|exact placed|unfold term_fuel, depth_fuel; lia].
  - intros P size core placed sliced. split.
    + apply (bounded_placed n checked _ vis hid (Some Z) P);
        [discriminate|exact placed|unfold placed_fuel, depth_fuel; lia].
    + assert (entries_ok : all_entries (mode_of P) vis hid (Some Z) (entries P)) by now inversion placed.
      apply (bounded_slice n checked (mode_of P)); [apply mode_of_direction|exact entries_ok|exact sliced|].
      unfold slice_fuel, entries_fuel, depth_fuel.
      rewrite sg_entries_depth in size. lia.
Qed.

Theorem matched_slice_step_holds : matched_slice_step.
Proof.
  intros n checked m hid Z vis es direction entries sliced enough.
  apply sliced_step_from_local_checks with (m := m); [exact direction|exact entries|exact sliced| | | | |].
  - intros past prefix shape nonempty prefix_slice.
    assert (placed : all_entries m vis hid (Some Z) prefix).
    { rewrite shape in entries. exact (all_entries_suffix _ _ _ _ past prefix entries). }
    apply (bounded_slice n checked m); [exact direction|exact placed|exact prefix_slice|].
    pose proof (slice_tail_depth past prefix nonempty) as smaller.
    rewrite <- shape in smaller.
    unfold slice_fuel, entries_fuel, depth_fuel in enough |- *. lia.
  - intros k F G r bs prefix shape term.
    assert (member : In (star_cell k F G r bs) es) by (rewrite shape; now left).
    pose proof (entries_depth_member _ _ member) as smaller.
    cbn [entry_depth] in smaller.
    apply (bounded_term n checked (prefix ++ vis) hid (Some Z) F);
      [discriminate|exact term|].
    unfold term_fuel, slice_fuel, entries_fuel, depth_fuel in *. lia.
  - intros comparison A r prefix S_ p shape endpoint projection.
    assert (member : In (field A r) es) by (rewrite shape; now right; left).
    pose proof (field_endpoint_depth A r S_ endpoint).
    pose proof (entries_depth_member _ _ member).
    eapply demand_below_slice; [exact checked|exact enough|lia|exact projection].
  - intros A r prefix S_ shape source_member.
    assert (member : In (field A r) es) by (rewrite shape; now left).
    pose proof (field_endpoint_depth A r S_ (or_introl source_member)).
    pose proof (entries_depth_member _ _ member).
    apply carrier_source_demands_from_smaller. intros N p smaller projected.
    eapply demand_below_slice; [exact checked|exact enough|lia|exact projected].
  - intros k F G r bs prefix shape.
    assert (member : In (star_cell k F G r bs) es) by (rewrite shape; now left).
    pose proof (entries_depth_member _ _ member) as smaller.
    pose proof (value_source_depth F) as source.
    cbn [entry_depth] in smaller.
    apply carrier_source_demands_from_smaller. intros N p depth projected.
    eapply demand_below_slice; [exact checked|exact enough|lia|exact projected].
Qed.
