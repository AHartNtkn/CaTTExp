(* Placement of a projected cell with a Core comparison followed by its El comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ElFamilyVariableTyping FullStarCoreBoundaries FullStarCoreChosenArrowPlacement FullStarCoreChosenArrowTyping FullStarCoreChosenArrowVariables FullStarCoreDeclarations FullStarCoreFillerComparison FullStarCoreFillerPlacement FullStarCoreProduct FullStarFillerComparison RelativePlaceLookup FullStarSourceRecords RelativeElAtCut SourceMap.
Import ListNotations.

Local Lemma core_filler_source_data hid Z es i p v s G :
  sliced hid Z [] es -> carrier_at es i ->
  proj_of es i = Some (p,core_at es Z) -> el_of es i = Some (Fam v s G) ->
  let Q := gen (full_star_core_fillers (core_at es Z) (var i) p v s G) in
  cov es hid (Some Z) (Q 0) /\ lies_over hid Z es (Q 0) (Q 1) /\ lies_over hid Z es (var i) p.
Proof.
  intros sliced_es bound projection family Q.
  assert (projection_index : p = var (i-1)).
  { assert (p_lookup : proj_of (es ++ []) i = Some (p,core_at es Z)) by now rewrite app_nil_r.
    assert (el_lookup : el_of (es ++ []) i = Some (Fam v s G)) by now rewrite app_nil_r.
    exact (Logic.proj1 (projected_el_core_projection hid Z [] es i (Fam v s G) p
      (core_at es Z) sliced_es p_lookup el_lookup bound)). }
  pose proof (Logic.proj2 (is_carrier_iff es i) bound) as located.
  pose proof (sliced_carrier_declaration hid Z [] es sliced_es i located) as declaration.
  rewrite app_nil_r in declaration.
  destruct declaration as (j & B & position & slot & projected_type).
  assert (p_position : p = var j) by (rewrite projection_index; f_equal; lia).
  subst p.
  split.
  - now apply FullStarCoreFillerPlacement.full_star_core_fillers_covariant.
  - split.
    + unfold Q. rewrite p_position. apply (full_star_core_fillers_lies_over hid Z es i j v s G);
        [lia | exact bound | exists j,B; now repeat split | exact family].
    + rewrite p_position, position. rewrite position in bound. now apply lies_carrier with (A := B).
Qed.

Local Strategy 1 [full_star_core_chosen_filler full_star_filler_comparison full_star_core_filler_comparison based].
Theorem full_star_core_filler_placed es hid Z i p C v s G chosen :
  all_entries FirstOnly [] hid (Some Z) es -> closed es -> sliced hid Z [] es ->
  carrier_at es i -> proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  full_star_core_chosen_arrow es i = Some chosen ->
  let filled := full_star_core_chosen_filler C (var i) p v s G chosen in
  all_entries FirstOnly [] hid (Some Z) filled /\ sliced hid Z [] filled /\ closed filled.
Proof.
  intros placed closed_es sliced_es bound projection family selected filled.
  destruct (full_star_core_chosen_arrow_placed es hid Z i p C v s G chosen
    placed closed_es sliced_es bound projection family selected)
    as (chosen_placed & chosen_sliced & chosen_closed).
  destruct (FullStarCoreChosenArrowVariables.core_chosen_arrow_prefix es i chosen selected) as (prefix & layout & width).
  assert (base : C = core_at es Z).
  { assert (p_lookup : proj_of (es ++ []) i = Some (p,C)) by now rewrite app_nil_r.
    assert (el_lookup : el_of (es ++ []) i = Some (Fam v s G)) by now rewrite app_nil_r.
    pose proof (Logic.proj2 (projected_el_core_projection hid Z [] es i (Fam v s G) p C
      sliced_es p_lookup el_lookup bound)) as base.
    now rewrite app_nil_r in base. }
  assert (base_shift : wk 4 C = core_at chosen Z).
  { rewrite base, layout, FullStarCoreProduct.core_at_after_prefix, width. reflexivity. }
  assert (p_shift : proj_of chosen (4+i) = Some (wk 4 p,wk 4 C)).
  { pose proof (FullStarCoreChosenArrowTyping.projection_lookup_after_prefix prefix es i p C projection)
      as found. rewrite width in found. now rewrite layout. }
  assert (el_shift : el_of chosen (4+i) = Some (Fam v s (map (wk 4) G))).
  { pose proof (el_of_shifted_present prefix es i (Fam v s G) family) as found.
    rewrite width in found. now rewrite layout. }
  assert (bound_shift : carrier_at chosen (4+i)).
  { rewrite layout, <- width. now apply carrier_at_suffix. }
  rewrite base_shift in p_shift.
  destruct (core_filler_source_data hid Z chosen (4+i) (wk 4 p) v s (map (wk 4) G)
    chosen_sliced bound_shift p_shift el_shift) as (source_cov & source_over & target_over).
  unfold filled, full_star_core_chosen_filler. cbv zeta.
  rewrite base_shift. change (wk 4 (var i)) with (var (4+i)).
  destruct (full_star_core_classifier_value _ _ _) as [g c].
  destruct v; cbn beta iota zeta.
  all: lazymatch goal with
  | |- context [full_star_filler_comparison ?v ?s ?G ?X ?H ?W ?h ?a ?b ?d ?r ?g ?c ?l ?lc ?k ?kc] =>
      destruct (full_star_filler_comparison v s G X H W h a b d r g c l lc k kc)
  end.
  all: lazymatch type of el_shift with
  | el_of _ _ = Some (Fam ?orient ?side ?Fdata) =>
      eapply core_and_el_cell_placed with (k := Eq) (s := side) (v := orient); try (eassumption || reflexivity)
  end.
  all: try solve [apply core_equality_annotation_scope].
  all: try solve [eexists _, _; reflexivity].
  all: try solve [do 3 eexists; repeat split; reflexivity].
  all: try solve [
    match goal with
    | |- el_of (?o :: ?d :: ?previous) ?index = _ =>
      lazymatch type of el_shift with
      | el_of previous ?j = Some ?F =>
        exact (el_of_shifted_present [o;d] previous j F el_shift)
      end
    end].
  all: lazymatch goal with
    | |- context [cell_transport (?o :: record ?previous (field ?A []) :: ?previous)] =>
      lazymatch type of el_shift with
      | el_of previous ?j = Some ?F =>
        rewrite (core_and_el_cell_transport previous A _ F j 2 eq_refl eq_refl el_shift); eexists; reflexivity
      end
    end.
Qed.
