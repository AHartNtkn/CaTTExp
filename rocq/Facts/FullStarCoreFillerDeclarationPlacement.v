(* Placement of a projected cell with a Core comparison followed by its El comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ElFamilyVariableTyping FullStarCoreBoundaries FullStarCoreChosenArrowPlacement FullStarCoreChosenArrowTyping FullStarCoreChosenArrowVariables FullStarCoreDeclarations FullStarCoreFillerComparison FullStarCoreFillerPlacement FullStarCoreProduct FullStarFillerComparison RelativePlaceLookup FullStarSourceRecords RelativeElAtCut SourceMap.
Import ListNotations.

Local Lemma core_and_el_cell_placed es hid Z X F W p q A o w c k v s G :
  all_entries FirstOnly [] hid (Some Z) es -> closed es -> sliced hid Z [] es ->
  carrier_at es X ->
  proj_of es X = Some (p,core_at es Z) -> el_of es X = Some F ->
  cov es hid (Some Z) W -> lies_over hid Z es W q -> lies_over hid Z es (var X) p ->
  base_type A = ([W],var X) -> inputs (view A) = [W] ->
  of_maps A -> star_type A -> target_of A = X ->
  over_ctx 1 o -> right_base A (core_at es Z) p q o ->
  let field_entry := record es (field A []) in
  let prefix := over o :: field_entry :: es in
  (exists B l r, fst (fst (declared prefix)) = cell k (gap_at s) B l r /\
    target_of B = 2+X /\ (match k, B with Eq, maps _ _ => False | _, _ => True end)) ->
  el_of prefix (2+X) = Some (Fam v s G) ->
  (exists S_, inputs (view (pT (cell_transport prefix))) = [S_]) ->
  let annotation := over_cell (wk 2 w) (wk 2 c) []
    (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) in
  all_entries FirstOnly [] hid (Some Z) (annotation :: prefix) /\
  sliced hid Z [] (annotation :: prefix) /\ closed (annotation :: prefix).
Proof.
  intros placed closed_es sliced_es bound projection lookup covariance source target base input maps form endpoint
    scope right field_entry prefix
    (B & l & r & declared_type & target_type & comparison) family [S_ transported] annotation.
  assert (d_place : entry_ok FirstOnly [] hid (Some Z) es field_entry).
  { apply (full_star_based_field_placed FirstOnly es A W X); try assumption; discriminate. }
  assert (o_place : entry_ok FirstOnly [] hid (Some Z) (field_entry :: es) (over o)).
  { unfold field_entry. cbn [record]. rewrite input.
    apply ok_over; [discriminate| |exact scope]. rewrite endpoint, projection. discriminate. }
  split.
  - apply more_entries; [apply more_entries; [now apply more_entries|exact o_place]|].
    unfold annotation. rewrite transported.
    eapply ok_over_cell with (k := k) (g := gap_at s) (A := B) (t := l) (u := r)
      (v := v) (s := s) (G := G).
    + discriminate.
    + change (Forall (over_ctx 2) [wk 2 w;wk 2 c]).
      constructor; [now exists w|]. constructor; [now exists c|constructor].
    + exact I.
    + exact declared_type.
    + now rewrite target_type.
    + reflexivity.
    + destruct k, B; try contradiction; reflexivity.
    + rewrite transported. constructor; [apply shortest_records_source|constructor].
  - split; [|exact I].
    apply sliced_star; [exact I|].
    unfold prefix, field_entry. cbn [record]. rewrite input.
    apply sliced_first with (Xs := [W]) (i := X) (q := q) (q' := p); try assumption.
    + rewrite app_nil_r. now apply over_one.
    + now rewrite app_nil_r.
    + now rewrite app_nil_r.
Qed.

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
        let e := constr:(record previous (field A [])) in
        let next := constr:(o :: e :: previous) in
        assert (action : cell_transport next =
          transport 2 (wk_fam 2 F) (view (wk_ty 2 A)) (var 1)) by
          (change (transport 2 (target_fam next (wk_ty 2 A)) (view (wk_ty 2 A)) (var 1) =
                    transport 2 (wk_fam 2 F) (view (wk_ty 2 A)) (var 1));
           unfold target_fam;
           change (target_of (wk_ty 2 A)) with (2+j);
           let shifted := fresh "shifted" in
           pose proof (el_of_shifted_present [o;e] previous j F el_shift) as shifted;
           change (el_of next (2+j) = Some (wk_fam 2 F)) in shifted;
           rewrite shifted; reflexivity);
        rewrite action; eexists; reflexivity
      end
    end.
Qed.
