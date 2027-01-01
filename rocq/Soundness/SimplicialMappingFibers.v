(* The strict fiber of a simplicial mapping-complex map over a vertex
   is computed as the equalizer of restriction and the constant datum. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary
  SimplicialSets SimplicialSubsets.

Local Arguments interval_object {_ _} _.
Local Infix "∘" := (@mapping_comp simplicial_category _ _ _) (at level 40, left associativity).

Section Fibers.
  Context {C : MappingCategory} (probes : @MappingBoundaryProbes simplicial_category)
    (interval : forall A : mapping_object C, MappingInterval A)
    (interval_map : forall A R, mapping_hom C A R ->
      mapping_hom C (interval_object (interval A)) (interval_object (interval R)))
    {X : mapping_object C} (complexes : MappingBoundaryComplexes probes interval interval_map X)
    {A R : mapping_object C} (i : mapping_hom C A R) (d : mapping_hom C A X).

  Local Abbreviation restrict := (complex_precompose probes interval interval_map X complexes i).
  Local Abbreviation datum := (complex_vertex probes interval interval_map X complexes d).
  Local Abbreviation space := (boundary_complex probes interval interval_map X complexes R).
  Local Definition constant := datum ∘ probe_terminal probes space.

  Local Lemma constant_precompose (K : SimplicialSet) (f : SimplicialMap K space) :
    constant ∘ f = datum ∘ probe_terminal probes K.
  Proof.
    unfold constant. rewrite <- mapping_comp_assoc.
    now rewrite (probe_terminal_unique probes _ (probe_terminal probes space ∘ f)).
  Qed.

  Definition simplicial_mapping_fiber : MappingComplexFiber probes interval interval_map complexes i d.
  Proof.
    refine (@Build_MappingComplexFiber C simplicial_category probes interval interval_map
      X complexes A R i d (simplicial_equalizer restrict constant)
      (simplicial_equalizer_inclusion restrict constant) _ _).
    - transitivity (constant ∘ simplicial_equalizer_inclusion restrict constant).
      + apply simplicial_equalizer_commutes.
      + apply constant_precompose.
    - intros K f over. apply simplicial_equalizer_factor.
      transitivity (datum ∘ probe_terminal probes K).
      + exact over.
      + symmetry. apply constant_precompose.
  Defined.

  Theorem simplicial_mapping_fiber_monic (K : SimplicialSet)
    (f g : SimplicialMap K (fiber_complex probes interval interval_map complexes i d simplicial_mapping_fiber)) :
    let inc := fiber_inclusion probes interval interval_map complexes i d simplicial_mapping_fiber in
    inc ∘ f = inc ∘ g -> f = g.
  Proof. apply simplicial_equalizer_monic. Qed.


  Section Selected.
    Context (member : mapping_hom C R X -> Prop).
    Local Abbreviation base := (simplicial_equalizer restrict constant).
    Local Abbreviation inc := (simplicial_equalizer_inclusion restrict constant).
    Local Abbreviation point := (probe_point probes).
    Local Abbreviation value := (vertex_map probes interval interval_map X complexes (A := R)).

    Local Definition point_map (x : simplices base 0) : SimplicialMap point space :=
      simplex_to_map space 0 (simplicial_at inc 0 x) ∘ simplicial_terminal point.
    Local Definition selected n (x : simplices base n) :=
      forall a : SimplexMap 0 n, member (value (point_map (simplicial_vertex n a x))).
    Local Definition selected_stable := simplicial_full_membership_stable
      (fun x => member (value (point_map x))).
    Local Definition full := simplicial_full_subset (fun x => member (value (point_map x))).
    Local Definition select := simplicial_subset_inclusion selected selected_stable.

    Local Lemma point_map_of_vertex (K : SimplicialSet) (f : SimplicialMap K base)
      (x : simplices K 0) :
      point_map (simplicial_at f 0 x) = (inc ∘ f) ∘
        (simplex_to_map K 0 x ∘ simplicial_terminal point).
    Proof.
      unfold point_map. rewrite !mapping_comp_assoc.
      change (simplicial_comp (simplex_to_map space 0 (simplicial_at inc 0 (simplicial_at f 0 x))) (simplicial_terminal point) = simplicial_comp (simplicial_comp (simplicial_comp inc f)
        (simplex_to_map K 0 x)) (simplicial_terminal point)).
      rewrite simplicial_map_on_vertex. reflexivity.
    Qed.

    Definition simplicial_selected_mapping_fiber :
      SelectedMappingComplexFiber probes interval interval_map complexes i d member.
    Proof.
      refine (@Build_SelectedMappingComplexFiber C simplicial_category probes interval interval_map
        X complexes A R i d member full (inc ∘ select) _ _ _).
      - rewrite mapping_comp_assoc.
        assert (agree : restrict ∘ inc = constant ∘ inc) by apply simplicial_equalizer_commutes.
        rewrite agree.
        rewrite <- mapping_comp_assoc. apply constant_precompose.
      - intros x.
        pose (a := probe_terminal probes (standard_simplex 0)).
        pose (v := map_to_simplex full 0 (x ∘ a)).
        assert (split_point : a ∘ simplicial_terminal point = mapping_id simplicial_category point).
        { transitivity (probe_terminal probes point).
          - apply probe_terminal_unique.
          - symmetry. apply probe_terminal_unique. }
        assert (vertex_read : simplex_to_map full 0 v = x ∘ a).
        { apply map_to_simplex_to_map. }
        assert (same : point_map (simplicial_at select 0 v) = (inc ∘ select) ∘ x).
        { transitivity ((inc ∘ select) ∘ (simplex_to_map full 0 v ∘ simplicial_terminal point)).
          - exact (point_map_of_vertex full select v).
          - apply (f_equal (fun u => (inc ∘ select) ∘ u)).
            rewrite vertex_read.
            now rewrite <- mapping_comp_assoc, split_point, mapping_comp_id_right. }
        change (member (value ((inc ∘ select) ∘ x))).
        refine (eq_ind _ (fun f => member (value f)) _ _ same).
        pose proof (proj2_sig v (simplex_id 0)) as holds.
        change (member (value (point_map (simplicial_vertex 0 (simplex_id 0) (simplicial_at select 0 v))))) in holds.
        unfold simplicial_vertex in holds. now rewrite simplex_restrict_id in holds.
      - intros K f over all.
        destruct (fiber_factor probes interval interval_map complexes i d simplicial_mapping_fiber K f over)
          as [g factors].
        change (inc ∘ g = f) in factors.
        assert (selected_g : forall n x, selected n (simplicial_at g n x)).
        { unfold selected. intros n x a.
          unfold simplicial_vertex. rewrite <- simplicial_natural, point_map_of_vertex.
          rewrite factors. apply all. }
        exists (simplicial_subset_factor selected selected_stable g selected_g).
        transitivity (inc ∘ g); [|exact factors].
        rewrite <- mapping_comp_assoc.
        apply (f_equal (fun u => inc ∘ u)). apply simplicial_subset_factor_commutes.
    Defined.

    Theorem simplicial_selected_mapping_fiber_monic (K : SimplicialSet)
      (f g : SimplicialMap K (selected_fiber_complex probes interval interval_map complexes
        i d member simplicial_selected_mapping_fiber)) :
      let inclusion := selected_fiber_inclusion probes interval interval_map complexes
        i d member simplicial_selected_mapping_fiber in
      inclusion ∘ f = inclusion ∘ g -> f = g.
    Proof.
      cbn zeta. intros same.
      apply simplicial_subset_inclusion_monic.
      apply simplicial_equalizer_monic.
      change ((inc ∘ select) ∘ f = (inc ∘ select) ∘ g) in same.
      rewrite <- !mapping_comp_assoc in same. exact same.
    Qed.
  End Selected.
End Fibers.
