(* Discharge the pointwise trivial-fiber input to the relative section
   and section-joining constructions. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary
  ShapeMappingProbeModel ShapeSectionPaths ShapeSelectedSectionPaths.

Local Arguments probe_weak_equivalence {_ _} _ {_ _} _.

Section Sections.
  Context {S : MappingCategory} (probes : @MappingBoundaryProbes S)
    (model : MappingProbeModel probes).

  Local Definition acyclic {D : Type} {F : D -> mapping_object S}
    (kan : forall d, MappingProbeKan probes model (F d))
    (contractible : forall d, probe_weak_equivalence model (probe_terminal probes (F d))) :
    forall d, MappingBoundaryAcyclic probes (F d) :=
    fun d => mapping_boundary_acyclic_from_kan_weak_contractibility probes model (F d)
      (kan d) (contractible d).

  Definition extend_mapping_package_section_from_contractible_kan_fibers :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end endpoint_pushout
      cofibration endpoint_cofibration map_sets complexes excluded_middle describe_bool
      start_pushout M matching_lifts choose_map h F kan weak prescription =>
      @extend_mapping_package_section_from_trivial_fibers C S probes Z
        tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
        endpoint_cofibration map_sets complexes excluded_middle describe_bool start_pushout M
        matching_lifts choose_map h F (fun J => acyclic (kan J) (weak J)) prescription.

  Definition extend_selected_mapping_package_section_from_contractible_kan_fibers :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end endpoint_pushout
      cofibration endpoint_cofibration map_sets complexes vertices h member stable irrelevant
      F kan weak excluded_middle describe_bool start_pushout M matching_lifts choose_map saturated
      prescription =>
      @extend_selected_mapping_package_section_from_trivial_fibers C S probes Z
        tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
        endpoint_cofibration map_sets complexes vertices h member stable irrelevant
        F (fun J => acyclic (kan J) (weak J)) excluded_middle describe_bool start_pushout M
        matching_lifts choose_map saturated prescription.

  Definition join_mapping_package_sections_relatively_from_contractible_kan_fibers :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
      cofibration endpoint_cofibration M matching_lifts map_sets choose_map excluded_middle
      describe_bool h s t complexes F kan weak common agrees_s agrees_t =>
      @join_mapping_package_sections_relatively_from_trivial_fibers C Z
        tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
        cofibration endpoint_cofibration M matching_lifts map_sets choose_map excluded_middle
        describe_bool h s t S probes complexes F (fun J => acyclic (kan J) (weak J))
        common agrees_s agrees_t.

  Definition join_selected_mapping_package_sections_relatively_from_contractible_kan_fibers :=
    fun {C} Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
      cofibration endpoint_cofibration M matching_lifts map_sets choose_map excluded_middle
      describe_bool h member stable irrelevant s t complexes vertices F kan weak common agrees_s agrees_t =>
      @join_selected_mapping_package_sections_relatively_from_trivial_fibers C Z
        tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
        cofibration endpoint_cofibration M matching_lifts map_sets choose_map excluded_middle
        describe_bool h member stable irrelevant s t S probes complexes vertices F
        (fun J => acyclic (kan J) (weak J)) common agrees_s agrees_t.
End Sections.
