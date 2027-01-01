(* Model-category argument for the pointwise use of contractibility in
   theorem-r-proof.md, Lemma S. Here the model category is the category
   of probes (simplicial sets), not the category of model targets. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary.

Local Infix "∘" := mapping_comp (at level 40, left associativity).

Section ProbeModel.
  Context {S : MappingCategory} (probes : @MappingBoundaryProbes S).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).
  Local Abbreviation point := (probe_point probes).
  Local Abbreviation terminal := (probe_terminal probes).
  Local Abbreviation cofibration := (probe_cofibration probes).

  Definition ProbeCofibrationLifting {U V : Test} (p : TestMap U V) : Prop :=
    forall K L (j : TestMap K L), cofibration K L j -> MappingRightLiftingProperty j p.

  (* The cofibration/trivial-fibration factorization and generating
     trivial cofibrations in the Kan–Quillen presentation. The weak
     equivalences here are independent of a lifting condition on the
     particular solution complexes. *)
  Record MappingProbeModel := {
    probe_weak_equivalence : forall {U V : Test}, TestMap U V -> Prop;
    probe_cancel_weak_equivalence : forall U V W (f : TestMap U V) (g : TestMap V W),
      probe_weak_equivalence g -> probe_weak_equivalence (g ∘ f) -> probe_weak_equivalence f;
    probe_factor_cofibration : forall U V (p : TestMap U V),
      exists (F : Test) (i : TestMap U F) (q : TestMap F V),
        q ∘ i = p /\ cofibration U F i /\ ProbeCofibrationLifting q;
    probe_trivial_fibration_weak : forall U V (p : TestMap U V),
      ProbeCofibrationLifting p -> probe_weak_equivalence p;
    probe_horn_index : Type;
    probe_horn_domain : probe_horn_index -> Test;
    probe_horn_codomain : probe_horn_index -> Test;
    probe_horn_inclusion : forall k, TestMap (probe_horn_domain k) (probe_horn_codomain k);
    probe_horns_generate : forall U V (p : TestMap U V),
      (forall k, MappingRightLiftingProperty (probe_horn_inclusion k) p) ->
      forall K L (j : TestMap K L), cofibration K L j ->
        probe_weak_equivalence j -> MappingRightLiftingProperty j p;
  }.

  Context (model : MappingProbeModel).
  Local Arguments probe_weak_equivalence _ {_ _} _.

  Definition MappingProbeKan (F : Test) : Prop :=
    forall k, MappingRightLiftingProperty (probe_horn_inclusion model k) (terminal F).

  Theorem mapping_boundary_acyclic_from_kan_weak_contractibility F :
    MappingProbeKan F -> probe_weak_equivalence model (terminal F) ->
    MappingBoundaryAcyclic probes F.
  Proof.
    intros kan contractible.
    destruct (probe_factor_cofibration model F point (terminal F))
      as [E [i [q [factor [cof lifts]]]]].
    assert (weak_i : probe_weak_equivalence model i).
    { eapply probe_cancel_weak_equivalence.
      - exact (probe_trivial_fibration_weak model E point q lifts).
      - now rewrite factor. }
    assert (square : terminal F ∘ mapping_id S F = terminal E ∘ i).
    { rewrite mapping_comp_id_right. symmetry. apply probe_terminal_unique. }
    destruct (probe_horns_generate model F point (terminal F) kan F E i cof weak_i
      (mapping_id S F) (terminal E) square) as [r [retract _]].
    intros K L j cof_j top bottom _.
    assert (agree : q ∘ (i ∘ top) = bottom ∘ j).
    { transitivity (terminal K).
      - apply probe_terminal_unique.
      - symmetry. apply probe_terminal_unique. }
    destruct (lifts K L j cof_j (i ∘ top) bottom agree) as [e [extends _]].
    exists (r ∘ e). split.
    - now rewrite <- mapping_comp_assoc, extends, mapping_comp_assoc, retract, mapping_comp_id_left.
    - transitivity (terminal L).
      + apply probe_terminal_unique.
      + symmetry. apply probe_terminal_unique.
  Qed.
End ProbeModel.
