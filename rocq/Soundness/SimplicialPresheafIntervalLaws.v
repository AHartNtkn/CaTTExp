(* Naturality and endpoint equations for the interval transpose. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialProducts
  SimplicialPresheaves SimplicialPresheafComplexes SimplicialPresheafIntervalReadout.

Local Arguments interval_object {_ _} _.

Section BoundaryComplex.
  Context {S : PresheafSite} (X : SimplicialPresheaf S).
  Local Abbreviation Ob := (SimplicialPresheaf S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation Map := (fun P => presheaf_complex P X).
  Local Infix "∘" := presheaf_map_comp (at level 40, left associativity).
  Lemma presheaf_interval_read_probe_law P K L (j : SimplicialMap K L)
    (f : SimplicialMap L (Map (interval_object (presheaf_interval P)))) :
    presheaf_interval_read X (simplicial_comp f j) =
    simplicial_comp (presheaf_interval_read X f) (simplicial_interval_map j).
  Proof.
    unfold presheaf_interval_read. rewrite presheaf_untranspose_probe, <- presheaf_tensor_transpose_probe.
    f_equal. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity.
  Qed.

  Lemma presheaf_interval_read_domain_law P R K (i : Hom P R)
    (f : SimplicialMap K (Map (interval_object (presheaf_interval R)))) :
    presheaf_interval_read X (simplicial_comp (presheaf_complex_precompose (presheaf_interval_map i)) f) =
    simplicial_comp (presheaf_complex_precompose i) (presheaf_interval_read X f).
  Proof.
    unfold presheaf_interval_read. rewrite presheaf_untranspose_domain, <- presheaf_tensor_transpose_domain.
    f_equal. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity.
  Qed.

  Local Lemma split_interval_at_end P K b :
    split_interval P K ∘ presheaf_tensor_map (presheaf_map_id S P) (simplicial_interval_end_map K b) =
    presheaf_tensor_map (presheaf_interval_end_map P b) (simplicial_id K).
  Proof.
    apply presheaf_map_ext. intros. apply simplicial_map_ext. intros n [p k].
    destruct b; reflexivity.
  Qed.

  Lemma presheaf_interval_read_end_law P K b (f : SimplicialMap K (Map (interval_object (presheaf_interval P)))) :
    simplicial_comp (presheaf_interval_read X f) (simplicial_interval_end_map K b) =
    simplicial_comp (presheaf_complex_precompose (presheaf_interval_end_map P b)) f.
  Proof.
    unfold presheaf_interval_read.
    rewrite <- presheaf_tensor_transpose_probe.
    rewrite <- (presheaf_tensor_transpose_to_from f) at 2.
    rewrite <- presheaf_tensor_transpose_domain.
    apply (f_equal (@presheaf_tensor_transpose S P X K)).
    change (@mapping_comp (simplicial_presheaf_category S) _ _ _
      (@mapping_comp (simplicial_presheaf_category S) _ _ _
        (presheaf_tensor_untranspose f) (split_interval P K))
      (presheaf_tensor_map (presheaf_map_id S P) (simplicial_interval_end_map K b)) =
      @mapping_comp (simplicial_presheaf_category S) _ _ _
        (presheaf_tensor_untranspose f)
        (presheaf_tensor_map (presheaf_interval_end_map P b) (simplicial_id K))).
    rewrite <- mapping_comp_assoc. f_equal. apply split_interval_at_end.
  Qed.

  Lemma presheaf_interval_read_constant_law P K (d : Hom P X) :
    presheaf_interval_read X (simplicial_comp (presheaf_vertex X (d ∘ presheaf_interval_collapse P)) (simplicial_terminal K)) =
    simplicial_comp (presheaf_vertex X d) (simplicial_terminal (simplicial_interval_object K)).
  Proof.
    unfold presheaf_interval_read, presheaf_vertex. rewrite presheaf_untranspose_probe, presheaf_tensor_transpose_from_to.
    rewrite <- presheaf_tensor_transpose_probe.
    f_equal. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity.
  Qed.
End BoundaryComplex.
