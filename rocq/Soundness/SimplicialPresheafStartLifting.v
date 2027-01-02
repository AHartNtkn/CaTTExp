(* Compare the model matching start horn with the actual tensor
   pushout product against the initial vertex of the simplicial interval. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification SimplicialSets
  SimplicialHorns SimplicialPresheaves SimplicialPresheafIntervalReadout
  SimplicialPresheafEndpointPushouts SimplicialPresheafTensorPushouts.

Local Arguments interval_object {_ _} _.
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_include {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_attach {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_ext {_ _ _ _ _ _} _ {_} _ _ _ _.

Section StartHorn.
  Context {S : PresheafSite}.
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Abbreviation Ob := (SimplicialPresheaf S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Infix "●" := presheaf_map_comp (at level 40, left associativity).
  Local Infix "∘" := (@mapping_comp C _ _ _) (at level 40, left associativity).
  Local Abbreviation I := (@presheaf_interval S).
  Local Abbreviation pt := (standard_simplex 0).
  Local Abbreviation delta := standard_interval_start.

  Context {A R : Ob} (i : Hom A R).
  Local Abbreviation H := (presheaf_start_horn i).
  Local Abbreviation P := (presheaf_tensor_pushout i delta).
  Local Abbreviation k := (start_horn_pushout_product (I A) (I R) i
    (presheaf_interval_map i) (presheaf_interval_end_natural i false) H).
  Local Abbreviation product := (presheaf_tensor_pushout_product i delta).
  Local Abbreviation hornV := (horn_vertex (I A) i H).
  Local Abbreviation hornA := (horn_prescribed (I A) i H).

  Local Lemma tensor_counit :
    point_counit R ∘ presheaf_tensor_map i (simplicial_id pt) = i ∘ point_counit A.
  Proof. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity. Qed.

  Local Lemma delta_counit (D : Ob) :
    presheaf_tensor_map (presheaf_map_id S D) delta = presheaf_interval_end_map D false ∘ point_counit D.
  Proof.
    apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros n [x u].
    pose proof (f_equal (fun h => simplicial_at h n u)
      (simplicial_terminal_unique pt (simplicial_id pt))) as same.
    change ((x, simplicial_at delta n u) =
      (x, simplicial_at delta n (simplicial_at (simplicial_terminal pt) n u))).
    now rewrite <- same.
  Qed.

  Local Lemma agrees : hornA ● presheaf_tensor_map (presheaf_map_id S A) delta =
    (hornV ● point_counit R) ● presheaf_tensor_map i (simplicial_id pt).
  Proof.
    change (hornA ∘ presheaf_tensor_map (presheaf_map_id S A) delta =
      (hornV ∘ point_counit R) ∘ presheaf_tensor_map i (simplicial_id pt)).
    rewrite <- mapping_comp_assoc, tensor_counit, delta_counit.
    rewrite !mapping_comp_assoc. now rewrite horn_overlap.
  Qed.

  Local Definition compare := pushout_assemble P hornA (hornV ● point_counit R) agrees.

  Local Lemma compare_include : compare ∘ pushout_include P = hornA.
  Proof. apply pushout_assemble_include. Qed.

  Local Lemma compare_attach : compare ∘ pushout_attach P = hornV ∘ point_counit R.
  Proof. apply pushout_assemble_attach. Qed.

  Local Lemma product_include : product ∘ pushout_include P = presheaf_interval_map i.
  Proof. apply pushout_assemble_include. Qed.

  Local Lemma product_attach :
    product ∘ pushout_attach P = presheaf_tensor_map (presheaf_map_id S R) delta.
  Proof. apply pushout_assemble_attach. Qed.

  Local Lemma horn_product_prescribed : k ∘ hornA = presheaf_interval_map i.
  Proof.
    exact (horn_assemble_prescribed (I A) i H _
      (presheaf_interval_end_map R false) (presheaf_interval_map i) (presheaf_interval_end_natural i false)).
  Qed.

  Local Lemma horn_product_vertex : k ∘ hornV = presheaf_interval_end_map R false.
  Proof.
    exact (horn_assemble_vertex (I A) i H _
      (presheaf_interval_end_map R false) (presheaf_interval_map i) (presheaf_interval_end_natural i false)).
  Qed.

  Local Lemma product_compare : k ∘ compare = product.
  Proof.
    apply (pushout_ext P).
    - change ((k ∘ compare) ∘ pushout_include P = product ∘ pushout_include P).
      rewrite <- mapping_comp_assoc, compare_include, product_include.
      exact horn_product_prescribed.
    - change ((k ∘ compare) ∘ pushout_attach P = product ∘ pushout_attach P).
      rewrite <- mapping_comp_assoc, compare_attach, product_attach.
      rewrite mapping_comp_assoc, horn_product_vertex.
      symmetry. apply delta_counit.
  Qed.

  Local Lemma reflect_counit {X : Ob} (x y : Hom R X) :
    x ∘ point_counit R = y ∘ point_counit R -> x = y.
  Proof.
    intros same. apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros n r.
    exact (f_equal (fun q : Hom (presheaf_tensor S R pt) X =>
      simplicial_at (presheaf_map_at q T) n
        (r, simplicial_at (simplicial_terminal (standard_simplex n)) n (simplex_id n))) same).
  Qed.

  Theorem presheaf_start_horn_lifts_from_probe {X Y : Ob} (q : Hom X Y) :
    @MappingRightLiftingProperty C _ _ _ _ product q -> @MappingRightLiftingProperty C _ _ _ _ k q.
  Proof.
    intros lift top bottom square.
    assert (agrees_square : q ∘ (top ∘ compare) = bottom ∘ product).
    { now rewrite mapping_comp_assoc, square, <- mapping_comp_assoc, product_compare. }
    destruct (lift (top ∘ compare) bottom agrees_square) as [e [extends projects]].
    exists e. split; [|exact projects].
    apply (horn_ext (I A) i H).
    - apply reflect_counit.
      pose proof (f_equal (fun h => h ∘ pushout_attach P) extends) as same.
      change ((e ∘ product) ∘ pushout_attach P = (top ∘ compare) ∘ pushout_attach P) in same.
      rewrite <- !mapping_comp_assoc, compare_attach, product_attach, delta_counit in same.
      change (((e ∘ k) ∘ hornV) ∘ point_counit R = (top ∘ hornV) ∘ point_counit R).
      assert (at_vertex : (e ∘ k) ∘ hornV = e ∘ presheaf_interval_end_map R false).
      { transitivity (e ∘ (k ∘ hornV)); [symmetry; apply mapping_comp_assoc|].
        exact (f_equal (fun w => e ∘ w) horn_product_vertex). }
      rewrite at_vertex. now rewrite <- !mapping_comp_assoc.
    - pose proof (f_equal (fun h => h ∘ pushout_include P) extends) as same.
      change ((e ∘ product) ∘ pushout_include P = (top ∘ compare) ∘ pushout_include P) in same.
      rewrite <- !mapping_comp_assoc, compare_include, product_include in same.
      transitivity (e ∘ (k ∘ hornA)); [symmetry; apply mapping_comp_assoc|].
      rewrite horn_product_prescribed. exact same.
  Qed.
End StartHorn.
