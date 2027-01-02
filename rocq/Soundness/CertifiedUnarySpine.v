(* The binary unary spine is a concrete presheaf on the certified
   planar site, tested on every certified planar presentation. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification SimplicialSets SetPushouts
  SimplicialPresheaves SimplicialPresheafRepresentables SimplicialPresheafPushouts SimplicialPresheafEndpointPushouts
  UnaryChainSite CertifiedPlanarSite CertifiedUnaryChainObjects CertifiedUnaryChainFunctor CertifiedUnarySpineFaces.

Local Abbreviation Site := certified_planar_site.
Local Infix "●" := (@mapping_comp (simplicial_presheaf_category Site) _ _ _) (at level 40, left associativity).
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.

Definition certified_unary_disk n : SimplicialPresheaf Site :=
  @representable_presheaf Site (certified_unary_chain n).

Definition certified_unary_disk_map {m n} (f : SimplexMap m n) :
  SimplicialPresheafMap Site (certified_unary_disk m) (certified_unary_disk n).
Proof.
  refine (Build_SimplicialPresheafMap Site (certified_unary_disk m) (certified_unary_disk n)
    (fun T => discrete_simplicial_map
      (fun a : site_map Site T (certified_unary_chain m) =>
        @site_compose Site _ _ _ (certified_ordinal_map f) a)) _).
  intros X Y a. apply simplicial_map_ext. intros d b. apply site_compose_assoc.
Defined.

Lemma certified_unary_disk_map_comp {l m n} (g : SimplexMap m n) (f : SimplexMap l m) :
  certified_unary_disk_map (simplex_comp g f) =
  presheaf_map_comp (certified_unary_disk_map g) (certified_unary_disk_map f).
Proof.
  apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros d a.
  change (certified_planar_map_comp (certified_ordinal_map (simplex_comp g f)) a =
    certified_planar_map_comp (certified_ordinal_map g)
      (certified_planar_map_comp (certified_ordinal_map f) a)).
  rewrite certified_ordinal_comp. symmetry. apply (site_compose_assoc Site).
Qed.

Definition certified_binary_spine_pushout :=
  presheaf_pushout (certified_unary_disk_map unary_chain_first_vertex)
    (certified_unary_disk_map unary_chain_last_vertex).

Definition certified_binary_spine : SimplicialPresheaf Site :=
  mapping_pushout_object certified_binary_spine_pushout.

Definition certified_binary_spine_first : SimplicialPresheafMap Site (certified_unary_disk 1) certified_binary_spine :=
  pushout_include certified_binary_spine_pushout.

Definition certified_binary_spine_last : SimplicialPresheafMap Site (certified_unary_disk 1) certified_binary_spine :=
  pushout_attach certified_binary_spine_pushout.

Definition certified_binary_spine_inclusion :
  SimplicialPresheafMap Site certified_binary_spine (certified_unary_disk 2).
Proof.
  refine (pushout_assemble certified_binary_spine_pushout
    (certified_unary_disk_map unary_chain_first_edge) (certified_unary_disk_map unary_chain_last_edge) _).
  change (presheaf_map_comp (certified_unary_disk_map unary_chain_first_edge)
    (certified_unary_disk_map unary_chain_last_vertex) =
    presheaf_map_comp (certified_unary_disk_map unary_chain_last_edge)
      (certified_unary_disk_map unary_chain_first_vertex)).
  rewrite <- !certified_unary_disk_map_comp, unary_chain_joined_vertex. reflexivity.
Defined.

Lemma certified_binary_spine_inclusion_first :
  certified_binary_spine_inclusion ● certified_binary_spine_first =
  certified_unary_disk_map unary_chain_first_edge.
Proof. apply pushout_assemble_include. Qed.

Lemma certified_binary_spine_inclusion_last :
  certified_binary_spine_inclusion ● certified_binary_spine_last =
  certified_unary_disk_map unary_chain_last_edge.
Proof. apply pushout_assemble_attach. Qed.

Theorem certified_binary_spine_cofibration : presheaf_cofibration certified_binary_spine_inclusion.
Proof.
  intros T n.
  set (f := fun a : CertifiedPlanarMap T (certified_unary_chain 0) =>
    certified_planar_map_comp (certified_ordinal_map unary_chain_last_vertex) a).
  set (g := fun a : CertifiedPlanarMap T (certified_unary_chain 0) =>
    certified_planar_map_comp (certified_ordinal_map unary_chain_first_vertex) a).
  set (u := simplicial_at (presheaf_map_at certified_binary_spine_inclusion T) n).
  change (forall x y : SetPushout f g, u x = u y -> x = y).
  assert (left : forall a, u (set_pushout_left f g a) =
    certified_planar_map_comp (certified_ordinal_map unary_chain_first_edge) a).
  { intros a.
    exact (f_equal (fun q : SimplicialPresheafMap Site (certified_unary_disk 1) (certified_unary_disk 2) =>
      simplicial_at (presheaf_map_at q T) n a) certified_binary_spine_inclusion_first). }
  assert (right : forall b, u (set_pushout_right f g b) =
    certified_planar_map_comp (certified_ordinal_map unary_chain_last_edge) b).
  { intros b.
    exact (f_equal (fun q : SimplicialPresheafMap Site (certified_unary_disk 1) (certified_unary_disk 2) =>
      simplicial_at (presheaf_map_at q T) n b) certified_binary_spine_inclusion_last). }
  apply set_pushout_union_injective.
  - intros p q. rewrite !left. apply certified_unary_first_face_cancel.
  - intros p q. rewrite !right. apply certified_unary_last_face_cancel.
  - intros p q. rewrite left, right. apply certified_unary_faces_intersect.
Qed.
