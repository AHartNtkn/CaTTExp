(* The spine for the equality-free head of binary unary composition.
   Its two copies of the arrow disk share the middle point. The
   representable two-arrow chain has the long edge as its composite. *)
From Stdlib Require Import Lia.
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification SimplicialSets SetPushouts
  SimplicialPresheaves SimplicialPresheafPushouts SimplicialPresheafEndpointPushouts UnaryChainSite.

Local Abbreviation Site := unary_chain_site.
Local Infix "●" := (@mapping_comp (simplicial_presheaf_category Site) _ _ _) (at level 40, left associativity).
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.

Definition unary_binary_spine_pushout :=
  presheaf_pushout (unary_chain_site_map unary_chain_first_vertex)
    (unary_chain_site_map unary_chain_last_vertex).

Definition unary_binary_spine : SimplicialPresheaf Site :=
  mapping_pushout_object unary_binary_spine_pushout.

Definition unary_binary_spine_first : SimplicialPresheafMap Site (unary_chain 1) unary_binary_spine :=
  pushout_include unary_binary_spine_pushout.

Definition unary_binary_spine_last : SimplicialPresheafMap Site (unary_chain 1) unary_binary_spine :=
  pushout_attach unary_binary_spine_pushout.

Definition unary_binary_spine_inclusion : SimplicialPresheafMap Site unary_binary_spine (unary_chain 2).
Proof.
  refine (pushout_assemble unary_binary_spine_pushout (unary_chain_site_map unary_chain_first_edge)
    (unary_chain_site_map unary_chain_last_edge) _).
  change (presheaf_map_comp (unary_chain_site_map unary_chain_first_edge) (unary_chain_site_map unary_chain_last_vertex) =
    presheaf_map_comp (unary_chain_site_map unary_chain_last_edge) (unary_chain_site_map unary_chain_first_vertex)).
  rewrite <- !unary_chain_site_map_comp, unary_chain_joined_vertex. reflexivity.
Defined.

Lemma unary_binary_spine_inclusion_first :
  unary_binary_spine_inclusion ● unary_binary_spine_first = unary_chain_site_map unary_chain_first_edge.
Proof. apply pushout_assemble_include. Qed.

Lemma unary_binary_spine_inclusion_last :
  unary_binary_spine_inclusion ● unary_binary_spine_last = unary_chain_site_map unary_chain_last_edge.
Proof. apply pushout_assemble_attach. Qed.

Local Lemma first_edge_at x :
  proj1_sig (simplex_at unary_chain_first_edge x) = proj1_sig x.
Proof. destruct x as [[|k] bound]; cbn in *; lia. Qed.

Local Lemma last_edge_at x :
  proj1_sig (simplex_at unary_chain_last_edge x) = S (proj1_sig x).
Proof. destruct x as [[|k] bound]; cbn in *; lia. Qed.

Local Lemma first_edge_cancel n (u v : SimplexMap n 1) :
  simplex_comp unary_chain_first_edge u = simplex_comp unary_chain_first_edge v -> u = v.
Proof.
  intros same. apply simplex_map_ext. intros x. apply simplex_vertex_ext.
  pose proof (f_equal (fun h => proj1_sig (simplex_at h x)) same) as equal.
  change (proj1_sig (simplex_at unary_chain_first_edge (simplex_at u x)) =
    proj1_sig (simplex_at unary_chain_first_edge (simplex_at v x))) in equal.
  now rewrite !first_edge_at in equal.
Qed.

Local Lemma last_edge_cancel n (u v : SimplexMap n 1) :
  simplex_comp unary_chain_last_edge u = simplex_comp unary_chain_last_edge v -> u = v.
Proof.
  intros same. apply simplex_map_ext. intros x. apply simplex_vertex_ext.
  pose proof (f_equal (fun h => proj1_sig (simplex_at h x)) same) as equal.
  change (proj1_sig (simplex_at unary_chain_last_edge (simplex_at u x)) =
    proj1_sig (simplex_at unary_chain_last_edge (simplex_at v x))) in equal.
  rewrite !last_edge_at in equal. now injection equal.
Qed.

Local Lemma edges_intersect_only_at_joint n (u v : SimplexMap n 1) :
  simplex_comp unary_chain_first_edge u = simplex_comp unary_chain_last_edge v ->
  exists x : SimplexMap n 0, u = simplex_comp unary_chain_last_vertex x /\
    v = simplex_comp unary_chain_first_vertex x.
Proof.
  intros same.
  exists (simplicial_at (simplicial_terminal (standard_simplex n)) n (simplex_id n)).
  assert (same_at : forall x, proj1_sig (simplex_at u x) = S (proj1_sig (simplex_at v x))).
  { intros x. pose proof (f_equal (fun h => proj1_sig (simplex_at h x)) same) as equal.
    change (proj1_sig (simplex_at unary_chain_first_edge (simplex_at u x)) =
      proj1_sig (simplex_at unary_chain_last_edge (simplex_at v x))) in equal.
    now rewrite first_edge_at, last_edge_at in equal. }
  split; apply simplex_map_ext; intros x; apply simplex_vertex_ext.
  - change (proj1_sig (simplex_at u x) = 1).
    pose proof (proj2_sig (simplex_at u x)) as bound.
    change (proj1_sig (simplex_at u x) <= 1) in bound.
    specialize (same_at x). lia.
  - change (proj1_sig (simplex_at v x) = 0).
    pose proof (proj2_sig (simplex_at u x)) as bound.
    change (proj1_sig (simplex_at u x) <= 1) in bound.
    specialize (same_at x). lia.
Qed.

Theorem unary_binary_spine_inclusion_cofibration :
  presheaf_cofibration unary_binary_spine_inclusion.
Proof.
  intros T n.
  set (f := fun a : SimplexMap T 0 => simplex_comp unary_chain_last_vertex a).
  set (g := fun a : SimplexMap T 0 => simplex_comp unary_chain_first_vertex a).
  set (u := simplicial_at (presheaf_map_at unary_binary_spine_inclusion T) n).
  change (forall x y : SetPushout f g, u x = u y -> x = y).
  assert (left : forall a, u (set_pushout_left f g a) = simplex_comp unary_chain_first_edge a).
  { intros a.
    exact (f_equal (fun q : SimplicialPresheafMap Site (unary_chain 1) (unary_chain 2) => simplicial_at (presheaf_map_at q T) n a) unary_binary_spine_inclusion_first). }
  assert (right : forall b, u (set_pushout_right f g b) = simplex_comp unary_chain_last_edge b).
  { intros b.
    exact (f_equal (fun q : SimplicialPresheafMap Site (unary_chain 1) (unary_chain 2) => simplicial_at (presheaf_map_at q T) n b) unary_binary_spine_inclusion_last). }
  apply set_pushout_union_injective.
  - intros p q. rewrite !left. apply first_edge_cancel.
  - intros p q. rewrite !right. apply last_edge_cancel.
  - intros p q. rewrite left, right. apply edges_intersect_only_at_joint.
Qed.
