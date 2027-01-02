(* The tensor pushout product of two monomorphisms is a monomorphism.
   At each site object and degree the pushout is the union of the two
   rectangular subsets, whose intersection is the shared rectangle. *)
From CaTTExp.Soundness Require Import ShapeCellIdentification SimplicialSets SimplicialProbes
  SetPushouts SimplicialPresheaves SimplicialPresheafPushouts SimplicialPresheafEndpointPushouts
  SimplicialPresheafTensorPushouts.

Section Tensor.
  Context {S : PresheafSite} {A R : SimplicialPresheaf S} (i : SimplicialPresheafMap S A R)
    {K L : SimplicialSet} (j : SimplicialMap K L).
  Local Abbreviation source_map := (presheaf_tensor_map (presheaf_map_id S A) j).
  Local Abbreviation target_map := (presheaf_tensor_map i (simplicial_id K)).
  Local Abbreviation product := (presheaf_tensor_pushout_product i j).

  Theorem presheaf_tensor_pushout_product_cofibration :
    presheaf_cofibration i -> simplicial_cofibration j -> presheaf_cofibration product.
  Proof.
    intros cof_i cof_j T n.
    set (f := simplicial_at (presheaf_map_at source_map T) n).
    set (g := simplicial_at (presheaf_map_at target_map T) n).
    set (u := simplicial_at (presheaf_map_at product T) n).
    change (forall x y : SetPushout f g, u x = u y -> x = y).
    assert (left : forall (x : simplices (presheaf_value A T) n) (l : simplices L n),
      u (set_pushout_left f g (x,l)) = (simplicial_at (presheaf_map_at i T) n x,l)).
    { intros x l.
      pose proof (@pushout_assemble_include (simplicial_presheaf_category S) _ _ _ target_map source_map (presheaf_tensor_pushout i j) _
        (presheaf_tensor_map i (simplicial_id L)) (presheaf_tensor_map (presheaf_map_id S R) j)
        (presheaf_tensor_pushout_square i j)) as same.
      exact (f_equal (fun q : SimplicialPresheafMap S (presheaf_tensor S A L) (presheaf_tensor S R L) =>
        simplicial_at (presheaf_map_at q T) n (x,l)) same). }
    assert (right : forall (y : simplices (presheaf_value R T) n) (k : simplices K n),
      u (set_pushout_right f g (y,k)) = (y,simplicial_at j n k)).
    { intros y k.
      pose proof (@pushout_assemble_attach (simplicial_presheaf_category S) _ _ _ target_map source_map (presheaf_tensor_pushout i j) _
        (presheaf_tensor_map i (simplicial_id L)) (presheaf_tensor_map (presheaf_map_id S R) j)
        (presheaf_tensor_pushout_square i j)) as same.
      exact (f_equal (fun q : SimplicialPresheafMap S (presheaf_tensor S R K) (presheaf_tensor S R L) =>
        simplicial_at (presheaf_map_at q T) n (y,k)) same). }
    apply set_pushout_union_injective.
    - intros [x l] [x' l']. rewrite !left. intros same. injection same as equal ->.
      now rewrite (cof_i T n _ _ equal).
    - intros [y k] [y' k']. rewrite !right. intros same. injection same as -> equal.
      now rewrite (cof_j n _ _ equal).
    - intros [x l] [y k]. rewrite left, right. intros same. injection same as equal_i equal_j.
      exists (x,k). unfold f, g. cbn. now rewrite equal_i, equal_j.
  Qed.
End Tensor.
