(* Mapping complexes and the objectwise tensor adjunction for simplicial
   presheaves. No model-category property is used here. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialProducts SimplicialPresheaves.

Section MappingComplex.
  Context {S : PresheafSite}.
  Local Abbreviation Map := (SimplicialPresheafMap S).
  Local Abbreviation tensor := (presheaf_tensor S).

  Definition presheaf_complex (P Q : SimplicialPresheaf S) : SimplicialSet.
  Proof.
    refine (Build_SimplicialSet (fun n => Map (tensor P (standard_simplex n)) Q)
      (fun m n a h => presheaf_map_comp h
        (presheaf_tensor_map (presheaf_map_id S P) (simplex_to_map (standard_simplex n) m a))) _ _).
    - intros n h. apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros m [p a].
      cbn. now rewrite simplex_comp_id_left.
    - intros l m n f g h. apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros k [p a].
      cbn. now rewrite simplex_comp_assoc.
  Defined.

  Definition presheaf_complex_precompose {P R Q} (i : Map P R) :
    SimplicialMap (presheaf_complex R Q) (presheaf_complex P Q).
  Proof.
    refine (Build_SimplicialMap (presheaf_complex R Q) (presheaf_complex P Q) (fun n u =>
      presheaf_map_comp u (presheaf_tensor_map i (simplicial_id (standard_simplex n)))) _).
    intros. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Section Adjunction.
    Context {P Q : SimplicialPresheaf S} {K : SimplicialSet}.

    Definition presheaf_tensor_transpose (u : Map (tensor P K) Q) :
      SimplicialMap K (presheaf_complex P Q).
    Proof.
      refine (Build_SimplicialMap K (presheaf_complex P Q)
        (fun n k => presheaf_map_comp u
          (presheaf_tensor_map (presheaf_map_id S P) (simplex_to_map K n k))) _).
      intros m n a k. apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros l [p b].
      cbn. now rewrite simplex_restrict_comp.
    Defined.

    Definition presheaf_tensor_untranspose (u : SimplicialMap K (presheaf_complex P Q)) :
      Map (tensor P K) Q.
    Proof.
      unshelve refine (Build_SimplicialPresheafMap S (tensor P K) Q (fun X =>
        Build_SimplicialMap (presheaf_value (tensor P K) X) (presheaf_value Q X)
          (fun n p => simplicial_at (presheaf_map_at (simplicial_at u n (snd p)) X) n
            (fst p, simplex_id n)) _) _).
      - intros m n a [p k].
        pose proof (simplicial_natural u a k) as natural.
        cbn in *. rewrite natural. cbn.
        rewrite simplex_comp_id_right.
        pose proof (simplicial_natural (presheaf_map_at (simplicial_at u n k) X) a (p, simplex_id n))
          as preserves.
        cbn in preserves. now rewrite simplex_comp_id_left in preserves.
      - intros X Y f. apply simplicial_map_ext. intros n [p k].
        exact (f_equal (fun v : SimplicialMap (presheaf_value (tensor P (standard_simplex n)) Y) (presheaf_value Q X) => simplicial_at v n (p, simplex_id n))
          (presheaf_map_natural (simplicial_at u n k) f)).
    Defined.

    Lemma presheaf_tensor_transpose_to_from (u : SimplicialMap K (presheaf_complex P Q)) :
      presheaf_tensor_transpose (presheaf_tensor_untranspose u) = u.
    Proof.
      apply simplicial_map_ext. intros n k. apply presheaf_map_ext. intros X.
      apply simplicial_map_ext. intros m [p a].
      cbn. pose proof (simplicial_natural u a k) as natural. cbn in natural.
      rewrite natural. cbn. now rewrite simplex_comp_id_right.
    Qed.

    Lemma presheaf_tensor_transpose_from_to (u : Map (tensor P K) Q) :
      presheaf_tensor_untranspose (presheaf_tensor_transpose u) = u.
    Proof.
      apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros n [p k].
      cbn. now rewrite simplex_restrict_id.
    Qed.
  End Adjunction.

  Lemma presheaf_tensor_transpose_domain {P R Q : SimplicialPresheaf S} {K : SimplicialSet}
    (i : Map P R) (u : Map (tensor R K) Q) :
    presheaf_tensor_transpose (presheaf_map_comp u (presheaf_tensor_map i (simplicial_id K))) =
    simplicial_comp (presheaf_complex_precompose i) (presheaf_tensor_transpose u).
  Proof.
    apply simplicial_map_ext. intros. apply presheaf_map_ext. intros.
    apply simplicial_map_ext. reflexivity.
  Qed.

  Lemma presheaf_tensor_transpose_probe {P Q : SimplicialPresheaf S} {K L : SimplicialSet}
    (j : SimplicialMap K L) (u : Map (tensor P L) Q) :
    presheaf_tensor_transpose (presheaf_map_comp u (presheaf_tensor_map (presheaf_map_id S P) j)) =
    simplicial_comp (presheaf_tensor_transpose u) j.
  Proof.
    apply simplicial_map_ext. intros n k. apply presheaf_map_ext. intros X.
    apply simplicial_map_ext. intros m [p a]. cbn. now rewrite simplicial_natural.
  Qed.
End MappingComplex.
