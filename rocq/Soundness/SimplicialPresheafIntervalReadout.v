(* Mapping-complex interface for strict sections in the underlying
   simplicial presheaf category of the O1/O2 presentation. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn
  SimplicialSets SimplicialProducts
  SimplicialPresheaves SimplicialPresheafComplexes.

Local Arguments interval_object {_ _} _.

Section BoundaryComplex.
  Context {S : PresheafSite}.
  Local Abbreviation Ob := (SimplicialPresheaf S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation tensor := (presheaf_tensor S).
  Local Abbreviation id := (presheaf_map_id S).
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Infix "∘" := presheaf_map_comp (at level 40, left associativity).

  Local Lemma comp_assoc {A B D E : Ob} (h : Hom D E) (g : Hom B D) (f : Hom A B) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f.
  Proof. exact (@mapping_comp_assoc C A B D E h g f). Qed.

  Local Lemma comp_id_right {A B : Ob} (h : Hom A B) : h ∘ id A = h.
  Proof. exact (@mapping_comp_id_right C A B h). Qed.

  Definition presheaf_interval_map {P Q : Ob} (f : Hom P Q) :
    Hom (interval_object (presheaf_interval P)) (interval_object (presheaf_interval Q)) :=
    presheaf_tensor_map f (simplicial_id (standard_simplex 1)).

  Definition split_interval P K :
    Hom (tensor P (simplicial_interval_object K)) (tensor (interval_object (presheaf_interval P)) K).
  Proof.
    unshelve refine (Build_SimplicialPresheafMap S _ _ (fun T => Build_SimplicialMap
      (presheaf_value (tensor P (simplicial_interval_object K)) T)
      (presheaf_value (tensor (interval_object (presheaf_interval P)) K) T)
      (fun n x => ((fst x, snd (snd x)), fst (snd x))) _) _).
    - intros m n a [p [k t]]. reflexivity.
    - intros. apply simplicial_map_ext. intros n [p [k t]]. reflexivity.
  Defined.

  Definition merge_interval P K :
    Hom (tensor (interval_object (presheaf_interval P)) K) (tensor P (simplicial_interval_object K)).
  Proof.
    unshelve refine (Build_SimplicialPresheafMap S _ _ (fun T => Build_SimplicialMap
      (presheaf_value (tensor (interval_object (presheaf_interval P)) K) T)
      (presheaf_value (tensor P (simplicial_interval_object K)) T)
      (fun n x => (fst (fst x), (snd x, snd (fst x)))) _) _).
    - intros m n a [[p t] k]. reflexivity.
    - intros. apply simplicial_map_ext. intros n [[p t] k]. reflexivity.
  Defined.

  Context (X : Ob).
  Local Abbreviation Map := (fun P => presheaf_complex P X).
  Local Abbreviation pt := (standard_simplex 0).

  Local Definition point_unit P : Hom P (tensor P pt).
  Proof.
    unshelve refine (Build_SimplicialPresheafMap S P (tensor P pt) (fun T =>
      simplicial_pair (simplicial_id (presheaf_value P T)) (simplicial_terminal (presheaf_value P T))) _).
    intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition point_counit P : Hom (tensor P pt) P.
  Proof.
    refine (Build_SimplicialPresheafMap S (tensor P pt) P (fun T => simplicial_first (presheaf_value P T) pt) _).
    intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_vertex {P : Ob} (v : Hom P X) : SimplicialMap pt (Map P) :=
    presheaf_tensor_transpose (v ∘ point_counit P).

  Definition presheaf_read_vertex {P : Ob} (v : SimplicialMap pt (Map P)) : Hom P X :=
    presheaf_tensor_untranspose v ∘ point_unit P.

  Local Lemma unit_cancel P : point_unit P ∘ point_counit P = id (tensor P pt).
  Proof.
    apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros n [p u].
    cbn. f_equal. symmetry.
    pose proof (simplicial_terminal_unique pt (simplicial_id pt)) as same.
    exact (f_equal (fun f => simplicial_at f n u) same).
  Qed.

  Lemma presheaf_vertex_to_from P (v : SimplicialMap pt (Map P)) : presheaf_vertex (presheaf_read_vertex v) = v.
  Proof.
    unfold presheaf_vertex, presheaf_read_vertex.
    rewrite <- comp_assoc, unit_cancel, comp_id_right. apply presheaf_tensor_transpose_to_from.
  Qed.

  Lemma presheaf_vertex_from_to P (v : Hom P X) : presheaf_read_vertex (presheaf_vertex v) = v.
  Proof.
    unfold presheaf_read_vertex, presheaf_vertex. rewrite presheaf_tensor_transpose_from_to.
    apply presheaf_map_ext. intros T. apply simplicial_map_ext. reflexivity.
  Qed.

  Definition presheaf_interval_read {P K}
    (f : SimplicialMap K (Map (interval_object (presheaf_interval P)))) :
    SimplicialMap (simplicial_interval_object K) (Map P) :=
    presheaf_tensor_transpose (presheaf_tensor_untranspose f ∘ split_interval P K).

  Definition presheaf_interval_write {P K}
    (f : SimplicialMap (simplicial_interval_object K) (Map P)) :
    SimplicialMap K (Map (interval_object (presheaf_interval P))) :=
    presheaf_tensor_transpose (presheaf_tensor_untranspose f ∘ merge_interval P K).

  Lemma presheaf_interval_read_write_law P K (f : SimplicialMap (simplicial_interval_object K) (Map P)) :
    presheaf_interval_read (presheaf_interval_write f) = f.
  Proof.
    unfold presheaf_interval_read, presheaf_interval_write. rewrite presheaf_tensor_transpose_from_to.
    transitivity (presheaf_tensor_transpose (presheaf_tensor_untranspose f)).
    - f_equal. apply presheaf_map_ext. intros. apply simplicial_map_ext.
      intros n [p [k t]]. reflexivity.
    - apply presheaf_tensor_transpose_to_from.
  Qed.

  Lemma presheaf_interval_write_read_law P K (f : SimplicialMap K (Map (interval_object (presheaf_interval P)))) :
    presheaf_interval_write (presheaf_interval_read f) = f.
  Proof.
    unfold presheaf_interval_read, presheaf_interval_write. rewrite presheaf_tensor_transpose_from_to.
    transitivity (presheaf_tensor_transpose (presheaf_tensor_untranspose f)).
    - f_equal. apply presheaf_map_ext. intros. apply simplicial_map_ext.
      intros n [[p t] k]. reflexivity.
    - apply presheaf_tensor_transpose_to_from.
  Qed.

  Lemma presheaf_untranspose_probe P K L (j : SimplicialMap K L) (f : SimplicialMap L (Map P)) :
    presheaf_tensor_untranspose (simplicial_comp f j) =
    presheaf_tensor_untranspose f ∘ presheaf_tensor_map (id P) j.
  Proof.
    pose proof (presheaf_tensor_transpose_probe j (presheaf_tensor_untranspose f)) as same.
    rewrite presheaf_tensor_transpose_to_from in same.
    rewrite <- same. apply presheaf_tensor_transpose_from_to.
  Qed.

  Lemma presheaf_untranspose_domain P R K (i : Hom P R) (f : SimplicialMap K (Map R)) :
    presheaf_tensor_untranspose (simplicial_comp (presheaf_complex_precompose i) f) =
    presheaf_tensor_untranspose f ∘ presheaf_tensor_map i (simplicial_id K).
  Proof.
    pose proof (presheaf_tensor_transpose_domain i (presheaf_tensor_untranspose f)) as same.
    rewrite presheaf_tensor_transpose_to_from in same.
    rewrite <- same. apply presheaf_tensor_transpose_from_to.
  Qed.

End BoundaryComplex.
