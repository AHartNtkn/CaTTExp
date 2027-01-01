(* Representable disks in simplicial presheaves. The actual planar site
   determines which object D represents each disk. *)
From CaTTExp.Soundness Require Import SimplicialSets SimplicialPresheaves SimplicialPresheafComplexes.
From Stdlib Require Import Arith.PeanoNat.

Definition discrete_simplicial_set (A : Type) : SimplicialSet :=
  Build_SimplicialSet (fun _ => A) (fun _ _ _ x => x)
    (fun _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl).

Definition discrete_simplicial_map {A B : Type} (f : A -> B) :
  SimplicialMap (discrete_simplicial_set A) (discrete_simplicial_set B) :=
  Build_SimplicialMap (discrete_simplicial_set A) (discrete_simplicial_set B) (fun _ x => f x) (fun _ _ _ _ => eq_refl).

Local Lemma simplex_maps_to_zero_equal n (a b : SimplexMap n 0) : a = b.
Proof.
  apply simplex_map_ext. intros x. apply simplex_vertex_ext.
  now rewrite (proj1 (Nat.le_0_r _) (proj2_sig (simplex_at a x))),
    (proj1 (Nat.le_0_r _) (proj2_sig (simplex_at b x))).
Qed.

Section Representable.
  Context {S : PresheafSite} (D : site_object S).

  Definition representable_presheaf : SimplicialPresheaf S.
  Proof.
    refine (Build_SimplicialPresheaf S (fun X => discrete_simplicial_set (site_map S X D))
      (fun X Y a => discrete_simplicial_map (fun b : site_map S Y D => site_compose b a)) _ _).
    - intros. apply simplicial_map_ext. intros. apply site_compose_id_right.
    - intros. apply simplicial_map_ext. intros. apply site_compose_assoc.
  Defined.

  Definition representable_vertex {P : SimplicialPresheaf S}
    (f : SimplicialPresheafMap S representable_presheaf P) : simplices (presheaf_value P D) 0 :=
    simplicial_at (presheaf_map_at f D) 0 (site_identity S D).

  Definition representable_from_vertex {P : SimplicialPresheaf S}
    (x : simplices (presheaf_value P D) 0) : SimplicialPresheafMap S representable_presheaf P.
  Proof.
    unshelve refine (Build_SimplicialPresheafMap S representable_presheaf P (fun X =>
      Build_SimplicialMap (presheaf_value representable_presheaf X) (presheaf_value P X)
        (fun n a => simplicial_at
          (simplex_to_map (presheaf_value P X) 0 (simplicial_at (presheaf_restrict P a) 0 x))
          n (simplicial_at (simplicial_terminal (standard_simplex n)) n (simplex_id n))) _) _).
    - intros m n a b. cbn.
      rewrite <- simplex_restrict_comp.
      f_equal.
    - intros X Y a. apply simplicial_map_ext. intros n b. cbn.
      rewrite (presheaf_restrict_comp S P _ _ _ b a). cbn.
      symmetry. apply simplicial_natural.
  Defined.

  Lemma representable_vertex_round_trip {P : SimplicialPresheaf S}
    (x : simplices (presheaf_value P D) 0) :
    representable_vertex (representable_from_vertex x) = x.
  Proof.
    unfold representable_vertex. cbn.
    rewrite (presheaf_restrict_id S P D). cbn.
    change (simplex_restrict (presheaf_value P D)
      (simplicial_at (simplicial_terminal (standard_simplex 0)) 0 (simplex_id 0)) x = x).
    replace (simplicial_at (simplicial_terminal (standard_simplex 0)) 0 (simplex_id 0))
      with (simplex_id 0) by apply simplex_maps_to_zero_equal.
    apply simplex_restrict_id.
  Qed.

  Lemma representable_map_round_trip {P : SimplicialPresheaf S}
    (f : SimplicialPresheafMap S representable_presheaf P) :
    representable_from_vertex (representable_vertex f) = f.
  Proof.
    apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros n a.
    unfold representable_vertex. cbn.
    pose proof (f_equal (fun u : SimplicialMap (presheaf_value representable_presheaf D) (presheaf_value P X) =>
        simplicial_at u 0 (site_identity S D))
      (presheaf_map_natural f a)) as site_natural.
    cbn in site_natural. rewrite site_compose_id_left in site_natural.
    rewrite <- site_natural.
    symmetry. exact (simplicial_natural (presheaf_map_at f X)
      (simplicial_at (simplicial_terminal (standard_simplex n)) n (simplex_id n)) a).
  Qed.
End Representable.


Section RepresentableComplex.
  Context {S : PresheafSite} (D : site_object S) (P : SimplicialPresheaf S).
  Local Abbreviation Y := (representable_presheaf D).
  Local Abbreviation Map := (presheaf_complex Y P).

  Definition representable_complex_read : SimplicialMap Map (presheaf_value P D).
  Proof.
    refine (Build_SimplicialMap Map (presheaf_value P D)
      (fun n g => simplicial_at (presheaf_map_at g D) n (site_identity S D, simplex_id n)) _).
    intros m n a g.
    cbn. rewrite simplex_comp_id_right.
    pose proof (simplicial_natural (presheaf_map_at g D) a (site_identity S D, simplex_id n)) as read.
    cbn in read. now rewrite simplex_comp_id_left in read.
  Defined.

  Local Definition representable_simplex n (p : simplices (presheaf_value P D) n) :
    simplices Map n.
  Proof.
    unshelve refine (Build_SimplicialPresheafMap S (presheaf_tensor S Y (standard_simplex n)) P
      (fun X => Build_SimplicialMap (presheaf_value (presheaf_tensor S Y (standard_simplex n)) X)
        (presheaf_value P X)
        (fun m q => simplex_restrict (presheaf_value P X) (snd q)
          (simplicial_at (presheaf_restrict P (fst q)) n p)) _) _).
    - intros l m a [f b]. cbn. apply simplex_restrict_comp.
    - intros X Z a. apply simplicial_map_ext. intros m [f b]. cbn.
      rewrite (presheaf_restrict_comp S P _ _ _ f a). cbn.
      symmetry. apply simplicial_natural.
  Defined.

  Definition representable_complex_write : SimplicialMap (presheaf_value P D) Map.
  Proof.
    refine (Build_SimplicialMap (presheaf_value P D) Map representable_simplex _).
    intros m n a p. apply presheaf_map_ext. intros X. apply simplicial_map_ext. intros l [f b]. cbn.
    now rewrite simplicial_natural, <- simplex_restrict_comp.
  Defined.

  Lemma representable_complex_read_write :
    simplicial_comp representable_complex_read representable_complex_write = simplicial_id (presheaf_value P D).
  Proof.
    apply simplicial_map_ext. intros n x. cbn.
    rewrite presheaf_restrict_id. apply simplex_restrict_id.
  Qed.

  Lemma representable_complex_write_read :
    simplicial_comp representable_complex_write representable_complex_read = simplicial_id Map.
  Proof.
    apply simplicial_map_ext. intros n g. apply presheaf_map_ext. intros X.
    apply simplicial_map_ext. intros m [f a]. cbn.
    pose proof (f_equal (fun u : SimplicialMap
        (presheaf_value (presheaf_tensor S Y (standard_simplex n)) D) (presheaf_value P X) =>
        simplicial_at u n (site_identity S D, simplex_id n))
      (presheaf_map_natural g f)) as site_natural.
    cbn in site_natural. rewrite site_compose_id_left in site_natural.
    rewrite <- site_natural.
    pose proof (simplicial_natural (presheaf_map_at g X) a (f, simplex_id n)) as read.
    cbn in read. rewrite simplex_comp_id_left in read. symmetry. exact read.
  Qed.
End RepresentableComplex.
