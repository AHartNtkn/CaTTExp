(* Levelwise sub-simplicial sets, including strict fibers and full
   subcomplexes on selected vertices. *)
From Stdlib Require Import Logic.ProofIrrelevance.
From CaTTExp.Soundness Require Import SimplicialSets.

Section Subset.
  Context {X : SimplicialSet} (member : forall n, simplices X n -> Prop)
    (stable : forall m n (f : SimplexMap m n) x, member n x ->
      member m (simplex_restrict X f x)).

  Definition simplicial_subset : SimplicialSet.
  Proof.
    refine (Build_SimplicialSet (fun n => {x : simplices X n | member n x})
      (fun m n f x => exist _ (simplex_restrict X f (proj1_sig x)) (stable m n f _ (proj2_sig x))) _ _).
    - intros n [x hx]. cbn. apply subset_eq_compat. apply simplex_restrict_id.
    - intros l m n f g [x hx]. cbn. apply subset_eq_compat. apply simplex_restrict_comp.
  Defined.

  Lemma simplicial_subset_element_ext n (x y : simplices simplicial_subset n) :
    proj1_sig x = proj1_sig y -> x = y.
  Proof. destruct x, y. apply subset_eq_compat. Qed.

  Definition simplicial_subset_inclusion : SimplicialMap simplicial_subset X.
  Proof.
    refine (Build_SimplicialMap simplicial_subset X (fun n x => proj1_sig x) _).
    reflexivity.
  Defined.

  Lemma simplicial_subset_inclusion_monic T (f g : SimplicialMap T simplicial_subset) :
    simplicial_comp simplicial_subset_inclusion f = simplicial_comp simplicial_subset_inclusion g -> f = g.
  Proof.
    intros equal. apply simplicial_map_ext. intros n x.
    apply simplicial_subset_element_ext. exact (f_equal (fun u => simplicial_at u n x) equal).
  Qed.

  Definition simplicial_subset_factor {T} (f : SimplicialMap T X)
    (factors : forall n x, member n (simplicial_at f n x)) : SimplicialMap T simplicial_subset.
  Proof.
    refine (Build_SimplicialMap T simplicial_subset
      (fun n x => exist _ (simplicial_at f n x) (factors n x)) _).
    intros. apply subset_eq_compat. apply simplicial_natural.
  Defined.

  Lemma simplicial_subset_factor_commutes T (f : SimplicialMap T X) factors :
    simplicial_comp simplicial_subset_inclusion (simplicial_subset_factor f factors) = f.
  Proof. apply simplicial_map_ext. reflexivity. Qed.
End Subset.

Definition simplicial_vertex {X : SimplicialSet} n (f : SimplexMap 0 n) (x : simplices X n) :=
  simplex_restrict X f x.

Lemma simplicial_full_membership_stable {X : SimplicialSet} (member : simplices X 0 -> Prop)
  m n (f : SimplexMap m n) x :
  (forall a : SimplexMap 0 n, member (simplicial_vertex n a x)) ->
  forall b : SimplexMap 0 m, member (simplicial_vertex m b (simplex_restrict X f x)).
Proof.
  intros all b. unfold simplicial_vertex. rewrite <- simplex_restrict_comp. apply all.
Qed.

Definition simplicial_full_subset {X : SimplicialSet} (member : simplices X 0 -> Prop) :=
  simplicial_subset (fun n x => forall a, member (simplicial_vertex n a x))
    (simplicial_full_membership_stable member).

Section Equalizer.
  Context {X Y : SimplicialSet} (p q : SimplicialMap X Y).
  Local Definition same n x := simplicial_at p n x = simplicial_at q n x.

  Local Lemma same_stable m n (f : SimplexMap m n) x :
    same n x -> same m (simplex_restrict X f x).
  Proof. unfold same. intros equal. now rewrite !simplicial_natural, equal. Qed.

  Definition simplicial_equalizer := simplicial_subset same same_stable.
  Definition simplicial_equalizer_inclusion := simplicial_subset_inclusion same same_stable.

  Lemma simplicial_equalizer_commutes :
    simplicial_comp p simplicial_equalizer_inclusion =
    simplicial_comp q simplicial_equalizer_inclusion.
  Proof. apply simplicial_map_ext. intros n [x equal]. exact equal. Qed.

  Lemma simplicial_equalizer_monic T (f g : SimplicialMap T simplicial_equalizer) :
    simplicial_comp simplicial_equalizer_inclusion f = simplicial_comp simplicial_equalizer_inclusion g -> f = g.
  Proof. apply simplicial_subset_inclusion_monic. Qed.

  Theorem simplicial_equalizer_factor T (f : SimplicialMap T X) :
    simplicial_comp p f = simplicial_comp q f ->
    {g : SimplicialMap T simplicial_equalizer | simplicial_comp simplicial_equalizer_inclusion g = f}.
  Proof.
    intros equal.
    assert (factors : forall n x, same n (simplicial_at f n x)).
    { intros n x. exact (f_equal (fun u => simplicial_at u n x) equal). }
    exists (simplicial_subset_factor same same_stable f factors).
    apply simplicial_subset_factor_commutes.
  Qed.
End Equalizer.

Lemma simplicial_map_on_vertex {X Y} (f : SimplicialMap X Y) x :
  simplicial_comp f (simplex_to_map X 0 x) = simplex_to_map Y 0 (simplicial_at f 0 x).
Proof. apply simplicial_map_ext. intros. apply simplicial_natural. Qed.
