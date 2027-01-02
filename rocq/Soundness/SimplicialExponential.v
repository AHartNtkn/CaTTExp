(* The simplicial exponential with a fixed domain, written so its
   transpose has the parameter in the first factor of the product. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialProducts.

Definition simplicial_exponential (K X : SimplicialSet) : SimplicialSet.
Proof.
  refine (Build_SimplicialSet (fun n => SimplicialMap (simplicial_product (standard_simplex n) K) X)
    (fun m n a f => simplicial_comp f (simplicial_pair
      (simplicial_comp (simplex_to_map (standard_simplex n) m a)
        (simplicial_first (standard_simplex m) K)) (simplicial_second (standard_simplex m) K))) _ _).
  - intros n f. apply simplicial_map_ext. intros m [a k].
    cbn. now rewrite simplex_comp_id_left.
  - intros l m n a b f. apply simplicial_map_ext. intros k [c x].
    cbn. now rewrite simplex_comp_assoc.
Defined.

Definition simplicial_exponential_map K {X Y} (h : SimplicialMap X Y) :
  SimplicialMap (simplicial_exponential K X) (simplicial_exponential K Y).
Proof.
  refine (Build_SimplicialMap (simplicial_exponential K X) (simplicial_exponential K Y) (fun n f => simplicial_comp h f) _).
  intros. apply simplicial_map_ext. reflexivity.
Defined.

Definition simplicial_exponential_read {A K X} (f : SimplicialMap (simplicial_product A K) X) :
  SimplicialMap A (simplicial_exponential K X).
Proof.
  refine (Build_SimplicialMap A (simplicial_exponential K X) (fun n a => simplicial_comp f (simplicial_pair
    (simplicial_comp (simplex_to_map A n a) (simplicial_first (standard_simplex n) K))
    (simplicial_second (standard_simplex n) K))) _).
  intros m n g a. apply simplicial_map_ext. intros l [b k].
  cbn. now rewrite simplex_restrict_comp.
Defined.

Definition simplicial_exponential_write {A K X} (f : SimplicialMap A (simplicial_exponential K X)) :
  SimplicialMap (simplicial_product A K) X.
Proof.
  refine (Build_SimplicialMap (simplicial_product A K) X
    (fun n x => simplicial_at (simplicial_at f n (fst x)) n (simplex_id n, snd x)) _).
  intros m n g [a k].
  pose proof (simplicial_natural f g a) as natural.
  cbn in *. rewrite natural. cbn. rewrite simplex_comp_id_right.
  pose proof (simplicial_natural (simplicial_at f n a) g (simplex_id n, k)) as read.
  cbn in read. now rewrite simplex_comp_id_left in read.
Defined.

Lemma simplicial_exponential_write_read {A K X} (f : SimplicialMap (simplicial_product A K) X) :
  simplicial_exponential_write (simplicial_exponential_read f) = f.
Proof.
  apply simplicial_map_ext. intros n [a k]. cbn. now rewrite simplex_restrict_id.
Qed.

Lemma simplicial_exponential_read_write {A K X} (f : SimplicialMap A (simplicial_exponential K X)) :
  simplicial_exponential_read (simplicial_exponential_write f) = f.
Proof.
  apply simplicial_map_ext. intros n a. apply simplicial_map_ext. intros m [g k].
  cbn. pose proof (simplicial_natural f g a) as natural. cbn in natural.
  rewrite natural. cbn. now rewrite simplex_comp_id_right.
Qed.
