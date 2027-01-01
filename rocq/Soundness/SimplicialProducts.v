(* Cartesian products and the concrete simplicial interval tensor. *)
From Stdlib Require Import Arith.PeanoNat.
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialHorns SimplicialSubsets.

Definition simplicial_product (X Y : SimplicialSet) : SimplicialSet.
Proof.
  refine (Build_SimplicialSet (fun n => (simplices X n * simplices Y n)%type)
    (fun m n f x => (simplex_restrict X f (fst x), simplex_restrict Y f (snd x))) _ _).
  - intros n [x y]. cbn. now rewrite !simplex_restrict_id.
  - intros l m n f g [x y]. cbn. now rewrite !simplex_restrict_comp.
Defined.

Definition simplicial_pair {T X Y : SimplicialSet} (f : SimplicialMap T X) (g : SimplicialMap T Y) :
  SimplicialMap T (simplicial_product X Y).
Proof.
  refine (Build_SimplicialMap T (simplicial_product X Y)
    (fun n x => (simplicial_at f n x, simplicial_at g n x)) _).
  intros. cbn. now rewrite !simplicial_natural.
Defined.

Definition simplicial_first X Y : SimplicialMap (simplicial_product X Y) X.
Proof. refine (Build_SimplicialMap (simplicial_product X Y) X (fun _ x => fst x) _); reflexivity. Defined.

Definition simplicial_second X Y : SimplicialMap (simplicial_product X Y) Y.
Proof. refine (Build_SimplicialMap (simplicial_product X Y) Y (fun _ x => snd x) _); reflexivity. Defined.

Lemma simplicial_first_pair {T X Y} (f : SimplicialMap T X) (g : SimplicialMap T Y) :
  simplicial_comp (simplicial_first X Y) (simplicial_pair f g) = f.
Proof. apply simplicial_map_ext. reflexivity. Qed.

Lemma simplicial_second_pair {T X Y} (f : SimplicialMap T X) (g : SimplicialMap T Y) :
  simplicial_comp (simplicial_second X Y) (simplicial_pair f g) = g.
Proof. apply simplicial_map_ext. reflexivity. Qed.

Lemma simplicial_product_ext {T X Y} (f g : SimplicialMap T (simplicial_product X Y)) :
  simplicial_comp (simplicial_first X Y) f = simplicial_comp (simplicial_first X Y) g ->
  simplicial_comp (simplicial_second X Y) f = simplicial_comp (simplicial_second X Y) g -> f = g.
Proof.
  intros first second. apply simplicial_map_ext. intros n x.
  pose proof (f_equal (fun u => simplicial_at u n x) first) as Hfirst.
  pose proof (f_equal (fun u => simplicial_at u n x) second) as Hsecond.
  change (fst (simplicial_at f n x) = fst (simplicial_at g n x)) in Hfirst.
  change (snd (simplicial_at f n x) = snd (simplicial_at g n x)) in Hsecond.
  now apply injective_projections.
Qed.

Definition simplicial_interval_object X := simplicial_product X (standard_simplex 1).
Definition simplicial_interval_end_map X (last : bool) : SimplicialMap X (simplicial_interval_object X) :=
  simplicial_pair (simplicial_id X)
    (simplicial_comp (if last then standard_interval_end else standard_interval_start) (simplicial_terminal X)).

Definition simplicial_interval (X : SimplicialSet) : @MappingInterval simplicial_category X.
Proof.
  refine (@Build_MappingInterval simplicial_category X (simplicial_interval_object X)
    (simplicial_interval_end_map X false) (simplicial_interval_end_map X true)
    (simplicial_first X (standard_simplex 1)) _ _);
    apply simplicial_first_pair.
Defined.

Definition simplicial_interval_map {X Y} (f : SimplicialMap X Y) :
  SimplicialMap (simplicial_interval_object X) (simplicial_interval_object Y) :=
  simplicial_pair (simplicial_comp f (simplicial_first X (standard_simplex 1)))
    (simplicial_second X (standard_simplex 1)).

Lemma simplicial_interval_end_natural {X Y} (f : SimplicialMap X Y) b :
  simplicial_comp (simplicial_interval_end_map Y b) f =
  simplicial_comp (simplicial_interval_map f) (simplicial_interval_end_map X b).
Proof. apply simplicial_map_ext. intros. destruct b; reflexivity. Qed.

Definition simplicial_interval_constant n (b : bool) : SimplexMap n 1 :=
  simplicial_at (if b then standard_interval_end else standard_interval_start) n
    (simplicial_at (simplicial_terminal (standard_simplex n)) n (simplex_id n)).

Lemma simplicial_interval_constant_restrict m n (f : SimplexMap m n) b :
  simplex_comp (simplicial_interval_constant n b) f = simplicial_interval_constant m b.
Proof. destruct b; apply simplex_map_ext; reflexivity. Qed.

Lemma simplicial_interval_end_at X n (x : simplices X n) b :
  simplicial_at (simplicial_interval_end_map X b) n x = (x, simplicial_interval_constant n b).
Proof. destruct b; reflexivity. Qed.

Lemma simplicial_interval_constants_distinct n :
  simplicial_interval_constant n false <> simplicial_interval_constant n true.
Proof.
  intros equal.
  apply (f_equal (fun f => proj1_sig (simplex_at f (exist _ n (le_n n))))) in equal.
  discriminate.
Qed.

Lemma simplicial_interval_constant_at n b (x : SimplexVertex n) :
  proj1_sig (simplex_at (simplicial_interval_constant n b) x) = if b then 1 else 0.
Proof. destruct b; reflexivity. Qed.

Definition simplicial_interval_end_dec n (a : SimplexMap n 1) b :
  {a = simplicial_interval_constant n b} + {a <> simplicial_interval_constant n b}.
Proof.
  pose (x := (if b then exist (fun k => k <= n) 0 (Nat.le_0_l n)
    else exist (fun k => k <= n) n (Nat.le_refl n))).
  destruct (Nat.eq_dec (proj1_sig (simplex_at a x)) (if b then 1 else 0)) as [same | different].
  - left. apply simplex_map_ext. intros y. apply simplex_vertex_ext.
    rewrite simplicial_interval_constant_at.
    destruct b.
    + pose proof (simplex_monotone a x y (Nat.le_0_l _)) as lower.
      rewrite same in lower. apply Nat.le_antisymm; [exact (proj2_sig (simplex_at a y))|exact lower].
    + pose proof (simplex_monotone a y x (proj2_sig y)) as upper.
      rewrite same in upper. apply Nat.le_antisymm; [exact upper|apply Nat.le_0_l].
  - right. intros equal. apply different. now rewrite equal, simplicial_interval_constant_at.
Defined.

Lemma simplicial_interval_zero_is_end (a : SimplexMap 0 1) :
  exists b, a = simplicial_interval_constant 0 b.
Proof.
  destruct (standard_interval_vertices (simplex_to_map (standard_simplex 1) 0 a)) as [start | finish].
  - exists false. apply (f_equal (map_to_simplex (standard_simplex 1) 0)) in start.
    now rewrite simplex_to_map_to_simplex in start.
  - exists true. apply (f_equal (map_to_simplex (standard_simplex 1) 0)) in finish.
    now rewrite simplex_to_map_to_simplex in finish.
Qed.

Lemma simplicial_interval_vertex X
  (v : SimplicialMap (standard_simplex 0) (simplicial_interval_object X)) :
  exists b (u : SimplicialMap (standard_simplex 0) X), v = simplicial_comp (simplicial_interval_end_map X b) u.
Proof.
  destruct (map_to_simplex _ _ v) as [x a] eqn:read.
  destruct (simplicial_interval_zero_is_end a) as [b ->].
  exists b, (simplex_to_map X 0 x).
  transitivity (simplex_to_map (simplicial_interval_object X) 0 (map_to_simplex _ _ v)).
  - symmetry. apply map_to_simplex_to_map.
  - rewrite read, <- simplicial_interval_end_at. symmetry. apply simplicial_map_on_vertex.
Qed.
