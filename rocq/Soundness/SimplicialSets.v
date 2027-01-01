(* The simplex category and contravariant set-valued diagrams on it.
   H.2 supplies function extensionality and proof irrelevance. *)
From Stdlib Require Import Arith.PeanoNat Logic.FunctionalExtensionality Logic.ProofIrrelevance.
From CaTTExp.Soundness Require Import ShapeMappingHorn.

Definition SimplexVertex n := { k : nat | k <= n }.

Lemma simplex_vertex_ext n (x y : SimplexVertex n) :
  proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as [x HX], y as [y HY]; cbn. intros ->.
  f_equal; apply proof_irrelevance.
Qed.

Record SimplexMap m n := {
  simplex_at : SimplexVertex m -> SimplexVertex n;
  simplex_monotone : forall x y, proj1_sig x <= proj1_sig y ->
    proj1_sig (simplex_at x) <= proj1_sig (simplex_at y);
}.

Arguments simplex_at {_ _} _ _.
Arguments simplex_monotone {_ _} _ _ _ _.

Lemma simplex_map_ext m n (f g : SimplexMap m n) :
  (forall x, simplex_at f x = simplex_at g x) -> f = g.
Proof.
  destruct f, g. cbn. intros same.
  apply functional_extensionality in same. subst. f_equal; apply proof_irrelevance.
Qed.

Definition simplex_id n : SimplexMap n n :=
  {| simplex_at := fun x => x; simplex_monotone := fun _ _ h => h |}.

Definition simplex_comp {l m n} (f : SimplexMap m n) (g : SimplexMap l m) : SimplexMap l n :=
  {| simplex_at := fun x => simplex_at f (simplex_at g x);
     simplex_monotone := fun x y h =>
       simplex_monotone f _ _ (simplex_monotone g x y h) |}.

Lemma simplex_comp_id_right m n (f : SimplexMap m n) : simplex_comp f (simplex_id m) = f.
Proof. apply simplex_map_ext. reflexivity. Qed.

Lemma simplex_comp_id_left m n (f : SimplexMap m n) : simplex_comp (simplex_id n) f = f.
Proof. apply simplex_map_ext. reflexivity. Qed.

Lemma simplex_comp_assoc k l m n (f : SimplexMap m n) (g : SimplexMap l m) (h : SimplexMap k l) :
  simplex_comp f (simplex_comp g h) = simplex_comp (simplex_comp f g) h.
Proof. apply simplex_map_ext. reflexivity. Qed.

Record SimplicialSet := {
  simplices : nat -> Type;
  simplex_restrict : forall {m n}, SimplexMap m n -> simplices n -> simplices m;
  simplex_restrict_id : forall n x, simplex_restrict (simplex_id n) x = x;
  simplex_restrict_comp : forall l m n (f : SimplexMap m n) (g : SimplexMap l m) x,
    simplex_restrict (simplex_comp f g) x = simplex_restrict g (simplex_restrict f x);
}.

Arguments simplex_restrict _ {_ _} _ _.

Record SimplicialMap (X Y : SimplicialSet) := {
  simplicial_at : forall n, simplices X n -> simplices Y n;
  simplicial_natural : forall m n (f : SimplexMap m n) x,
    simplicial_at m (simplex_restrict X f x) = simplex_restrict Y f (simplicial_at n x);
}.

Arguments simplicial_at {_ _} _ _ _.
Arguments simplicial_natural {_ _} _ {_ _} _ _.

Lemma simplicial_map_ext X Y (f g : SimplicialMap X Y) :
  (forall n x, simplicial_at f n x = simplicial_at g n x) -> f = g.
Proof.
  destruct f, g. cbn. intros same.
  assert (equal : simplicial_at0 = simplicial_at1).
  { apply functional_extensionality_dep. intros n. now apply functional_extensionality. }
  subst. f_equal; apply proof_irrelevance.
Qed.

Definition simplicial_id X : SimplicialMap X X :=
  {| simplicial_at := fun _ x => x; simplicial_natural := fun _ _ _ _ => eq_refl |}.

Definition simplicial_comp {X Y Z} (f : SimplicialMap Y Z) (g : SimplicialMap X Y) : SimplicialMap X Z.
Proof.
  refine {| simplicial_at := fun n x => simplicial_at f n (simplicial_at g n x) |}.
  intros m n a x. now rewrite !simplicial_natural.
Defined.

Definition simplicial_category : MappingCategory.
Proof.
  refine {| mapping_object := SimplicialSet; mapping_hom := SimplicialMap;
    mapping_id := simplicial_id; mapping_comp := @simplicial_comp |};
    intros; apply simplicial_map_ext; reflexivity.
Defined.

Definition standard_simplex (n : nat) : SimplicialSet.
Proof.
  refine {| simplices := fun m => SimplexMap m n;
    simplex_restrict := fun m l f g => simplex_comp g f |}.
  - intros. apply simplex_comp_id_right.
  - intros. apply simplex_comp_assoc.
Defined.

Definition simplex_to_map X n (x : simplices X n) : SimplicialMap (standard_simplex n) X.
Proof.
  refine (Build_SimplicialMap (standard_simplex n) X (fun m f => simplex_restrict X f x) _).
  intros. apply simplex_restrict_comp.
Defined.

Definition map_to_simplex X n (f : SimplicialMap (standard_simplex n) X) : simplices X n :=
  simplicial_at f n (simplex_id n).

Lemma simplex_to_map_to_simplex X n (x : simplices X n) :
  map_to_simplex X n (simplex_to_map X n x) = x.
Proof. apply simplex_restrict_id. Qed.

Lemma map_to_simplex_to_map X n (f : SimplicialMap (standard_simplex n) X) :
  simplex_to_map X n (map_to_simplex X n f) = f.
Proof.
  apply simplicial_map_ext. intros m a.
  pose proof (simplicial_natural f a (simplex_id n)) as equal.
  cbn in equal. now rewrite simplex_comp_id_left in equal.
Qed.

Definition simplex_zero : SimplexVertex 0 := exist _ 0 (Nat.le_refl 0).

Definition simplex_vertex_map n (v : SimplexVertex n) : SimplexMap 0 n :=
  {| simplex_at := fun _ => v; simplex_monotone := fun _ _ _ => Nat.le_refl _ |}.

Local Definition simplex_to_zero n : SimplexMap n 0 :=
  {| simplex_at := fun _ => simplex_zero; simplex_monotone := fun _ _ _ => Nat.le_refl _ |}.

Local Lemma simplex_to_zero_unique n (f : SimplexMap n 0) : f = simplex_to_zero n.
Proof.
  apply simplex_map_ext. intros x. apply simplex_vertex_ext.
  cbn. apply Nat.le_0_r. exact (proj2_sig (simplex_at f x)).
Qed.

Definition simplicial_terminal X : SimplicialMap X (standard_simplex 0).
Proof.
  refine (Build_SimplicialMap X (standard_simplex 0) (fun n _ => simplex_to_zero n) _).
  intros. symmetry. apply simplex_to_zero_unique.
Defined.

Lemma simplicial_terminal_unique X (f : SimplicialMap X (standard_simplex 0)) :
  f = simplicial_terminal X.
Proof. apply simplicial_map_ext. intros. apply simplex_to_zero_unique. Qed.
