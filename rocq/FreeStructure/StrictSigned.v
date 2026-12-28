From Stdlib Require Import Lists.List Sorting.Permutation ZArith Lia.
From CaTTExp.FreeStructure Require Import GraySupport StrictCell StrictSubstitution.
Import ListNotations.

Definition signed := (bag * bag)%type.
Definition coefficient (X : signed) w :=
  (Z.of_nat (count_occ tuple_eq_dec (fst X) w) -
   Z.of_nat (count_occ tuple_eq_dec (snd X) w))%Z.
Definition signed_eq (X Y : signed) := forall w, coefficient X w = coefficient Y w.
Definition signed_add (X Y : signed) : signed := (fst X ++ fst Y, snd X ++ snd Y).
Definition signed_reverse (X : signed) : signed := (snd X, fst X).
Definition signed_map (F : tuple -> bag) (X : signed) : signed :=
  (flat_map F (fst X), flat_map F (snd X)).
Definition signed_left (X : signed) Y : signed :=
  (product_support (fst X) Y, product_support (snd X) Y).
Definition signed_right X (Y : signed) : signed :=
  (product_support X (fst Y), product_support X (snd Y)).

Lemma signed_sym X Y : signed_eq X Y -> signed_eq Y X.
Proof. intros equal w. symmetry. apply equal. Qed.

Lemma signed_trans X Y Z : signed_eq X Y -> signed_eq Y Z -> signed_eq X Z.
Proof. intros left right w. now rewrite left, right. Qed.

Lemma signed_balance X Y :
  signed_eq X Y <-> bag_eq (fst X ++ snd Y) (snd X ++ fst Y).
Proof.
  unfold signed_eq, coefficient. rewrite bag_counts.
  split; intros equal w; specialize (equal w); rewrite !count_occ_app in *; lia.
Qed.

Lemma signed_components X Y :
  bag_eq (fst X) (fst Y) -> bag_eq (snd X) (snd Y) -> signed_eq X Y.
Proof.
  rewrite !bag_counts. intros left right w. unfold coefficient. now rewrite left, right.
Qed.

Lemma signed_add_congr X X' Y Y' :
  signed_eq X X' -> signed_eq Y Y' -> signed_eq (signed_add X Y) (signed_add X' Y').
Proof.
  intros left right w. specialize (left w). specialize (right w).
  unfold coefficient, signed_add in *. cbn. rewrite !count_occ_app. lia.
Qed.

Lemma signed_reverse_congr X Y :
  signed_eq X Y -> signed_eq (signed_reverse X) (signed_reverse Y).
Proof.
  intros equal w. specialize (equal w). unfold coefficient, signed_reverse in *. cbn. lia.
Qed.

Lemma signed_map_congr F X Y : signed_eq X Y -> signed_eq (signed_map F X) (signed_map F Y).
Proof.
  rewrite !signed_balance. intros equal. apply (bag_map_congr F) in equal.
  now rewrite !flat_map_app in equal.
Qed.

Lemma product_app_left X Y Z :
  product_support (X ++ Y) Z = product_support X Z ++ product_support Y Z.
Proof. apply flat_map_app. Qed.

Lemma product_app_right X Y Z :
  bag_eq (product_support X (Y ++ Z)) (product_support X Y ++ product_support X Z).
Proof.
  unfold product_support.
  transitivity (flat_map (fun w => map (app w) Y ++ map (app w) Z) X).
  - apply flat_map_pointwise. intros w. now rewrite map_app.
  - apply flat_map_sum.
Qed.

Lemma signed_left_congr X Y Z : signed_eq X Y -> signed_eq (signed_left X Z) (signed_left Y Z).
Proof.
  rewrite !signed_balance. intros equal.
  apply (product_left_congr _ _ Z) in equal.
  now rewrite !product_app_left in equal.
Qed.

Lemma signed_right_congr X Y Z : signed_eq Y Z -> signed_eq (signed_right X Y) (signed_right X Z).
Proof.
  rewrite !signed_balance. intros equal. cbn.
  transitivity (product_support X (fst Y ++ snd Z)); [symmetry; apply product_app_right|].
  transitivity (product_support X (snd Y ++ fst Z)); [now apply product_right_congr|].
  apply product_app_right.
Qed.

Lemma signed_map_add F X Y :
  signed_map F (signed_add X Y) = signed_add (signed_map F X) (signed_map F Y).
Proof. unfold signed_map, signed_add. cbn. now rewrite !flat_map_app. Qed.

Lemma signed_map_left tops X Y :
  signed_eq (signed_map (image_tuple tops) (signed_left X Y))
            (signed_left (signed_map (image_tuple tops) X) (image_support tops Y)).
Proof. apply signed_components; apply image_product. Qed.

Lemma signed_map_right tops X Y :
  signed_eq (signed_map (image_tuple tops) (signed_right X Y))
            (signed_right (image_support tops X) (signed_map (image_tuple tops) Y)).
Proof. apply signed_components; apply image_product. Qed.
