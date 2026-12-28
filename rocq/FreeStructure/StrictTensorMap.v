From Stdlib Require Import Arith.PeanoNat Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictSubstitution StrictTensor StrictSigned.
Import ListNotations.

Lemma product_forall (P Q R : tuple -> Prop) X Y :
  Forall P X -> Forall Q Y ->
  (forall x y, P x -> Q y -> R (x ++ y)) ->
  Forall R (product_support X Y).
Proof.
  intros left right combine. induction left as [|x X valid rest IH]; [constructor|].
  cbn [product_support flat_map]. apply Forall_app. split; [|exact IH].
  apply Forall_forall. intros z found. apply in_map_iff in found as (y & <- & found).
  apply combine; [exact valid|]. exact (proj1 (Forall_forall Q Y) right y found).
Qed.

Section TensorMap.
Context {K L : Type}.
Context (D : Ctx K) (G : Ctx L) (vertices : nat -> nat) (tops : list bag).

Hypothesis generator_basis : forall i x y,
  variable_endpoints D i = Some (x, y) ->
  Forall (tensor_basis G (vertices x) (vertices y) (hom_degree D i)) (nth i tops []).

Theorem tensor_map_basis x y k w :
  tensor_basis D x y k w ->
  Forall (tensor_basis G (vertices x) (vertices y) k) (image_tuple tops w).
Proof.
  revert x y k. induction w as [|i w IH]; intros x y k [composes graded].
  - cbn [composable degree] in *. subst y k. repeat constructor.
  - destruct composes as (z & ends & rest).
    cbn [degree] in graded. subst k.
    cbn [image_tuple]. eapply product_forall.
    + exact (generator_basis i x z ends).
    + apply (IH z y (degree D w)). now split.
    + intros a b left right. eapply tensor_basis_app; eassumption.
Qed.

Lemma product_singleton X Y :
  (exists a, bag_eq X [a]) -> (exists b, bag_eq Y [b]) ->
  exists w, bag_eq (product_support X Y) [w].
Proof.
  intros [a left] [b right]. exists (a ++ b).
  transitivity (product_support [a] Y); [now apply product_left_congr|].
  exact (product_right_congr [a] Y [b] right).
Qed.

Hypothesis generator_unit : forall i x y,
  variable_endpoints D i = Some (x, y) -> hom_degree D i = 0 ->
  exists w, bag_eq (nth i tops []) [w].

Theorem tensor_map_unit x y w :
  tensor_basis D x y 0 w -> exists w', bag_eq (image_tuple tops w) [w'].
Proof.
  revert x y. induction w as [|i w IH]; intros x y [composes graded].
  - exists []. reflexivity.
  - destruct composes as (z & ends & rest).
    cbn [degree] in graded. apply Nat.eq_add_0 in graded as [head tail].
    cbn [image_tuple]. apply product_singleton.
    + exact (generator_unit i x z ends head).
    + apply (IH z y). now split.
Qed.

End TensorMap.

Section TensorBoundaryMap.
Context {K : Type} (G : Ctx K).

Definition signed_boundary X := (linear_boundary G true X, linear_boundary G false X).
Definition orient k (X : signed) := if flip k true then X else signed_reverse X.

Lemma orient_congr k X Y : signed_eq X Y -> signed_eq (orient k X) (orient k Y).
Proof. unfold orient. destruct (flip k true); [auto|apply signed_reverse_congr]. Qed.

Lemma orient_map F k X : signed_map F (orient k X) = orient k (signed_map F X).
Proof. unfold orient. now destruct (flip k true). Qed.

Lemma signed_boundary_product k X Y :
  Forall (fun x => degree G x = k) X ->
  signed_eq (signed_boundary (product_support X Y))
    (signed_add (signed_left (signed_boundary X) Y)
                (signed_right X (orient k (signed_boundary Y)))).
Proof.
  intros degree_X. apply signed_components.
  - pose proof (boundary_product G true k X Y degree_X) as pos.
    unfold signed_boundary, signed_add, signed_left, signed_right, orient. cbn.
    destruct (flip k true) eqn:sign; exact pos.
  - pose proof (boundary_product G false k X Y degree_X) as neg.
    assert (signs : flip k false = negb (flip k true)) by apply (flip_not k true).
    unfold signed_boundary, signed_add, signed_left, signed_right, orient. cbn.
    rewrite signs in neg. destruct (flip k true) eqn:sign; exact neg.
Qed.

End TensorBoundaryMap.

Section TensorChainMap.
Context {K L : Type} (D : Ctx K) (G : Ctx L) (vertices : nat -> nat) (tops : list bag).
Local Abbreviation F := (image_tuple tops).

Hypothesis generator_basis : forall i x y,
  variable_endpoints D i = Some (x, y) ->
  Forall (tensor_basis G (vertices x) (vertices y) (hom_degree D i)) (nth i tops []).

Hypothesis generator_boundary : forall i x y,
  variable_endpoints D i = Some (x, y) ->
  signed_eq (signed_boundary G (F [i]))
            (signed_map F (signed_boundary D [[i]])).

Lemma singleton_image w : image_support tops [w] = F w.
Proof. unfold image_support. cbn [flat_map]. apply app_nil_r. Qed.

Theorem tensor_map_boundary x y w :
  composable D x y w ->
  signed_eq (signed_boundary G (F w)) (signed_map F (signed_boundary D [w])).
Proof.
  revert x y. induction w as [|i w IH]; intros x y composable_w.
  - intros a. reflexivity.
  - destruct composable_w as (z & ends & rest).
    replace (i :: w) with ([i] ++ w) by reflexivity.
    rewrite image_tuple_product.
    assert (head_grade : Forall (fun a => degree G a = hom_degree D i) (F [i])).
    { cbn [image_tuple]. rewrite product_right_unit.
      eapply Forall_impl; [|exact (generator_basis i x z ends)]. intros a [_ graded]. exact graded. }
    assert (unit_grade : Forall (fun a => degree D a = hom_degree D i) [[i]]).
    { constructor; [cbn [degree]; apply Nat.add_0_r|constructor]. }
    pose proof (signed_boundary_product D (hom_degree D i) [[i]] [w] unit_grade) as src.
    pose proof (signed_boundary_product G (hom_degree D i) (F [i]) (F w) head_grade) as dst.
    change (product_support [[i]] [w]) with [[i] ++ w] in src.
    pose proof (signed_map_congr F _ _ src) as mapped.
    rewrite signed_map_add in mapped.
    eapply signed_trans; [apply dst|].
    eapply signed_trans; [|apply signed_sym, mapped].
    apply signed_add_congr.
    + eapply signed_trans; [|apply signed_sym, signed_map_left].
      rewrite singleton_image. apply signed_left_congr. exact (generator_boundary i x z ends).
    + eapply signed_trans; [|apply signed_sym, signed_map_right].
      rewrite singleton_image, orient_map.
      apply signed_right_congr, orient_congr. exact (IH z y rest).
Qed.

End TensorChainMap.
