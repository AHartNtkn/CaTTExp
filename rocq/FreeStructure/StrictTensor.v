From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictSubstitution.
Import ListNotations.

Lemma bag_map_pointwise_forall {A} (P : A -> Prop) (f g : A -> bag) xs :
  Forall P xs -> (forall x, P x -> bag_eq (f x) (g x)) ->
  bag_eq (flat_map f xs) (flat_map g xs).
Proof.
  intros all equal. induction all; simpl; [reflexivity|].
  apply Permutation_app; [now apply equal|exact IHall].
Qed.

Section Boundary.
Context {K : Type}.
Context (G : Ctx K).

Definition linear_boundary sign X := flat_map (tensor_boundary G sign) X.

Lemma boundary_generator_product positive k x Y :
  degree G x = k ->
  bag_eq (flat_map (fun y => tensor_boundary G positive (x ++ y)) Y)
    (product_support (tensor_boundary G positive x) Y ++
     map (app x) (linear_boundary (flip k positive) Y)).
Proof.
  intros at_degree.
  transitivity (flat_map (fun y =>
    map (fun w => w ++ y) (tensor_boundary G positive x) ++
    map (app x) (tensor_boundary G (flip k positive) y)) Y).
  - apply flat_map_pointwise. intros y.
    rewrite tensor_leibniz. unfold after_tuple. now rewrite at_degree.
  - transitivity
      (flat_map (fun y => map (fun w => w ++ y) (tensor_boundary G positive x)) Y ++
       flat_map (fun y => map (app x) (tensor_boundary G (flip k positive) y)) Y).
    + apply flat_map_sum.
    + apply Permutation_app.
      * unfold product_support.
        change (bag_eq (flat_map (fun y => flat_map (fun w => [w ++ y]) (tensor_boundary G positive x)) Y)
                       (flat_map (fun w => flat_map (fun y => [w ++ y]) Y) (tensor_boundary G positive x))).
        apply flat_map_swap.
      * unfold linear_boundary. now rewrite map_flat_map_comp.
Qed.

(* Leibniz on homogeneous bags, with multiplicities. *)
Theorem boundary_product positive k X Y : Forall (fun x => degree G x = k) X ->
  bag_eq (linear_boundary positive (product_support X Y))
    (product_support (linear_boundary positive X) Y ++
     product_support X (linear_boundary (flip k positive) Y)).
Proof.
  intros homogeneous.
  unfold linear_boundary, product_support at 1.
  rewrite bag_map_fuse.
  change (bag_eq
    (flat_map (fun x => flat_map (tensor_boundary G positive) (map (app x) Y)) X)
    (product_support (linear_boundary positive X) Y ++
     product_support X (linear_boundary (flip k positive) Y))).
  transitivity (flat_map (fun x => product_support (tensor_boundary G positive x) Y ++
    map (app x) (linear_boundary (flip k positive) Y)) X).
  - eapply bag_map_pointwise_forall; [exact homogeneous |].
    intros x at_degree. rewrite flat_map_map_comp. now apply boundary_generator_product.
  - transitivity
      (flat_map (fun x => product_support (tensor_boundary G positive x) Y) X ++
       flat_map (fun x => map (app x) (linear_boundary (flip k positive) Y)) X).
    + apply flat_map_sum.
    + apply Permutation_app; [|reflexivity].
      unfold product_support, linear_boundary. now rewrite bag_map_fuse.
Qed.

End Boundary.
