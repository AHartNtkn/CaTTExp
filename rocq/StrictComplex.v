From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GrayBasis GraySupport StrictCell.
Import ListNotations.

Section TensorComplex.
Context {K : Type}.
Context (G : Ctx K).
Local Abbreviation hom_degree := (GrayBasis.hom_degree G). Local Abbreviation degree := (GrayBasis.degree G).
Local Abbreviation variable_endpoints := (GrayBasis.variable_endpoints G).
Local Abbreviation coordinate_face := (GrayBasis.coordinate_face G). Local Abbreviation tensor_boundary := (GrayBasis.tensor_boundary G).

Lemma flip_not n sign : flip n (negb sign) = negb (flip n sign).
Proof. induction n; simpl; congruence. Qed.

Lemma flip_add m n sign : flip (m + n) sign = flip n (flip m sign).
Proof. induction m; simpl; [reflexivity|]. now rewrite flip_not, IHm. Qed.

Definition after_tuple xs sign := flip (degree xs) sign.

Lemma degree_app xs ys : degree (xs ++ ys) = degree xs + degree ys.
Proof. induction xs; simpl; [reflexivity|]. rewrite IHxs. lia. Qed.

Fixpoint composable src dst (xs : tuple) : Prop :=
  match xs with
  | [] => src = dst
  | v :: rest => exists mid, variable_endpoints v = Some (src, mid) /\ composable mid dst rest
  end.

Definition tensor_basis src dst k xs := composable src dst xs /\ degree xs = k.

Lemma composable_app xs ys src mid dst :
  composable src mid xs -> composable mid dst ys -> composable src dst (xs ++ ys).
Proof.
  revert src. induction xs as [|v xs IH]; intros src first second; simpl in *.
  - now subst src.
  - destruct first as (mid' & endpoints_v & rest).
    exists mid'. split; [exact endpoints_v|now apply IH].
Qed.

Lemma tensor_basis_app xs ys src mid dst k l :
  tensor_basis src mid k xs -> tensor_basis mid dst l ys ->
  tensor_basis src dst (k + l) (xs ++ ys).
Proof.
  intros [left dl] [right dr]. split; [eauto using composable_app|].
  now rewrite degree_app, dl, dr.
Qed.

Definition tensor_complex src dst : complex :=
  {| basis := tensor_basis src dst; boundary_piece := tensor_boundary |}.

Lemma coordinate_face_app sign v xs ys :
  coordinate_face sign v (xs ++ ys) = map (fun w => w ++ ys) (coordinate_face sign v xs).
Proof.
  unfold coordinate_face. destruct (lookup G v) as [[|A s t]|]; try reflexivity.
  destruct A, s, t; reflexivity.
Qed.

(* Signed Leibniz boundary for concatenation of tensor generators. *)
Theorem tensor_leibniz xs ys sign :
  tensor_boundary sign (xs ++ ys) =
    map (fun w => w ++ ys) (tensor_boundary sign xs) ++
    map (app xs) (tensor_boundary (after_tuple xs sign) ys).
Proof.
  revert sign. induction xs as [|v xs IH]; intros sign.
  - cbn [app tensor_boundary after_tuple degree flip map]. now rewrite map_id.
  - cbn [app tensor_boundary].
    rewrite coordinate_face_app, IH, !map_app, !map_map.
    unfold after_tuple. cbn [degree]. rewrite flip_add, app_assoc.
    reflexivity.
Qed.

Lemma zero_tensor_boundary sign w : degree w = 0 -> tensor_boundary sign w = [].
Proof.
  revert sign. induction w as [|j w IH]; intros sign grade; [reflexivity|].
  cbn [degree] in grade. apply Nat.eq_add_0 in grade as [head tail].
  cbn [tensor_boundary]. rewrite IH by exact tail.
  unfold coordinate_face, hom_degree in *.
  destruct (lookup G j) as [[|C p q]|]; try reflexivity.
  destruct C; [reflexivity|cbn [dim] in head; lia].
Qed.

End TensorComplex.
