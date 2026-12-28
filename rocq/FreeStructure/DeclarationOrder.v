(* Positions in the declaration order of a list with distinct names. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Import ListNotations.

Definition occurs_after (order : list nat) (Y X : nat) : Prop :=
  exists pre middle post, order = pre ++ Y :: middle ++ X :: post.

Lemma occurs_after_app order pre post Y X :
  occurs_after order Y X -> occurs_after (pre ++ order ++ post) Y X.
Proof.
  intros (left & middle & right & ->).
  exists (pre ++ left), middle, (right ++ post).
  rewrite <- !app_assoc. cbn [app]. now rewrite <- app_assoc.
Qed.

Fixpoint declaration_rank (order : list nat) (x : nat) : nat :=
  match order with
  | [] => 0
  | y :: ys => if x =? y then S (length ys) else declaration_rank ys x
  end.

Lemma declaration_rank_bounded order x : declaration_rank order x <= length order.
Proof.
  induction order as [|y ys IH]; [reflexivity|].
  cbn [declaration_rank length]. destruct (x =? y); lia.
Qed.

Local Lemma rank_at pre post x :
  NoDup (pre ++ x :: post) -> declaration_rank (pre ++ x :: post) x = S (length post).
Proof.
  induction pre as [|y pre IH]; cbn [app declaration_rank].
  - now rewrite Nat.eqb_refl.
  - intros distinct. inversion distinct as [|? ? absent tail]; subst.
    destruct (x =? y) eqn:same.
    + apply Nat.eqb_eq in same. subst y. exfalso. apply absent. apply in_or_app. now right; left.
    + now apply IH.
Qed.

Lemma declaration_rank_after order Y X :
  NoDup order -> occurs_after order Y X -> declaration_rank order X < declaration_rank order Y.
Proof.
  intros distinct (pre & middle & post & ->).
  pose proof (rank_at pre (middle ++ X :: post) Y distinct) as at_Y.
  assert (at_X : declaration_rank (pre ++ Y :: middle ++ X :: post) X = S (length post)).
  { replace (pre ++ Y :: middle ++ X :: post) with ((pre ++ Y :: middle) ++ X :: post) in *.
    - now apply rank_at.
    - now rewrite <- app_assoc. }
  rewrite at_Y, at_X, length_app. cbn [length]. lia.
Qed.
