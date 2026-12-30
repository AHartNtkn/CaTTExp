(* Cartesian choices, with the occurrence of a selected input retained. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Facts Require Import BoundarySlots.
From CaTTExp.Kernel Require Import Coherence.
Import ListNotations.

Definition cartesian_choices {A} (rows : list (list A)) : list (list A) :=
  fold_right (fun row tail => flat_map (fun x => map (cons x) tail) row) [[]] rows.

Lemma cartesian_choice_member {A} (rows : list (list A)) xs :
  In xs (cartesian_choices rows) <-> Forall2 (fun row x => In x row) rows xs.
Proof.
  revert xs. induction rows as [|row rows IH]; intros xs.
  - cbn [cartesian_choices fold_right In]. split.
    + intros [<-|[]]. constructor.
    + inversion 1. now left.
  - change (In xs (flat_map (fun x => map (cons x) (cartesian_choices rows)) row) <-> Forall2 (fun r x => In x r) (row :: rows) xs).
    rewrite in_flat_map. split.
    + intros (x & ix & ip). apply in_map_iff in ip as (tail & <- & it).
      constructor; [exact ix|now apply IH].
    + inversion 1 as [|r x rs tail head rest]; subst.
      exists x. split; [exact head|]. apply in_map_iff. exists tail.
      split; [reflexivity|now apply IH].
Qed.

Lemma cartesian_choice_length {A} (rows : list (list A)) xs :
  In xs (cartesian_choices rows) -> length xs = length rows.
Proof.
  intros chosen. apply cartesian_choice_member in chosen.
  now induction chosen; cbn [length]; congruence.
Qed.

Lemma flat_map_flat_map_choices {A B C} (f : B -> list C) (g : A -> list B) xs :
  flat_map f (flat_map g xs) = flat_map (fun x => flat_map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite flat_map_app, IHxs]. Qed.

Lemma map_flat_map_choices {A B C} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite map_app, IHxs]. Qed.

Lemma cartesian_choices_app {A} (pre post : list (list A)) :
  cartesian_choices (pre ++ post) =
  flat_map (fun l => map (app l) (cartesian_choices post)) (cartesian_choices pre).
Proof.
  induction pre as [|row pre IH].
  - cbn [app cartesian_choices fold_right flat_map]. now rewrite map_id, app_nil_r.
  - change (flat_map (fun x => map (cons x) (cartesian_choices (pre ++ post))) row =
      flat_map (fun l => map (app l) (cartesian_choices post))
        (flat_map (fun x => map (cons x) (cartesian_choices pre)) row)).
    rewrite IH, flat_map_flat_map_choices.
    apply flat_map_ext. intro x. rewrite flat_map_mapped, map_flat_map_choices.
    apply flat_map_ext. intro l. rewrite map_map. reflexivity.
Qed.

Local Lemma flat_map_split_choices {A B} (f g : A -> list B) xs :
  Permutation (flat_map (fun x => f x ++ g x) xs) (flat_map f xs ++ flat_map g xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map]. etransitivity; [apply Permutation_app_head, IH|].
  rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app.
Qed.

Local Lemma flat_map_swap_choices {A B C} (f : A -> B -> list C) xs ys :
  Permutation (flat_map (fun x => flat_map (f x) ys) xs)
    (flat_map (fun y => flat_map (fun x => f x y) xs) ys).
Proof.
  induction xs as [|x xs IH].
  - cbn [flat_map]. induction ys as [|y ys IH]; [reflexivity|exact IH].
  - cbn [flat_map]. etransitivity.
    + apply Permutation_app_head. exact IH.
    + symmetry. apply flat_map_split_choices.
Qed.

Local Lemma flat_map_permute_choices {A B} (f g : A -> list B) xs :
  (forall x, Permutation (f x) (g x)) -> Permutation (flat_map f xs) (flat_map g xs).
Proof.
  intros pointwise. induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map]. now apply Permutation_app.
Qed.

Definition cartesian_slot_choices {A} (slot : list (list A) * list A * list (list A)) :=
  let '(pre, row, post) := slot in
  flat_map (fun l => flat_map (fun r => map (fun x => (l,x,r)) row)
    (cartesian_choices post)) (cartesian_choices pre).

Lemma cartesian_choices_slots {A} (rows : list (list A)) :
  Permutation (flat_map list_slots (cartesian_choices rows))
    (flat_map cartesian_slot_choices (list_slots rows)).
Proof.
  induction rows as [|row rows IH]; [reflexivity|].
  change (Permutation
    (flat_map list_slots (flat_map (fun x => map (cons x) (cartesian_choices rows)) row))
    (cartesian_slot_choices ([],row,rows) ++
     flat_map cartesian_slot_choices
       (map (fun '(pre,c,post) => (row :: pre,c,post)) (list_slots rows)))).
  rewrite flat_map_flat_map_choices, !flat_map_mapped.
  set (front := fun x : A => flat_map (fun r => [(([] : list A),x,r)]) (cartesian_choices rows)).
  set (push := fun (x : A) '((l,c,r) : list A * A * list A) => (x :: l,c,r)).
  transitivity (flat_map (fun x => front x ++ map (push x)
    (flat_map list_slots (cartesian_choices rows))) row).
  { apply flat_map_permute_choices. intro x. rewrite flat_map_mapped.
    etransitivity.
    - apply (flat_map_split_choices (fun r => [([],x,r)]) (fun r => map (push x) (list_slots r))).
    - apply Permutation_app_head. rewrite map_flat_map_choices. reflexivity. }
  etransitivity; [apply flat_map_split_choices|]. apply Permutation_app.
  - unfold front, cartesian_slot_choices. cbn [cartesian_choices fold_right flat_map].
    rewrite app_nil_r. etransitivity; [apply flat_map_swap_choices|].
    apply Permutation_refl', flat_map_ext. intro r.
    induction row as [|x row IHrow]; cbn [flat_map map]; [reflexivity|now rewrite IHrow].
  - transitivity (flat_map (fun x => map (push x)
      (flat_map cartesian_slot_choices (list_slots rows))) row).
    { apply flat_map_permute_choices. intro x. apply Permutation_map, IH. }
    transitivity (flat_map (fun x => flat_map (fun sl => map (push x) (cartesian_slot_choices sl))
      (list_slots rows)) row).
    { apply Permutation_refl', flat_map_ext. intro x. apply map_flat_map_choices. }
    etransitivity; [apply flat_map_swap_choices|].
    apply Permutation_refl', flat_map_ext. intros [[pre c] post].
    unfold cartesian_slot_choices, push.
    change (flat_map (fun x => map (fun '(l,k,r) => (x :: l,k,r))
      (flat_map (fun l => flat_map (fun r => map (fun y => (l,y,r)) c)
        (cartesian_choices post)) (cartesian_choices pre))) row =
      flat_map (fun l => flat_map (fun r => map (fun y => (l,y,r)) c)
        (cartesian_choices post))
        (flat_map (fun x => map (cons x) (cartesian_choices pre)) row)).
    rewrite flat_map_flat_map_choices. apply flat_map_ext. intro x.
    rewrite flat_map_mapped, map_flat_map_choices. apply flat_map_ext. intro l.
    rewrite map_flat_map_choices. apply flat_map_ext. intro r. now rewrite map_map.
Qed.
