(* Surface/TwoSorts.v on x, y, z, f : z → z, c : x ≡ y, d : y ≡ z, c′ : x ≡ y and α : c ≡ c′ *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Surface.NormalForm Surface.NormalFormSound Surface.TwoSorts.

Inductive atom := X | Y | Z | F | C | D | C' | Al.
Definition adim a := match a with X | Y | Z => 0 | F | C | D | C' => 1 | Al => 2 end.
(* A point and an arrow have the sort dimension + 1. α is a cell between cells of type ≡, so its sort is 1. *)
Definition asort a := match a with F => 2 | _ => 1 end.
Definition aface (last : bool) a : @word atom := WLeaf (match a with
  | C | C' => if last then Y else X | D => if last then Z else Y | F => Z | Al => if last then C' else C | x => x end).
Local Abbreviation typed := (typed adim asort aface).
Local Abbreviation equal := (equal adim asort aface).
Lemma bounds x : 1 <= asort x <= S (adim x). Proof. destruct x; cbn; lia. Qed.
Theorem decided m a b : typed m a -> typed m b -> equal m a b <-> nf adim (erase a) = nf adim (erase b).
Proof.
  apply (equal_iff adim asort bounds aface).
  - intros [] []; cbn; lia.
  - intros [] []; reflexivity.
  - intros [] []; cbn; auto.
  - intros [] []; cbn; try lia; reflexivity.
Qed.
Local Abbreviation c := (WLeaf C). Local Abbreviation d := (WLeaf D). Local Abbreviation f := (WLeaf F).
Local Notation "a * b" := (WComp a b). Local Notation "[| a |]" := (WBar a) (a at level 200).
Local Ltac check := repeat split; cbn; auto; lia.

(* |c · d| = |c| ; |d| *)
Example bar_composite : equal 2 ([|c * d|]) ([|c|] * [|d|]).
Proof. apply decided; [check|check|reflexivity]. Qed.
(* |refl_x| = 1_x, and refl is a unit for composites of cells of type ≡ *)
Example bar_refl : equal 2 ([|WRefl (WLeaf X)|]) (WOne (WLeaf X)).
Proof. apply decided; [check|check|reflexivity]. Qed.
Example unit_law : equal 1 (WRefl (WLeaf X) * c) c.
Proof. apply decided; [check|check|reflexivity]. Qed.
(* c · d and an arrow do not compose until |·| is applied *)
Example not_sorted m : ~ typed m ((c * d) * f).
Proof. intros [s _]. cbn in s. lia. Qed.
Example sorted_with_bar : typed 2 ([|c * d|] * f).
Proof. check. Qed.
(* α : c ≡ c′ can be composed with refl_d on the side, and |·| does not apply to α *)
Example whisker_above : typed 1 (WLeaf Al * d).
Proof. check. Qed.
Example no_bar m : ~ typed m ([|WLeaf Al|]).
Proof. intros [s _]. cbn in s. lia. Qed.
(* c and c′ are parallel and different, although α joins them *)
Example apart : ~ equal 1 c (WLeaf C').
Proof. intros e. apply decided in e; [discriminate|check|check]. Qed.
