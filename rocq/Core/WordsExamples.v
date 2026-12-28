(* Core/Words.v in the table of ContractExamples.v (the kernel without structures), with atoms that are not variables:
   x, y, c : x ≡ y, z, d : y ≡ z, and the arrows |c|, |d| and |c ; d|, which are
   formers of the coherence rule for ≡. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Side Core.Contract.
From CaTTExp Require Core.Words Core.ContractExamples.
From CaTTExp Require Import Surface.NormalForm Surface.NormalFormSound.
Module E := CaTTExp.Core.ContractExamples.
Module W := CaTTExp.Core.Words.
Import ListNotations.

Local Abbreviation K := E.name.
Local Abbreviation T := E.T.
Local Abbreviation G := E.C2.
Inductive atom := X | Y | Z | C | D | CD.
Definition arrow_cd : Tm K := E.arrow (var 0) (var 3) (E.trans (var 0) (var 1) (var 2) (var 3) (var 4)).
Definition at_ (a : atom) : Ty K * Tm K := match a with
  | X => (star, var 0) | Y => (star, var 1) | Z => (star, var 3)
  | C => (E.o (var 0) (var 1), E.arrow (var 0) (var 1) (var 2))
  | D => (E.o (var 1) (var 3), E.arrow (var 1) (var 3) (var 4))
  | CD => (E.o (var 0) (var 3), arrow_cd) end.
Definition aface (last : bool) (a : atom) : @expr atom := Leaf (match a, last with
  | C, false => X | C, true => Y | D, false => Y | D, true => Z | CD, false => X | CD, true => Z | x, _ => x end).

Lemma atoms_ok a : ok_tm K T G (snd (at_ a)) (fst (at_ a)).
Proof. destruct a; [now apply ok_var..| | |]; apply (checks_sound K T 40); vm_compute; reflexivity. Qed.
Definition words_ok_here e : composites (W.adim at_) e -> inhabited (ok_tm K T G (snd (W.raw at_ e)) (fst (W.raw at_ e))) <-> W.exact at_ e.
Proof.
  apply (W.words_ok T (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) at_ aface);
    [now intros []|now intros [] []|exact atoms_ok].
Qed.
Definition equal_words_here a b : composites (W.adim at_) a -> composites (W.adim at_) b ->
  W.word_eq T at_ G (W.raw at_ a) (W.raw at_ b) -> nf (W.adim at_) a = nf (W.adim at_) b.
Proof.
  apply (W.equal_words T (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) at_ aface).
  - now intros [].
  - now intros [] [].
  - exact atoms_ok.
  - intros [] []; cbn; congruence.
  - intros []; discriminate.
  - intros []; discriminate.
Qed.

(* |c| ; |d| is typed, and |d| ; |c| is not. *)
Example composite_typed : inhabited (ok_tm K T G (snd (W.raw at_ (Comp (Leaf C) (Leaf D)))) (E.o (var 0) (var 3))).
Proof. apply (words_ok_here (Comp (Leaf C) (Leaf D))); cbn; auto. Qed.
Example composite_refused : ~ inhabited (ok_tm K T G (snd (W.raw at_ (Comp (Leaf D) (Leaf C)))) (fst (W.raw at_ (Comp (Leaf D) (Leaf C))))).
Proof. intros d. apply (words_ok_here (Comp (Leaf D) (Leaf C))) in d; [|cbn; auto]. cbn in d. destruct d as (_ & _ & _ & _ & e). discriminate. Qed.
(* 1_x ; |c| and |c| have one normal form. *)
Example unit_same : nf (W.adim at_) (Comp (One (Leaf X)) (Leaf C)) = nf (W.adim at_) (Leaf C).
Proof. reflexivity. Qed.
(* |c| ; |d| and |c ; d| are joined by a cell of the kernel ([E.arrow_of_composite]), but
   no chain of (A), (U) and (D₀) joins them. *)
Example arrow_apart : ~ W.word_eq T at_ G (W.raw at_ (Comp (Leaf C) (Leaf D))) (W.raw at_ (Leaf CD)).
Proof. intros e. apply equal_words_here in e; [discriminate|cbn; auto|exact I]. Qed.
