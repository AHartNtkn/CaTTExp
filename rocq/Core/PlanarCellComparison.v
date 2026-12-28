(* Coherences between cells over a tree with no cells of its own (S148). Every such cell is an identity,
   so two parallel ones are joined, in every dimension. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.PlanarComparison.
Import ListNotations.
Local Notation v := (@var pname). Local Notation Ty := (Ty pname).
Definition Mz := mor [v 0; v 1] (v 2).
Definition One2 := ctx [star; star; star; Mz].
Definition Cell2' (c : Ty) := ctx [star; star; star; Mz; c].
Definition Cell2 (c : Ty) := ctx [star; star; star; Mz; Mz; c].
Definition Step := ctx [star; star; star; Mz; Mz; eqv Mz (v 3) (v 4); Mz; eqv Mz (v 4) (v 6)].
Definition rf_ f := refl_ rule Mz f.
Definition then2 a b c p q := c_ Step (eqv Mz (v 3) (v 6)) [v 0; v 1; v 2; a; b; p; c; q].
Definition back2 a b p := c_ (Cell2 (eqv Mz (v 3) (v 4))) (eqv Mz (v 4) (v 3)) [v 0; v 1; v 2; a; b; p].
Definition Loop f := eqv Mz f f.
(* refl, refl ; refl, refl⁻¹ and the coherence at f ≡ f: any two are joined *)
Definition loops := [rf_ (v 3); then2 (v 3) (v 3) (v 3) (rf_ (v 3)) (rf_ (v 3)); back2 (v 3) (v 3) (rf_ (v 3)); c_ One2 (Loop (v 3)) [v 0; v 1; v 2; v 3]].
Example loops_joined : forallb (fun p => accepted One2 (eqv (Loop (v 3)) (fst p) (snd p))) (list_prod loops loops) = true.
Proof. vm_compute. reflexivity. Qed.
(* one dimension up, and between directed cells: 1_f and 1_f ; 1_f *)
Example joins_joined : let a := nth 0 loops (v 0) in let H := eqv (Loop (v 3)) a a in
  accepted One2 (eqv H (c_ One2 H [v 0; v 1; v 2; v 3]) (refl_ rule (Loop (v 3)) a)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition one_ f := c_ One2 (arr Mz (v 3) (v 3)) [v 0; v 1; v 2; f].
Definition Vert := ctx [star; star; star; Mz; Mz; arr Mz (v 3) (v 4); Mz; arr Mz (v 4) (v 6)].
Definition ones := c_ Vert (arr Mz (v 3) (v 6)) [v 0; v 1; v 2; v 3; v 3; one_ (v 3); v 3; one_ (v 3)].
Example directed_joined : let A := arr Mz (v 3) (v 3) in (accepted One2 (eqv A ones (one_ (v 3))), accepted One2 (arr A ones (one_ (v 3)))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* p ; refl ≡ p and p ; p⁻¹ ≡ refl for an entry p : f ≡ g of the context *)
Example unit_and_inverse : let G := Cell2 (eqv Mz (v 3) (v 4)) in
  (accepted G (eqv (eqv Mz (v 3) (v 4)) (then2 (v 3) (v 4) (v 4) (v 5) (rf_ (v 4))) (v 5)),
   accepted G (eqv (Loop (v 3)) (then2 (v 3) (v 4) (v 3) (v 5) (back2 (v 3) (v 4) (v 5))) (rf_ (v 3)))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* between composites of two maps *)
Definition Two := ctx [star; star; star; star; mor [v 0; v 1] (v 2); mor [v 2] (v 3)].
Definition two := c_ Two (mor [v 0; v 1] (v 3)) (map v (seq 0 6)).
Definition two_loop := eqv (mor [v 0; v 1] (v 3)) two two.
Example composites_joined : accepted Two (eqv two_loop (c_ Two two_loop (map v (seq 0 6))) (refl_ rule (mor [v 0; v 1] (v 3)) two)) = true.
Proof. vm_compute. reflexivity. Qed.

(* What stays refused, at well-typed types. A loop p : f ≡ f or p : f ⇒ f of the context against the identity,
   and two parallel cells, are refused because of the context: no contraction, or a cell with no place in the tree.
   [part_of_tree] and [other_heads] are over contexts where [loops_joined] and [composites_joined] hold: a type over
   a part of the tree, and a cell written with another head than a coherence of the first form, which the row does
   not read. *)
Example loops_refused : (refused (Cell2' (Loop (v 3))) (eqv (Loop (v 3)) (v 4) (rf_ (v 3))),
  refused (Cell2' (arr Mz (v 3) (v 3))) (eqv (arr Mz (v 3) (v 3)) (v 4) (c_ One2 (arr Mz (v 3) (v 3)) [v 0; v 1; v 2; v 3])),
  refused (ctx [star; star; star; Mz; Mz; arr Mz (v 3) (v 4); arr Mz (v 3) (v 4)]) (eqv (arr Mz (v 3) (v 4)) (v 5) (v 6))) = ((true, false), (true, false), (true, false)).
Proof. vm_compute. reflexivity. Qed.
Example part_of_tree : refused Two (eqv (eqv Mz (v 4) (v 4)) (rf_ (v 4)) (rf_ (v 4))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Definition by_value := via rule false (Cell2 (eqv Mz (v 3) (v 4))) [5] (Loop (v 3)) One2 (Loop (v 3)) (subs [v 0; v 1; v 2; v 3]) (subs [v 0; v 1; v 2; v 3; v 3; rf_ (v 3)]).
Example other_heads : refused One2 (eqv (Loop (v 3)) by_value (rf_ (v 3))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
