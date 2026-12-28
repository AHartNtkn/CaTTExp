(* The planar reading of planar substitution (Core/PlanarTree.v, [value] at mm_psub).
   Before 2026-12-27 it put g into the a-th leaf of f and into every leaf after it,
   so the kernel typed, for any f : (x, x ▸ Z) and g : (x ▸ x), the coherence
   f ∘ (g, 1) ≡ f ∘ (g, g) (and the same with →), which fails in Set. It now puts g
   into the a-th leaf only. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel.
From CaTTExp Require Core.PlanarTree.
Import ListNotations.

Local Abbreviation K := mhead.
Local Abbreviation T := mtable.
Definition checks G t A := Typing.checks K T 60 G t A.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition lst vs : Tm K := objlist m_mm vs.
Definition mh vs z : Ty K := arr star (lst vs) (var z).
Definition psub a b c ts : Tm K := former (m_mm (Multimap.mm_psub a b c)) d_nil (subs ts).

(* x, Z, f : (x, x ▸ Z), g : (x ▸ x) *)
Definition U := ctx [star; star; mh [0; 0] 1; mh [0] 0].
Definition XX := mh [0; 0] 1.
(* f ∘ (g, 1), g put into the first place *)
Definition g_first := psub 0 0 1 [var 0; var 0; var 0; var 1; var 2; var 3].
(* f ∘ (g, g), as planar substitution twice and as a plain coherence over a tree *)
Definition g_both := psub 1 0 0 [var 0; var 0; var 0; var 1; g_first; var 3].
Definition tree := ctx [star; star; star; star; star; mh [0; 1] 2; mh [3] 0; mh [4] 1].
Definition g_both_tree := coh_ m_rule tree (mh [3; 4] 2) (subs [var 0; var 0; var 1; var 0; var 0; var 2; var 3; var 3]).
Example terms_typed : checks U g_first XX = true /\ checks U g_both XX = true /\ checks U g_both_tree XX = true.
Proof. vm_compute. repeat split. Qed.
Definition c_ A := coh_ m_rule U A (ids 4).
(* the false coherence, refused with ≡ and with → *)
Definition wrong_eqv := eqv XX g_first g_both_tree.
Definition wrong_arr := arr XX g_first g_both_tree.
Example wrong_refused : checks U (c_ wrong_eqv) wrong_eqv = false /\ checks U (c_ wrong_arr) wrong_arr = false.
Proof. vm_compute. split; reflexivity. Qed.
(* The rule refuses every coherence over U, also the true one: x and y are the edges of two places,
   and a planar pasting context uses each edge once (spec/kernel-summary.md §5; S148). So the
   control is on the readings: f ∘ (g, 1) and f ∘ (g, g) have different values, and f ∘ (g, g)
   has one value, written both ways. *)
Definition read := PlanarTree.Generic.vvalue rule (same_name K T) as_multimap U.
Definition read_as a b := 
  match read a, read b with Some v, Some w => Some (PlanarTree.Generic.tr_eqb v w) | _, _ => None end.
Example values_read : (read_as g_first g_both_tree, read_as g_both g_both_tree) = (Some false, Some true).
Proof. vm_compute. reflexivity. Qed.
(* The true cell is the coherence over the linear tree, at the repeated arguments *)
Definition g_first_ := psub 0 0 1 [var 0; var 1; var 3; var 2; var 5; var 6].
Definition both_ := psub 1 0 0 [var 3; var 1; var 4; var 2; g_first_; var 7].
Definition both_tree := coh_ m_rule tree (mh [3; 4] 2) (ids 8).
Definition right_eqv := eqv XX g_both g_both_tree.
Definition right_cell := coh_ m_rule tree (eqv (mh [3; 4] 2) both_ both_tree) (subs [var 0; var 0; var 1; var 0; var 0; var 2; var 3; var 3]).
Example right_accepted : checks U right_cell right_eqv = true.
Proof. vm_compute. reflexivity. Qed.

(* The reading takes as much fuel as the term is deep (Core/PlanarTree.v, [vvalue]); before
   2026-12-27 it took 50, so a composite of 50 or more planar substitutions had no value and
   a true coherence on it was refused. Here f with the identity put into each of 52 places
   is f (Structures.v, [ucell] at 0), and at 49 places, which was accepted before too *)
Definition many_ids n := let ps := repeat (p_sort 0) n in
  checks (uctx m_rule m_mm ps 0) (ucell m_rule m_mm ps 0) (uty m_rule m_mm ps 0 (fun i => pid m_rule (var i))).
Example deep_accepted : many_ids 49 = true /\ many_ids 52 = true.
Proof. split; vm_compute; reflexivity. Qed.
