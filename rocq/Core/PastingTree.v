(* Linear pasting contexts, read off the dimensions of their entries (S135, notes/surface-faithfulness.md §1).

   In the standard order, the dimensions of a pasting context climb to a top cell, drop to the
   dimension k along which the next one is glued, climb again, and so on ([descents]). This gives a
   binary tree of composites along these k, cut at the lowest k first, and to the left for
   equal ones ([tree_of]). The leaves are the positions of the top cells.

   The context is linear if in every composite of the tree one factor has dimension k + 1 ([thin]).
   Then the tree is a bracketing of binary composites. The horizontal composite of two 2-cells is not
   linear. [linear] also asks that the ends of every entry are variables, the source before the
   target. This holds for every pasting context in the standard order. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax.
Import ListNotations.

Inductive tree := Leaf (i : nat) | Join (k : nat) (a b : tree).
(* The positions of the top cells before the last one, each with the dimension that follows it *)
Fixpoint descents (i a : nat) (l : list nat) : list (nat * nat) := match l with [] => [] | k :: l => if k <? a then (i, k) :: descents (S i) k l else descents (S i) k l end.
(* One more top cell at the right, glued along k *)
Fixpoint insert (t : tree) k x : tree := match t with
  | Join j a b => if j <? k then Join j a (insert b k x) else Join k t (Leaf x) | Leaf _ => Join k t (Leaf x) end.
Definition next (ds : list (nat * nat)) (last : nat) : nat := match ds with (i, _) :: _ => i | [] => last end.
Fixpoint grow (t : tree) (ds : list (nat * nat)) (last : nat) : tree := match ds with [] => t | (_, k) :: ds => grow (insert t k (next ds last)) ds last end.
Definition tree_of (l : list nat) : tree := match l with [] => Leaf 0 | a :: l => let ds := descents 0 a l in grow (Leaf (next ds (length l))) ds (length l) end.
Fixpoint height (l : list nat) (t : tree) : nat := match t with Leaf i => nth i l 0 | Join _ a b => Nat.max (height l a) (height l b) end.
Fixpoint thin (l : list nat) (t : tree) : bool := match t with
  | Leaf _ => true | Join k a b => (thin l a && thin l b) && ((k <? height l a) && ((k <? height l b) && ((height l a =? S k) || (height l b =? S k)))) end.

Section Contexts.
Context {K : Type}.
Fixpoint dims (D : Ctx K) : list nat := match D with empty => [] | extend D A => dims D ++ [dim A] end.
Fixpoint rising_ty (A : Ty K) : bool := match A with star => true | arrg B (var s) (var t) _ | eqv B (var s) (var t) => rising_ty B && (s <? t) | _ => false end.
Fixpoint rising (D : Ctx K) : bool := match D with empty => true | extend D A => rising D && rising_ty A end.
Definition linear (D : Ctx K) : bool := rising D && thin (dims D) (tree_of (dims D)).
End Contexts.

(* f, g, h in a row; three 2-cells in a row; f ∗₀ (a ∗₁ b) ∗₀ g; and the horizontal composite *)
Example three : tree_of [0; 0; 1; 0; 1; 0; 1] = Join 0 (Join 0 (Leaf 2) (Leaf 4)) (Leaf 6). Proof. reflexivity. Qed.
Example three_up : tree_of [0; 0; 1; 1; 2; 1; 2; 1; 2] = Join 1 (Join 1 (Leaf 4) (Leaf 6)) (Leaf 8). Proof. reflexivity. Qed.
Example whiskered : tree_of [0; 0; 1; 0; 1; 1; 2; 1; 2; 0; 1] = Join 0 (Join 0 (Leaf 2) (Join 1 (Leaf 6) (Leaf 8))) (Leaf 10). Proof. reflexivity. Qed.
Example horizontal : thin [0; 0; 1; 1; 2; 0; 1; 1; 2] (tree_of [0; 0; 1; 1; 2; 0; 1; 1; 2]) = false. Proof. reflexivity. Qed.
