(* Examples of Core/PastingTree.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax.
Import ListNotations.
From CaTTExp Require Import Core.PastingTree.

Example three_up : tree_of [0; 0; 1; 1; 2; 1; 2; 1; 2] = Join 1 (Join 1 (Leaf 4) (Leaf 6)) (Leaf 8). Proof. reflexivity. Qed.
Example whiskered : tree_of [0; 0; 1; 0; 1; 1; 2; 1; 2; 0; 1] = Join 0 (Join 0 (Leaf 2) (Join 1 (Leaf 6) (Leaf 8))) (Leaf 10). Proof. reflexivity. Qed.
Example horizontal : thin [0; 0; 1; 1; 2; 0; 1; 1; 2] (tree_of [0; 0; 1; 1; 2; 0; 1; 1; 2]) = false. Proof. reflexivity. Qed.
