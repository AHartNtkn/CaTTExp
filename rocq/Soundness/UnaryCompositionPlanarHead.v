(* The kernel head and the geometric binary chain agree on all three
   object edges and both generating arrows. *)
From Stdlib Require Import Sorting.Permutation Lists.List.
From CaTTExp.Kernel Require Import Named Coherence PastingDeclarations.
From CaTTExp.Facts Require Import PastingRenaming.
From CaTTExp.Soundness Require Import UnaryCompositionHead PlanarUnaryIntervals.
Import ListNotations.

Definition unary_composition_edge_names (x : nat) : nat :=
  match x with
  | 0 => 2
  | 1 => 1
  | 2 => 4
  | 3 => 0
  | 4 => 3
  | _ => x
  end.

Definition unary_composition_planar_tree :=
  rename_tree unary_composition_edge_names (planar_unary_interval 0 2).

Local Abbreviation context := (tel_ctx unary_composition_head_context).
Local Abbreviation decls := (tyat context).

Theorem unary_composition_planar_tree_exact :
  unary_composition_planar_tree =
  Vertex (Glob 0 []) 0 3 [Vertex (Glob 1 []) 0 4 [Edge 2]].
Proof. reflexivity. Qed.

Theorem unary_composition_planar_type : planar decls unary_composition_planar_tree.
Proof.
  rewrite unary_composition_planar_tree_exact.
  repeat constructor.
Qed.

Theorem unary_composition_planar_pasting : pasting decls [0;1;2;3;4].
Proof.
  exists unary_composition_planar_tree. split; [apply unary_composition_planar_type|].
  rewrite unary_composition_planar_tree_exact. cbn.
  apply NoDup_Permutation.
  - repeat constructor; simpl; intuition discriminate.
  - repeat constructor; simpl; intuition discriminate.
  - intros x. simpl. tauto.
Qed.
