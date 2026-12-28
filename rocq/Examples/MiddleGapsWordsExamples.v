(* Examples of Core/MiddleGapsWords.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.TwoSorts.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.Kernel Core.Multimap Core.FreeValue Core.KernelFaithful.
From CaTTExp Require Core.MiddleGapsJ Core.Subst.
Import ListNotations.
From CaTTExp Require Import Core.MiddleGapsWords.

(* The cells of gap 2 are not sorted, so [kernel_words_iff] does not apply *)
Example middle_unsorted : forall m, sorted m (MiddleGapsJ.B 2) = false.
Proof. intros m. cbn. destruct (m <=? 1); reflexivity. Qed.
