(* The Gray side condition and D, for raw types. GrayDual.v proves that D keeps
   the condition for the dual of a type. The condition reads only the supports of
   the cells, so all that matters is that these correspond. That is stated here
   for any two types whose cells correspond ([dual_types]). The kernel's
   coherence rule needs it, because it reads a type after a contraction
   (Core/ContractDual.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting PasteTree Duality PasteDual GraySupport GrayDual.
Import ListNotations.
Local Notation "X ≈ Y" := (seteq X Y) (at level 70).

Section Raw.
Context {K : Type}.
(* t′ is t with its variables renamed by s, as far as supports see. *)
Definition dual_cells (s : nat -> nat) (t' t : Tm K) : Prop := top_support t' ≈ ren s (top_support t) /\ same_var s t' t.
Fixpoint dual_types (s : nat -> nat) (A' A : Ty K) : Prop := match A, A' with
  | star, star => True
  | arr B t u, arr B' t' u' => dual_types s B' B /\ match B with
      | star => dual_cells s t' t /\ dual_cells s u' u | _ => dual_cells s t' u /\ dual_cells s u' t end
  | _, _ => False end.

Lemma dual_star s A' A : dual_types s A' A -> (A' = star <-> A = star).
Proof. destruct A, A'; cbn; split; intros; try discriminate; try tauto. Qed.
Lemma dual_dim s A : forall A', dual_types s A' A -> dim K A' = dim K A.
Proof. induction A as [|B IH t u]; intros [|B' t' u']; cbn [dual_types]; try tauto. intros [h _]. cbn [dim]. now rewrite (IH _ h). Qed.
Lemma dual_endpoints s A : forall A', dual_types s A' A -> ends_read s A' A.
Proof.
  induction A as [|B IH t u]; intros [|B' t' u']; cbn [dual_types]; try tauto. intros [h rest].
  destruct B as [|C x y], B' as [|C' x' y']; try (now destruct h); [|exact (IH _ h)]. destruct rest as [[_ a] [_ b]]. now split.
Qed.

Section Context_.
Context (D : Ctx K) (p : inhabited (pasting D)).
Local Notation sg := (pcq (pcd D)).
Lemma dual_low B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> match B with star => same_var sg t' t /\ same_var sg u' u | _ => True end.
Proof. destruct B; [|easy]. now intros [_ [[_ a] [_ b]]]. Qed.
Lemma dual_high B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> B <> star -> top_support t' ≈ ren sg (top_support u) /\ top_support u' ≈ ren sg (top_support t).
Proof. destruct B; [easy|]. now intros [_ [[a _] [b _]]]. Qed.
Lemma raw_cell B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> same_option sg (only_cell (pcd D) B' t' u' (top_support t') (top_support u')) (only_cell D B t u (top_support t) (top_support u)).
Proof.
  intros all. pose proof all as [h _]. destruct p as [q]. apply dual_cell; [exact q|exact (dual_star _ _ _ h)|exact (dual_dim _ _ _ h)|exact (dual_endpoints _ _ _ h)|exact (dual_low _ _ _ _ _ _ all)|exact (dual_high _ _ _ _ _ _ all)].
Qed.

(* A coherence over the dual context, at corresponding arguments *)
Theorem top_support_raw s X' X q' q : dual_types sg X' X ->
  (forall v, nth (sg v) (sub_tops q') [] ≈ ren s (nth v (sub_tops q) [])) ->
  top_support (coh (pcd D) X' q') ≈ ren s (top_support (coh D X q)).
Proof.
  destruct X as [|B v w], X' as [|B' v' w']; try (now intros []). intros all tops. rewrite !top_coh.
  apply (image_support_dual s sg); [|exact tops]. apply same_value. now apply raw_cell.
Qed.
Theorem gray_coherence_raw B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> gray_coherence (pcd D) B' t' u' = gray_coherence D B t u.
Proof.
  intros all. pose proof all as [h _]. destruct p as [q]. unfold gray_coherence. apply (dual_same D q); [exact (dual_star _ _ _ h)|exact (dual_low _ _ _ _ _ _ all)|exact (dual_high _ _ _ _ _ _ all)].
Qed.
Theorem gray_side_raw B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> gray_side (pcd D) B' t' u' = gray_side D B t u.
Proof. intros all. pose proof (raw_cell _ _ _ _ _ _ all) as h. unfold gray_side, gray_operation. now destruct (only_cell D B t u _ _), (only_cell (pcd D) B' t' u' _ _). Qed.
End Context_.
End Raw.
