(* Forming a signature from a recorded template can only use heads in the
   template and its displayed arguments. *)
From CaTTExp.Kernel Require Import Limits.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal.

Lemma substitute_signature_head_bound P f n :
  (forall i, term_head_bound (f i) <= n) ->
  signature_head_bound P <= n -> signature_head_bound (sub_sg f P) <= n.
Proof.
  intros variables.
  destruct (traversal_head_bound n false (fun f i => f i) up_sub
    (OperationHeadTraversal.substitute_under_bound n false)) as (_ & _ & _ & signature_bound & _).
  exact (signature_bound P f (fun i _ => variables i)).
Qed.

Local Lemma lower_entry_head_bound e width n :
  entry_head_bound e <= n -> entry_head_bound (lower_entry width e) <= n.
Proof.
  destruct (traversal_head_bound n false (fun f i => var (f i)) up_ren
    (fun width f _ i => OperationHeadTraversal.variable_renaming_bound n false (up_ren width f) i))
    as (_ & _ & _ & _ & entry_bound & _).
  exact (entry_bound e (fun i => width - 1 - i) (OperationHeadTraversal.variable_renaming_bound n false _)).
Qed.

Local Lemma recorded_template_head_bound n width es recorded :
  list_head_bound entry_head_bound es <= n ->
  list_head_bound entry_head_bound recorded <= n ->
  list_head_bound entry_head_bound
    (fold_left (fun es e => record es (lower_entry (width + total entry_size es) e) :: es) es recorded) <= n.
Proof.
  induction es as [|e es IH] in recorded |- *; [exact (fun _ bounded => bounded)|].
  unfold list_head_bound at 1. cbn [fold_right].
  rewrite Nat.max_lub_iff. intros [head tail] accumulated.
  cbn [fold_left]. apply IH; [exact tail|].
  change (Nat.max (entry_head_bound (record recorded (lower_entry (width + total entry_size recorded) e)))
    (list_head_bound entry_head_bound recorded) <= n).
  apply Nat.max_lub_iff. split; [|exact accumulated].
  assert (same : forall a, entry_head_bound (record recorded a) = entry_head_bound a)
    by (now destruct a).
  rewrite same. now apply lower_entry_head_bound.
Qed.

Lemma signature_template_head_bound n d width es args :
  list_head_bound entry_head_bound es <= n ->
  args_head_bound args <= n ->
  signature_head_bound (sig d width es args) <= n.
Proof.
  intros template arguments. unfold sig, sig_with.
  apply substitute_signature_head_bound.
  - intro i. apply argument_at_head_bound. unfold args_head_bound.
    apply list_head_bound_iff, Forall_rev, list_head_bound_iff. exact arguments.
  - apply recorded_template_head_bound; [exact template|apply Nat.le_0_l].
Qed.
