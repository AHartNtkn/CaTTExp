From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst Kernel.Rules Kernel.Worlds
  Kernel.Definitions Kernel.Brep Kernel.Full Kernel.Sub Kernel.FullMark Kernel.SubMark Kernel.ObjectGrades.
Import ListNotations.

(* The kernel's one hook (port-scope R7): object grades from Kernel/ObjectGrades.v
   with FULL's object case as [extra] and no [extra_node], and the cell verdicts
   of FULL and SUB joined. Both theorems are proved here for any kernel whose
   names include BREP, FULL and SUB, given the facts that each former's file
   asks of its names. *)
Section Hook.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (brep : brep_name -> K) (as_brep : K -> option brep_name).
Hypothesis as_brep_sound : forall k b, as_brep k = Some b -> k = brep b.
Context (as_full : K -> option full_name) (as_sub : K -> option sub_name).
Context (is_top : Tm K -> bool) (known : K -> Data K -> bool).
Hypothesis eqb_refl : forall k, eqb_const sig k k = true.

Definition kernel_cells (t : Tm K) (A : Ty K) : verdict :=
  join (full_cells sig as_full is_top known t A) (sub_cells sig as_sub is_top known t A).
Definition kernel_hooks : hooks K :=
  grade_hooks sig (eqb_const sig) as_brep (full_extra sig as_full is_top known) (fun _ _ _ => []) kernel_cells.
Local Abbreviation h := (Some kernel_hooks).

Lemma join_le u v u' v' : verdict_le u u' -> verdict_le v v' -> verdict_le (join u v) (join u' v').
Proof.
  unfold verdict_le, bool_implies, join. cbn [jinv jps]. intros [a b] [c d].
  split; intros e; apply orb_true_iff in e as [e|e]; apply orb_true_iff; auto.
Qed.

Lemma full_extra_into ms t : forall g, In g (full_extra sig as_full is_top known ms t) -> In g (object_grades h ms t).
Proof. apply (extra_into sig (eqb_const sig) as_brep _ (fun _ _ _ => []) kernel_cells ms t). Qed.

Lemma kernel_stable : hook_stable h.
Proof.
  split.
  - intros r t A _ _. apply join_le; apply verdict_of_incl; intros m.
    + apply full_marks_subst. exact eqb_refl.
    + apply sub_marks_subst. exact eqb_refl.
  - intros ms ns r t scope kept. apply (grades_subst sig (eqb_const sig) as_brep).
    + intros ms' ns' r' t' _ _ g here. exists g. split; [lia|]. apply full_extra_into.
      exact (grades_of_incl _ _ (full_marks_subst sig as_full is_top known eqb_refl r' t') g here).
    + intros k ix A B _. apply grades_nil.
    + exact scope.
    + exact kept.
Qed.

Section Unfold.
Context (defs : definitions sig) (bodies : scoped_bodies sig defs).
Hypothesis separate : forall b ix r, brep_rule brep (eqb_const sig) b ix = Some r -> defs (brep b) = None.
Hypothesis known_free : forall k ix, known k ix = true -> defs k = None.
Hypothesis known_unfold : forall k ix, known k ix = true -> known k (unfold_data sig defs ix) = true.
Hypothesis top_unfold : forall T, is_top T = true -> is_top (unfold_tm sig defs T) = true.

Lemma kernel_cells_natural t A :
  verdict_le (cell_marks h t A) (cell_marks h (unfold_tm sig defs t) (unfold_ty sig defs A)).
Proof.
  cbn [cell_marks kernel_hooks grade_hooks cell_hook]. apply join_le; apply verdict_of_incl; intros m.
  - exact (full_marks_unfold sig as_full is_top known eqb_refl defs bodies known_free known_unfold top_unfold t m).
  - exact (sub_marks_unfold sig as_sub is_top known eqb_refl defs bodies known_free known_unfold top_unfold t A m).
Qed.

Lemma kernel_objects_natural ms t : grades_le (object_grades h ms t) (object_grades h ms (unfold_tm sig defs t)).
Proof.
  apply (grades_unfold sig brep (eqb_const sig) as_brep as_brep_sound); auto using eqb_const_sound.
  - intros k ix A B _. apply grades_nil.
  - intros ms' t' g here. exists g. split; [lia|]. apply full_extra_into.
    exact (grades_of_incl _ _ (full_marks_unfold sig as_full is_top known eqb_refl defs bodies
      known_free known_unfold top_unfold t') g here).
  - intros k ix A none. now contradiction none.
  - intros k ix A. apply grades_nil.
Qed.
End Unfold.
End Hook.
