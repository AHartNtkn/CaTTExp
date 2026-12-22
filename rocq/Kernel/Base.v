From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import TypingWith Pure GraySupport GrayMarks Kernel.Rules Kernel.Marks Kernel.Typing.
Import ListNotations.

(* Without constants there are no formers, and the kernel is CaTT with the Gray
   side condition. Marks only record facts about its terms. *)
Section Base.
Context (rule_of : Empty_set -> Data Empty_set -> option (rule Empty_set)).
Local Notation side := (kernel_side rule_of).

Lemma shape_same :
  (forall A, shape_ty rule_of A = Some A) /\ (forall t, shape_tm rule_of t = Some t) /\
  (forall G, shape_ctx rule_of G = Some G) /\ (forall s, shape_sub rule_of s = Some s).
Proof.
  apply syntax_ind; intros; try contradiction; simpl;
    repeat match goal with H : _ = Some _ |- _ => try rewrite H; clear H end; reflexivity.
Qed.

Lemma side_same D A t u : side D A t u = gray_side D A t u.
Proof.
  unfold kernel_side, coherence_case, operation_case, shape_side, gray_side.
  destruct shape_same as (tys & tms & ctxs & _). now rewrite tys, !tms, ctxs.
Qed.

Local Notation ok_ctx := (ok_ctx pure rule_of).
Local Notation ok_ty := (ok_ty pure rule_of).
Local Notation ok_tm := (ok_tm pure rule_of).
Local Notation ok_sub := (ok_sub pure rule_of).

Fixpoint kernel_of_ctx ms G (d : wf_ctx pure gray_side G) : ok_ctx ms G
with kernel_of_ty ms G A (d : wf_ty pure gray_side G A) : ok_ty ms G A
with kernel_of_tm ms G t A (d : wf_tm pure gray_side G t A) : ok_tm ms G t A
with kernel_of_sub ms G s D (d : wf_sub pure gray_side G s D) : ok_sub ms G s D [].
Proof.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d as [G i A ctx found|G D A t u s past ctx a test args|G k ctx valid].
    + constructor; auto.
    + constructor; auto. now rewrite side_same.
    + destruct k.
  - destruct d; econstructor; eauto.
Defined.

Fixpoint base_of_ctx ms G (d : ok_ctx ms G) : wf_ctx pure gray_side G
with base_of_ty ms G A (d : ok_ty ms G A) : wf_ty pure gray_side G A
with base_of_tm ms G t A (d : ok_tm ms G t A) : wf_tm pure gray_side G t A
with base_of_sub ms G s D ns (d : ok_sub ms G s D ns) : wf_sub pure gray_side G s D.
Proof.
  - destruct d; constructor; eauto.
  - destruct d; constructor; eauto.
  - destruct d as [G i A ctx found|G D A t u s past ctx a test args|G k].
    + constructor; eauto.
    + constructor; eauto. now rewrite <- side_same.
    + destruct k.
  - destruct d; econstructor; eauto.
Defined.
End Base.
