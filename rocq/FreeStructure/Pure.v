From CaTTExp.FreeStructure Require Import TypingWith CheckWith GraySupport.

Definition pure : Signature :=
  {| constants := Empty_set;
     eqb_const := fun k _ => match k with end;
     eqb_const_sound := fun k => match k with end;
     const_ty := fun k => match k with end;
     valid := fun k => match k with end;
     valid_dec := fun k => match k with end |}.

Definition infer_pure := infer pure gray_side.

Theorem infer_pure_correct G t A :
  (infer_pure G t = Some A -> wf_tm pure gray_side G t A) *
  (wf_tm pure gray_side G t A -> infer_pure G t = Some A).
Proof.
  split; [apply infer_sound|].
  apply infer_complete; intros [].
Qed.
