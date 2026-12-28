From CaTTExp Require Import TypingWith TypingMonotone CheckWith GraySupport GraySymbolicRule Pure.

Definition infer_symbolic := infer pure symbolic_side.

Theorem infer_symbolic_sound G t A :
  infer_symbolic G t = Some A -> wf_tm pure gray_side G t A.
Proof.
  intros accepted.
  apply (transport_tm pure symbolic_side gray_side).
  - intros D B s u. now rewrite symbolic_side_correct.
  - exact (infer_sound pure symbolic_side G t A accepted).
Qed.

Theorem infer_symbolic_complete G t A :
  wf_tm pure gray_side G t A -> infer_symbolic G t = Some A.
Proof.
  intros derivation.
  apply infer_complete; try (intros []).
  apply (transport_tm pure gray_side symbolic_side).
  - intros D B s u. now rewrite symbolic_side_correct.
  - exact derivation.
Qed.
