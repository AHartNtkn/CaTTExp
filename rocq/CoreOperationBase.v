From Stdlib Require Import Lists.List.
From CaTTExp Require Import TypingWith GrayMarks CoreOperations.
Import ListNotations.

Section Base.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (coh_case op_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Local Notation side := (marked_side sig coh_case op_case).
Let heads : K -> option (operation_interface K) := fun _ => None.
Local Notation mctx := (marked_ctx sig heads coh_case op_case).
Local Notation mty := (marked_ty sig heads coh_case op_case).
Local Notation mtm := (marked_tm sig heads coh_case op_case).
Local Notation msub := (marked_sub sig heads coh_case op_case).

Fixpoint mark_free_context G (d : wf_ctx sig side G) : mctx [] G
with mark_free_type G A (d : wf_ty sig side G A) : mty [] G A
with mark_free_term G t A (d : wf_tm sig side G t A) : mtm [] G t A
with mark_free_substitution G s D (d : wf_sub sig side G s D) : msub [] G s D [].
Proof.
  - destruct d as [|G A ctx ty]; [constructor|].
    exact (marked_extend _ _ _ _ [] G A (mark_free_context G ctx) (mark_free_type G A ty)).
  - destruct d as [G ctx|G A t u dt du].
    + exact (marked_star _ _ _ _ [] G (mark_free_context G ctx)).
    + exact (marked_arr _ _ _ _ [] G A t u (mark_free_term G t A dt) (mark_free_term G u A du)).
  - destruct d as [G i A ctx found|G D A t u s past ctx a test args|G k ctx valid].
    + exact (marked_var _ _ _ _ [] G i A (mark_free_context G ctx) found).
    + exact (marked_coh _ _ _ _ [] G D A t u s past (mark_free_context D ctx)
        (mark_free_type D _ a) test (mark_free_substitution G s D args)).
    + exact (marked_cst _ _ _ _ [] G k (mark_free_context G ctx) valid).
  - destruct d as [G ctx|G s D t A args term].
    + exact (marked_nil _ _ _ _ [] G [] (mark_free_context G ctx) eq_refl).
    + exact (marked_cons _ _ _ _ [] G s D t A [] (mark_free_substitution G s D args)
        (mark_free_term G t (subst_ty A s) term) eq_refl).
Qed.

Fixpoint forget_mark_context ms G (d : mctx ms G) : wf_ctx sig side G
with forget_mark_type ms G A (d : mty ms G A) : wf_ty sig side G A
with forget_mark_term ms G t A (d : mtm ms G t A) : wf_tm sig side G t A
with forget_mark_substitution ms G s D ns (d : msub ms G s D ns) : wf_sub sig side G s D.
Proof.
  - destruct d as [|G A ctx ty]; [constructor|].
    exact (wf_extend sig side G A (forget_mark_context ms G ctx) (forget_mark_type ms G A ty)).
  - destruct d as [G ctx|G A t u dt du].
    + exact (wf_star sig side G (forget_mark_context ms G ctx)).
    + exact (wf_arr sig side G A t u (forget_mark_term ms G t A dt) (forget_mark_term ms G u A du)).
  - destruct d as [G i A ctx found|G k ctx valid|G D A t u s past ctx a test args|G k head s found args].
    + exact (wf_var sig side G i A (forget_mark_context ms G ctx) found).
    + exact (wf_cst sig side G k (forget_mark_context ms G ctx) valid).
    + exact (wf_coh sig side G D A t u s past (forget_mark_context [] D ctx)
        (forget_mark_type [] D _ a) test (forget_mark_substitution ms G s D [] args)).
    + discriminate found.
  - destruct d as [G ns ctx marks_ok|G s D t A ns args term marks_ok].
    + exact (wf_sub_empty sig side G (forget_mark_context ms G ctx)).
    + exact (wf_sub_extend sig side G s D t A (forget_mark_substitution ms G s D [] args)
        (forget_mark_term ms G t (subst_ty A s) term)).
Qed.
End Base.
