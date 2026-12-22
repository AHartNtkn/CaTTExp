From CaTTExp Require Import TypingWith.

Section Transport.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (from to : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis accepts : forall D A t u, from D A t u = true -> to D A t u = true.

Fixpoint transport_ctx G (d : wf_ctx sig from G) {struct d} : wf_ctx sig to G
with transport_ty G A (d : wf_ty sig from G A) {struct d} : wf_ty sig to G A
with transport_tm G t A (d : wf_tm sig from G t A) {struct d} : wf_tm sig to G t A
with transport_sub G s D (d : wf_sub sig from G s D) {struct d} : wf_sub sig to G s D.
Proof.
  - destruct d as [|G A w a].
    + exact (wf_empty sig to).
    + exact (wf_extend sig to G A (transport_ctx G w) (transport_ty G A a)).
  - destruct d as [G w|G A t u dt du].
    + exact (wf_star sig to G (transport_ctx G w)).
    + exact (wf_arr sig to G A t u (transport_tm G t A dt) (transport_tm G u A du)).
  - destruct d as [G i A w found|G D A t u s p w atype test ds|G k w valid_k].
    + exact (wf_var sig to G i A (transport_ctx G w) found).
    + exact (wf_coh sig to G D A t u s p (transport_ctx D w)
        (transport_ty D (arr A t u) atype) (accepts D A t u test) (transport_sub G s D ds)).
    + exact (wf_cst sig to G k (transport_ctx G w) valid_k).
  - destruct d as [G w|G s D t A ds dt].
    + exact (wf_sub_empty sig to G (transport_ctx G w)).
    + exact (wf_sub_extend sig to G s D t A (transport_sub G s D ds)
        (transport_tm G t (subst_ty A s) dt)).
Defined.

End Transport.
