(* Read a round trip along a map respected by both legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  ProductProjectionTyping SelfPullCellCoherences SelfPullSupportingCoherences UnaryArrowTransport.

Section Readback.
Context (A B C f g p q h k : tm).
Local Definition start := thenm A A C (thenm A B A f g) p.
Local Definition middle := thenm A B C f (thenm B A C g p).
Local Definition finish := thenm A B C f q.
Definition roundtrip_readback :=
  cylinder_endpoint_chain A C start finish p
    (cylinder_endpoint_chain A C start middle finish
      (assoc3 A B A C f g p) (wh A B C f (thenm B A C g p) q k)) h.

Theorem roundtrip_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B C)) ->
  derivable Σ (j_tm Γ h (eqm A C finish p)) ->
  derivable Σ (j_tm Γ k (eqm B C (thenm B A C g p) q)) ->
  derivable Σ (j_tm Γ roundtrip_readback (eqm A C start p)).
Proof.
  intros registry At Bt Ct ft gt pt qt ht kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Ct gt pt) as gp.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as fg.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Ct fg pt) as st.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft gp) as mt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft qt) as et.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Ct ft gt pt) as assoc.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry At Bt Ct ft gp qt kt) as aligned.
  pose proof (cylinder_endpoint_chain_typed _ _ A C start middle finish _ _ At Ct st mt et assoc aligned) as first.
  exact (cylinder_endpoint_chain_typed _ _ A C start finish p _ _ At Ct st et pt first ht).
Qed.
End Readback.
