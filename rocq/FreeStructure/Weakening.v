From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.FreeStructure Require Import TypingWith.

Section Lookup.
Context {K : Type}.

Lemma lookup_bound (G : Ctx K) i A : lookup G i = Some A -> i < len G.
Proof.
  induction G as [|G IH B]; cbn [lookup len]; [discriminate|].
  destruct (Nat.eqb i (len G)) eqn:test.
  - intros _. apply Nat.eqb_eq in test. lia.
  - intros found. specialize (IH found). lia.
Qed.

Lemma lookup_extend (G : Ctx K) i A B :
  lookup G i = Some A -> lookup (extend G B) i = Some A.
Proof.
  intros found. pose proof (lookup_bound G i A found) as bound.
  cbn [lookup].
  destruct (Nat.eqb i (len G)) eqn:test; [|exact found].
  apply Nat.eqb_eq in test. lia.
Qed.

End Lookup.

Section Weakening.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

(* Extending a context preserves all older levels. Coherence bodies
   remain in their own context, so only their argument derivation moves. *)
Fixpoint weaken_ty G A (d : wf_ty sig side G A) {struct d} :
  forall B, wf_ctx sig side (extend G B) -> wf_ty sig side (extend G B) A
with weaken_tm G t A (d : wf_tm sig side G t A) {struct d} :
  forall B, wf_ctx sig side (extend G B) -> wf_tm sig side (extend G B) t A
with weaken_sub G s D (d : wf_sub sig side G s D) {struct d} :
  forall B, wf_ctx sig side (extend G B) -> wf_sub sig side (extend G B) s D.
Proof.
  - destruct d as [G w|G A t u dt du]; intros B extended.
    + now constructor.
    + apply wf_arr.
      * exact (weaken_tm G t A dt B extended).
      * exact (weaken_tm G u A du B extended).
  - destruct d as [G i A w found | G D A t u s p w a test ds | G k w v];
      intros B extended.
    + apply wf_var; [exact extended | now apply lookup_extend].
    + apply wf_coh.
      * exact p.
      * exact w.
      * exact a.
      * exact test.
      * exact (weaken_sub G s D ds B extended).
    + now apply wf_cst.
  - destruct d as [G w | G s D t A ds dt]; intros B extended.
    + now constructor.
    + apply wf_sub_extend.
      * exact (weaken_sub G s D ds B extended).
      * exact (weaken_tm G t (subst_ty A s) dt B extended).
Defined.

End Weakening.
