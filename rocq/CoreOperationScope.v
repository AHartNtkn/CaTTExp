From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import TypingWith Weakening Subst GrayMarks CoreOperations.

Section Scope.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (heads : K -> option (operation_interface K)).
Context (coh_case op_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Local Notation mctx := (marked_ctx sig heads coh_case op_case).
Local Notation mty := (marked_ty sig heads coh_case op_case).
Local Notation mtm := (marked_tm sig heads coh_case op_case).
Local Notation msub := (marked_sub sig heads coh_case op_case).
Hypothesis closed_constants : forall k, scoped_ty 0 (const_ty sig k).

Lemma marked_ctx_prefix ms G A : mctx ms (extend G A) -> mctx ms G.
Proof. intros d. now inversion d. Qed.

Lemma marked_ctx_entry ms G A : mctx ms (extend G A) -> mty ms G A.
Proof. intros d. now inversion d. Qed.

Fixpoint marked_lookup_scope ms G (d : mctx ms G) i A
    (found : lookup G i = Some A) {struct d} : scoped_ty i A
with marked_ty_scope ms G A (d : mty ms G A) {struct d} : scoped_ty (len G) A
with marked_tm_scope ms G t A (d : mtm ms G t A) {struct d} : scoped_tm (len G) t
with marked_tm_type_scope ms G t A (d : mtm ms G t A) {struct d} : scoped_ty (len G) A
with marked_sub_scope ms G s D ns (d : msub ms G s D ns) {struct d} :
    scoped_sub (len G) s /\ sub_len K s = len D.
Proof.
  - destruct d as [|G B w b]; [discriminate|].
    cbn [lookup] in found.
    destruct (Nat.eqb i (len G)) eqn:test.
    + apply Nat.eqb_eq in test. subst i. injection found as <-. exact (marked_ty_scope ms G B b).
    + exact (marked_lookup_scope ms G w i A found).
  - destruct d as [G w|G A t u dt du].
    + exact I.
    + split; [exact (marked_tm_type_scope ms G t A dt)|].
      split; [exact (marked_tm_scope ms G t A dt)|exact (marked_tm_scope ms G u A du)].
  - destruct d as [G i A w found|G name w valid|G D A t u s p w a test ds|G name head s found ds].
    + exact (lookup_bound G i A found).
    + exact I.
    + exact (proj1 (marked_sub_scope ms G s D nil ds)).
    + exact (proj1 (marked_sub_scope ms G s _ _ ds)).
  - destruct d as [G i A w found|G name w valid|G D A t u s p w a test ds|G name head s found ds].
    + pose proof (lookup_bound G i A found).
      exact (proj1 (scoped_mono i (len G)) A (marked_lookup_scope ms G w i A found) ltac:(lia)).
    + apply (proj1 (scoped_mono 0 (len G))); [apply closed_constants|lia].
    + destruct (marked_sub_scope ms G s D nil ds) as [scope len_s].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      exact (marked_ty_scope nil D (arr A t u) a).
    + destruct (marked_sub_scope ms G s _ _ ds) as [scope len_s].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      exact (operation_result_scoped head).
  - destruct d as [G ns w params|G s D t A ns ds dt params].
    + now split.
    + destruct (marked_sub_scope ms G s D nil ds) as [scope len_s].
      split.
      * exact (conj scope (marked_tm_scope ms G t (subst_ty A s) dt)).
      * cbn [sub_len len]. now rewrite len_s.
Qed.

Definition closed_context (D : Ctx K) :=
  forall i A, lookup D i = Some A -> scoped_ty i A.

Lemma closed_context_prefix D A : closed_context (extend D A) -> closed_context D.
Proof. intros closed i B found. exact (closed i B (lookup_extend D i B A found)). Qed.

Lemma closed_context_last D A : closed_context (extend D A) -> scoped_ty (len D) A.
Proof. intros closed. apply closed. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.

Lemma marked_lookup_sub ms G s D ns (ds : msub ms G s D ns) :
  closed_context D ->
  forall i A, lookup D i = Some A -> mtm ms G (sub_lookup K s i) (subst_ty A s).
Proof.
  induction ds as [ms G ns w params|ms G s D t B ns ds IH dt params]; intros wD i A found.
  - discriminate.
  - cbn [lookup] in found. cbn [sub_lookup].
    pose proof (closed_context_prefix D B wD) as prefix.
    pose proof (proj2 (marked_sub_scope ms G s D nil ds)) as len_s.
    rewrite len_s. destruct (Nat.eqb i (len D)) eqn:test.
    + injection found as <-. rewrite subst_ty_extend; [exact dt|].
      rewrite len_s. exact (closed_context_last D B wD).
    + rewrite subst_ty_extend; [exact (IH prefix i A found)|].
      rewrite len_s. pose proof (lookup_bound D i A found).
      eapply (proj1 (scoped_mono i (len D))); [exact (prefix i A found)|lia].
Qed.
End Scope.
