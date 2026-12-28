From Stdlib Require Import Arith.PeanoNat.
From CaTTExp.FreeStructure Require Import TypingWith Weakening Subst.

Section Identity.
Context {K : Type}.

Lemma id_sub_len n : sub_len K (id_sub_n K n) = n.
Proof. induction n; simpl; congruence. Qed.

Lemma lookup_id_sub n i : sub_lookup K (id_sub_n K n) i = var i.
Proof.
  induction n; [reflexivity|].
  cbn [id_sub_n sub_lookup]. rewrite id_sub_len.
  destruct (Nat.eqb i n) eqn:test; [now apply Nat.eqb_eq in test as ->|exact IHn].
Qed.

Lemma subst_identity n :
  (forall A : Ty K, subst_ty A (id_sub_n K n) = A) /\
  (forall t : Tm K, subst_tm K t (id_sub_n K n) = t) /\
  (forall G : Ctx K, True) /\
  (forall s : Sub K, compose K s (id_sub_n K n) = s).
Proof.
  apply syntax_ind; simpl; intros; auto using lookup_id_sub;
    f_equal; assumption.
Qed.

Lemma last_lookup (G : Ctx K) (A : Ty K) :
  lookup (extend G A) (len G) = Some A.
Proof. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.

End Identity.

Section Derived.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig side empty (const_ty sig k).

Lemma closed_ty_weaken G A :
  wf_ctx sig side G -> wf_ty sig side empty A -> wf_ty sig side G A.
Proof.
  intros w d. induction w as [|G B w IH b]; [exact d|].
  exact (weaken_ty sig side G A IH B (wf_extend sig side G B w b)).
Qed.

Lemma lookup_wf G i A : wf_ctx sig side G -> lookup G i = Some A -> wf_ty sig side G A.
Proof.
  intros w. induction w as [|G B w IH b]; intros found; [discriminate|].
  cbn [lookup] in found.
  eapply weaken_ty; [|exact (wf_extend sig side G B w b)].
  destruct (Nat.eqb i (len G)) eqn:test.
  - now injection found as <-.
  - exact (IH found).
Qed.

Theorem tm_type_wf G t A : wf_tm sig side G t A -> wf_ty sig side G A.
Proof.
  destruct 1 as [G i A w found|G D A t u s p w a test ds|G k w v].
  - exact (lookup_wf G i A w found).
  - exact (substitute_ty sig side closed D (arr A t u) a G s ds).
  - exact (closed_ty_weaken G (const_ty sig k) w (const_ty_wf k v)).
Qed.

Theorem dangling_wf G i A :
  dangling G i A -> wf_ctx sig side G * wf_tm sig side G (var i) A.
Proof.
  intros d. induction d as [|G x A d [w dx]|G f A x y d [w df]].
  - pose (w := wf_empty sig side).
    pose (w' := wf_extend sig side empty star w (wf_star sig side empty w)).
    exact (w', wf_var sig side _ 0 star w' eq_refl).
  - pose (w' := wf_extend sig side G A w (tm_type_wf G (var x) A dx)).
    pose (B := arr A (var x) (var (len G))).
    assert (b : wf_ty sig side (extend G A) B).
    { apply wf_arr.
      - exact (weaken_tm sig side G (var x) A dx A w').
      - exact (wf_var sig side _ _ A w' (last_lookup G A)). }
    pose (w'' := wf_extend sig side (extend G A) B w' b).
    exact (w'', wf_var sig side _ _ B w'' (last_lookup (extend G A) B)).
  - split; [exact w|].
    pose proof (tm_type_wf G (var f) (arr A (var x) (var y)) df) as a.
    now inversion a.
Qed.

Theorem pasting_wf G : pasting G -> wf_ctx sig side G.
Proof.
  intros [D i d]. exact (fst (dangling_wf D i star d)).
Qed.

Theorem id_sub_wf G : wf_ctx sig side G -> wf_sub sig side G (id_sub K G) G.
Proof.
  intros w. induction w as [|G A w IH a].
  - exact (wf_sub_empty sig side empty (wf_empty sig side)).
  - pose (w' := wf_extend sig side G A w a).
    change (wf_sub sig side (extend G A)
      (sub_extend (id_sub_n K (len G)) (var (len G))) (extend G A)).
    apply wf_sub_extend.
    + exact (weaken_sub sig side G (id_sub K G) G IH A w').
    + rewrite (proj1 (subst_identity (len G)) A).
      exact (wf_var sig side _ _ A w' (last_lookup G A)).
Qed.

End Derived.
