From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import TypingWith.

Section Raw.
Context {K : Type}.

Definition poles : Ctx K := extend (extend empty star) star.
Definition pole_arrow : Ty K := arr star (var 0) (var 1).
Definition pole_sub : Sub K := sub_extend (sub_extend sub_empty (var 0)) (var 1).

Fixpoint suspend_ty (A : Ty K) : Ty K :=
  match A with
  | star => pole_arrow
  | arr B t u => arr (suspend_ty B) (suspend_tm t) (suspend_tm u)
  end
with suspend_tm (t : Tm K) : Tm K :=
  match t with
  | var i => var (S (S i))
  | coh D A s => coh (suspend_ctx D) (suspend_ty A) (suspend_sub s)
  | cst k => cst k
  | operation k D ms A s => operation k D ms A (suspend_sub s)
  end
with suspend_ctx (G : Ctx K) : Ctx K :=
  match G with
  | empty => poles
  | extend G' A => extend (suspend_ctx G') (suspend_ty A)
  end
with suspend_sub (s : Sub K) : Sub K :=
  match s with
  | sub_empty => pole_sub
  | sub_extend s' t => sub_extend (suspend_sub s') (suspend_tm t)
  end.

Fixpoint const_free_tm (t : Tm K) : Prop :=
  match t with
  | var _ => True
  | coh D A s => const_free_ctx D /\ const_free_ty A /\ const_free_sub s
  | cst _ | operation _ _ _ _ _ => False
  end
with const_free_ty (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => const_free_ty B /\ const_free_tm t /\ const_free_tm u
  end
with const_free_ctx (G : Ctx K) : Prop :=
  match G with
  | empty => True
  | extend G' A => const_free_ctx G' /\ const_free_ty A
  end
with const_free_sub (s : Sub K) : Prop :=
  match s with
  | sub_empty => True
  | sub_extend s' t => const_free_sub s' /\ const_free_tm t
  end.

Lemma suspend_len G : len (suspend_ctx G) = S (S (len G)).
Proof.
  induction G as [|G IH A]; [reflexivity|].
  change (S (len (suspend_ctx G)) = S (S (S (len G)))). now rewrite IH.
Qed.

Lemma suspend_sub_len s : sub_len K (suspend_sub s) = S (S (sub_len K s)).
Proof.
  induction s as [|s IH t]; [reflexivity|].
  change (S (sub_len K (suspend_sub s)) = S (S (S (sub_len K s)))). now rewrite IH.
Qed.

Lemma suspend_lookup G i A :
  lookup G i = Some A -> lookup (suspend_ctx G) (S (S i)) = Some (suspend_ty A).
Proof.
  induction G as [|G IH B]; [discriminate|].
  cbn [suspend_ctx lookup]. rewrite suspend_len.
  cbn [Nat.eqb].
  destruct (Nat.eqb i (len G)); [now intros [= ->]|apply IH].
Qed.

Lemma suspend_lookup_poles G :
  lookup (suspend_ctx G) 0 = Some star /\ lookup (suspend_ctx G) 1 = Some star.
Proof.
  induction G; [now split|].
  cbn [suspend_ctx lookup]. now rewrite suspend_len.
Qed.

Lemma suspend_sub_lookup s i :
  sub_lookup K (suspend_sub s) (S (S i)) = suspend_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; [reflexivity|].
  cbn [suspend_sub sub_lookup]. rewrite suspend_sub_len.
  cbn [Nat.eqb].
  destruct (Nat.eqb i (sub_len K s)); [reflexivity|exact IH].
Qed.

Lemma suspend_sub_lookup_poles s :
  sub_lookup K (suspend_sub s) 0 = var 0 /\ sub_lookup K (suspend_sub s) 1 = var 1.
Proof.
  induction s; [now split|].
  cbn [suspend_sub sub_lookup]. now rewrite suspend_sub_len.
Qed.

Lemma suspend_subst s :
  (forall A, suspend_ty (subst_ty A s) = subst_ty (suspend_ty A) (suspend_sub s)) /\
  (forall t, suspend_tm (subst_tm K t s) = subst_tm K (suspend_tm t) (suspend_sub s)) /\
  (forall G : Ctx K, True) /\
  (forall r, suspend_sub (compose K r s) = compose K (suspend_sub r) (suspend_sub s)).
Proof.
  destruct (suspend_sub_lookup_poles s) as [north south].
  apply syntax_ind; cbn [suspend_ty suspend_tm suspend_ctx suspend_sub subst_ty subst_tm compose];
    intros.
  - unfold pole_arrow. cbn [subst_ty subst_tm]. now rewrite north, south.
  - now f_equal.
  - symmetry. apply suspend_sub_lookup.
  - now f_equal.
  - reflexivity.
  - now f_equal.
  - exact I.
  - exact I.
  - unfold pole_sub. cbn [compose subst_tm]. now rewrite north, south.
  - now f_equal.
Qed.

Lemma suspend_dangling G i A :
  dangling G i A -> dangling (suspend_ctx G) (S (S i)) (suspend_ty A).
Proof.
  intros d. induction d as [|G x A d IH|G f A x y d IH].
  - exact (pse (extend empty star) 0 star pss).
  - cbn [suspend_ctx suspend_ty suspend_tm].
    rewrite <- (suspend_len G). now apply pse.
  - eapply psd. exact IH.
Qed.

Lemma suspend_pasting G : pasting G -> pasting (suspend_ctx G).
Proof.
  intros [D i d]. apply (ps _ 1).
  exact (psd (suspend_ctx D) (S (S i)) star 0 1 (suspend_dangling D i star d)).
Qed.

End Raw.

Section Typing.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis side_suspend : forall D A t u, pasting D -> side D A t u = true ->
  side (suspend_ctx D) (suspend_ty A) (suspend_tm t) (suspend_tm u) = true.

Local Definition poles_wf : wf_ctx sig side poles :=
  let w0 := wf_empty sig side in
  let w1 := wf_extend sig side empty star w0 (wf_star sig side empty w0) in
  wf_extend sig side (extend empty star) star w1 (wf_star sig side _ w1).

Fixpoint suspend_ctx_wf G (d : wf_ctx sig side G) {struct d} :
  const_free_ctx G -> wf_ctx sig side (suspend_ctx G)
with suspend_ty_wf G A (d : wf_ty sig side G A) {struct d} :
  const_free_ctx G -> const_free_ty A -> wf_ty sig side (suspend_ctx G) (suspend_ty A)
with suspend_tm_wf G t A (d : wf_tm sig side G t A) {struct d} :
  const_free_ctx G -> const_free_tm t -> wf_tm sig side (suspend_ctx G) (suspend_tm t) (suspend_ty A)
with suspend_sub_wf G s D (d : wf_sub sig side G s D) {struct d} :
  const_free_ctx G -> const_free_sub s ->
  wf_sub sig side (suspend_ctx G) (suspend_sub s) (suspend_ctx D).
Proof.
  - destruct d as [|G A w a]; intros free.
    + exact poles_wf.
    + destruct free as [G_free A_free]. apply wf_extend.
      * exact (suspend_ctx_wf G w G_free).
      * exact (suspend_ty_wf G A a G_free A_free).
  - destruct d as [G w|G A t u dt du]; intros G_free A_free.
    + destruct (suspend_lookup_poles G) as [north south].
      pose proof (suspend_ctx_wf G w G_free) as w'.
      exact (wf_arr sig side _ star (var 0) (var 1)
        (wf_var sig side _ 0 star w' north) (wf_var sig side _ 1 star w' south)).
    + destruct A_free as [_ [t_free u_free]]. apply wf_arr.
      * exact (suspend_tm_wf G t A dt G_free t_free).
      * exact (suspend_tm_wf G u A du G_free u_free).
  - destruct d as [G i A w found | G D A t u s p w a test ds | G k w v];
      intros G_free t_free.
    + exact (wf_var sig side _ _ _ (suspend_ctx_wf G w G_free)
        (suspend_lookup G i A found)).
    + destruct t_free as [D_free [A_free s_free]].
      rewrite (proj1 (suspend_subst s)).
      cbn [suspend_tm suspend_ty].
      apply wf_coh.
      * exact (suspend_pasting D p).
      * exact (suspend_ctx_wf D w D_free).
      * exact (suspend_ty_wf D (arr A t u) a D_free A_free).
      * exact (side_suspend D A t u p test).
      * exact (suspend_sub_wf G s D ds G_free s_free).
    + exact (False_rect _ t_free).
  - destruct d as [G w | G s D t A ds dt]; intros G_free s_free.
    + destruct (suspend_lookup_poles G) as [north south].
      pose proof (suspend_ctx_wf G w G_free) as w'.
      change (wf_sub sig side (suspend_ctx G) pole_sub poles).
      unfold poles, pole_sub.
      apply wf_sub_extend.
      * apply wf_sub_extend.
        -- exact (wf_sub_empty sig side _ w').
        -- exact (wf_var sig side _ 0 star w' north).
      * exact (wf_var sig side _ 1 star w' south).
    + destruct s_free as [prefix_free t_free].
      cbn [suspend_ctx suspend_sub]. apply wf_sub_extend.
      * exact (suspend_sub_wf G s D ds G_free prefix_free).
      * rewrite <- (proj1 (suspend_subst s)).
        exact (suspend_tm_wf G t (subst_ty A s) dt G_free t_free).
Defined.

End Typing.
