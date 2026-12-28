From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.FreeStructure Require Import TypingWith Weakening.

Section Raw.
Context {K : Type}.

Fixpoint scoped_tm (n : nat) (t : Tm K) : Prop :=
  match t with
  | var i => i < n
  | coh _ _ s | former _ _ s => scoped_sub n s
  | cst _ => True
  end
with scoped_sub (n : nat) (s : Sub K) : Prop :=
  match s with
  | sub_empty => True
  | sub_extend r t => scoped_sub n r /\ scoped_tm n t
  end.

Fixpoint scoped_ty (n : nat) (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => scoped_ty n B /\ scoped_tm n t /\ scoped_tm n u
  end.

Lemma scoped_lookup n (s : Sub K) i :
  i < sub_len K s -> scoped_sub n s -> scoped_tm n (sub_lookup K s i).
Proof.
  induction s as [|r IH t]; cbn [sub_len sub_lookup scoped_sub].
  - lia.
  - intros bound [r_ok t_ok].
    destruct (Nat.eqb i (sub_len K r)) eqn:test; [exact t_ok|].
    apply Nat.eqb_neq in test. apply IH; [lia|exact r_ok].
Qed.

Fixpoint compose_assoc r (s u : Sub K) (ok : scoped_sub (sub_len K s) r) {struct r} :
  compose K (compose K r s) u = compose K r (compose K s u)
with subst_tm_assoc t (s u : Sub K) (ok : scoped_tm (sub_len K s) t) {struct t} :
  subst_tm K (subst_tm K t s) u = subst_tm K t (compose K s u).
Proof.
  - destruct r as [|r t]; [reflexivity|].
    destruct ok as [r_ok t_ok]. cbn [compose].
    f_equal; [apply compose_assoc | apply subst_tm_assoc]; assumption.
  - destruct t as [i|D A r|k|k ix r]; cbn [subst_tm].
    + symmetry. now apply lookup_compose.
    + f_equal. now apply compose_assoc.
    + reflexivity.
    + f_equal. now apply compose_assoc.
Qed.

Lemma subst_ty_assoc A (s u : Sub K) :
  scoped_ty (sub_len K s) A ->
  subst_ty (subst_ty A s) u = subst_ty A (compose K s u).
Proof.
  induction A as [|A IH t v]; [reflexivity|].
  intros [A_ok [t_ok v_ok]]. cbn [subst_ty].
  rewrite (IH A_ok), (subst_tm_assoc t s u t_ok), (subst_tm_assoc v s u v_ok).
  reflexivity.
Qed.

Fixpoint subst_tm_extend t (s : Sub K) u (ok : scoped_tm (sub_len K s) t) {struct t} :
  subst_tm K t (sub_extend s u) = subst_tm K t s
with compose_extend r (s : Sub K) u (ok : scoped_sub (sub_len K s) r) {struct r} :
  compose K r (sub_extend s u) = compose K r s.
Proof.
  - destruct t as [i|D A r|k|k ix r]; cbn [subst_tm sub_lookup].
    + cbn [scoped_tm] in ok.
      destruct (Nat.eqb i (sub_len K s)) eqn:test; [|reflexivity].
      apply Nat.eqb_eq in test. lia.
    + f_equal. now apply compose_extend.
    + reflexivity.
    + f_equal. now apply compose_extend.
  - destruct r as [|r t]; [reflexivity|].
    destruct ok as [r_ok t_ok]. cbn [compose].
    f_equal; [apply compose_extend | apply subst_tm_extend]; assumption.
Qed.

Lemma subst_ty_extend A (s : Sub K) u :
  scoped_ty (sub_len K s) A ->
  subst_ty A (sub_extend s u) = subst_ty A s.
Proof.
  induction A as [|A IH t v]; [reflexivity|].
  intros [A_ok [t_ok v_ok]]. cbn [subst_ty].
  rewrite (IH A_ok), (subst_tm_extend t s u t_ok), (subst_tm_extend v s u v_ok).
  reflexivity.
Qed.

End Raw.

Section Scope.
Context {K : Type}.

Lemma scoped_mono n m :
  (forall A : Ty K, scoped_ty n A -> n <= m -> scoped_ty m A) /\
  (forall t : Tm K, scoped_tm n t -> n <= m -> scoped_tm m t) /\
  (forall G : Ctx K, True) /\
  (forall s : Sub K, scoped_sub n s -> n <= m -> scoped_sub m s).
Proof.
  apply syntax_ind; simpl; intros; intuition eauto using Nat.lt_le_trans.
Qed.

Lemma subst_closed :
  (forall (A : Ty K) s, scoped_ty 0 A -> subst_ty A s = A) /\
  (forall (t : Tm K) s, scoped_tm 0 t -> subst_tm K t s = t) /\
  (forall G : Ctx K, True) /\
  (forall (r : Sub K) s, scoped_sub 0 r -> compose K r s = r).
Proof.
  apply syntax_ind; simpl; intros; try reflexivity; try lia;
    intuition (f_equal; eauto).
Qed.

Lemma subst_scoped n (s : Sub K) (s_ok : scoped_sub n s) :
  (forall A, scoped_ty (sub_len K s) A -> scoped_ty n (subst_ty A s)) /\
  (forall t, scoped_tm (sub_len K s) t -> scoped_tm n (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\
  (forall r, scoped_sub (sub_len K s) r -> scoped_sub n (compose K r s)).
Proof.
  apply syntax_ind; simpl; intros; intuition eauto using scoped_lookup.
Qed.

End Scope.

Section Typed.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).

Lemma ctx_prefix G A : wf_ctx sig side (extend G A) -> wf_ctx sig side G.
Proof. intros w. now inversion w. Qed.

Lemma ctx_type G A : wf_ctx sig side (extend G A) -> wf_ty sig side G A.
Proof. intros w. now inversion w. Qed.

Fixpoint ctx_lookup_scoped G (d : wf_ctx sig side G) i A
    (found : lookup G i = Some A) {struct d} : scoped_ty (len G) A
with ty_scoped G A (d : wf_ty sig side G A) {struct d} : scoped_ty (len G) A
with tm_scoped G t A (d : wf_tm sig side G t A) {struct d} : scoped_tm (len G) t
with tm_type_scoped G t A (d : wf_tm sig side G t A) {struct d} : scoped_ty (len G) A
with sub_scoped G s D (d : wf_sub sig side G s D) {struct d} :
    scoped_sub (len G) s /\ sub_len K s = len D.
Proof.
  - destruct d as [|G B w b]; [discriminate|].
    cbn [lookup] in found.
    apply (proj1 (scoped_mono (len G) (S (len G)))); [|lia].
    destruct (Nat.eqb i (len G)) eqn:test.
    + injection found as <-. exact (ty_scoped G B b).
    + exact (ctx_lookup_scoped G w i A found).
  - destruct d as [G w|G A t u dt du].
    + exact I.
    + split; [exact (tm_type_scoped G t A dt)|].
      split; [exact (tm_scoped G t A dt)|exact (tm_scoped G u A du)].
  - destruct d as [G i A w found | G D A t u s p w a test ds | G k w v].
    + exact (lookup_bound G i A found).
    + exact (proj1 (sub_scoped G s D ds)).
    + exact I.
  - destruct d as [G i A w found | G D A t u s p w a test ds | G k w v].
    + exact (ctx_lookup_scoped G w i A found).
    + destruct (sub_scoped G s D ds) as [s_ok length].
      apply (proj1 (subst_scoped (len G) s s_ok)).
      rewrite length. exact (ty_scoped D (arr A t u) a).
    + apply (proj1 (scoped_mono 0 (len G))); [apply closed | lia].
  - destruct d as [G w | G s D t A ds dt].
    + now split.
    + destruct (sub_scoped G s D ds) as [s_ok length].
      split.
      * exact (conj s_ok (tm_scoped G t (subst_ty A s) dt)).
      * cbn [sub_len len]. now rewrite length.
Qed.

Lemma typed_sub_lookup G s D (ds : wf_sub sig side G s D) :
  wf_ctx sig side D ->
  forall i A, lookup D i = Some A ->
    wf_tm sig side G (sub_lookup K s i) (subst_ty A s).
Proof.
  induction ds as [G w | G s D t B ds IH dt]; intros wD i A found.
  - discriminate.
  - cbn [lookup] in found. cbn [sub_lookup].
    pose proof (ctx_prefix D B wD) as prefix.
    pose proof (proj2 (sub_scoped G s D ds)) as length.
    rewrite length.
    destruct (Nat.eqb i (len D)) eqn:test.
    + injection found as <-.
      rewrite subst_ty_extend; [exact dt|].
      rewrite length. exact (ty_scoped D B (ctx_type D B wD)).
    + rewrite subst_ty_extend; [exact (IH prefix i A found)|].
      rewrite length. exact (ctx_lookup_scoped D prefix i A found).
Qed.

Fixpoint substitute_tm D t A (d : wf_tm sig side D t A) {struct d} :
  forall G s, wf_sub sig side G s D ->
    wf_tm sig side G (subst_tm K t s) (subst_ty A s)
with substitute_sub D r E (d : wf_sub sig side D r E) {struct d} :
  wf_ctx sig side E ->
  forall G s, wf_sub sig side G s D -> wf_sub sig side G (compose K r s) E.
Proof.
  - destruct d as [D i A w found | D E A t u r p w a test dr | D k w v];
      intros G s ds.
    + exact (typed_sub_lookup G s D ds w i A found).
    + cbn [subst_tm].
      assert (body_ok : scoped_ty (sub_len K r) (arr A t u)).
      { rewrite (proj2 (sub_scoped D r E dr)). exact (ty_scoped E (arr A t u) a). }
      rewrite subst_ty_assoc by exact body_ok.
      exact (wf_coh sig side G E A t u (compose K r s) p w a test
        (substitute_sub D r E dr w G s ds)).
    + cbn [subst_tm].
      rewrite (proj1 subst_closed (const_ty sig k) s (closed k)).
      exact (wf_cst sig side G k (substitution_ambient sig side G s D ds) v).
  - destruct d as [D w | D r E t A dr dt]; intros wE G s ds.
    + exact (wf_sub_empty sig side G (substitution_ambient sig side G s D ds)).
    + cbn [compose]. apply wf_sub_extend.
      * exact (substitute_sub D r E dr (ctx_prefix E A wE) G s ds).
      * assert (body_ok : scoped_ty (sub_len K r) A).
        { rewrite (proj2 (sub_scoped D r E dr)). exact (ty_scoped E A (ctx_type E A wE)). }
        rewrite <- subst_ty_assoc by exact body_ok.
        exact (substitute_tm D t (subst_ty A r) dt G s ds).
Defined.

Theorem substitute_ty D A (d : wf_ty sig side D A) G s :
  wf_sub sig side G s D -> wf_ty sig side G (subst_ty A s).
Proof.
  destruct d as [D w|D A t u dt du]; intros ds.
  - exact (wf_star sig side G (substitution_ambient sig side G s D ds)).
  - cbn [subst_ty]. apply wf_arr.
    + exact (substitute_tm D t A dt G s ds).
    + exact (substitute_tm D u A du G s ds).
Qed.

End Typed.
