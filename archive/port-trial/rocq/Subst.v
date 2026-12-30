(* Admissibility of substitution, for every side condition (Subst.agda, Weakening.agda) *)
From Stdlib Require Import NArith List Bool Lia.
From CaTT Require Import Syntax Typing.
Open Scope N_scope.

Section Scope.
Context {K : Type}.
Fixpoint scty n (A : ty K) : Prop := match A with
  | star => True | arr A t u => scty n A /\ sctm n t /\ sctm n u end
with sctm n (t : tm K) := match t with var i => i < n | coh _ _ s => scsub n s | cst _ => True end
with scsub n (s : sub K) := match s with snil => True | scons s t => scsub n s /\ sctm n t end.

(* mutual induction on syntax, ignoring contexts *)
Ltac syn := match goal with |- ?P /\ ?Q /\ ?R =>
  enough (P /\ Q /\ (forall G : ctx K, True) /\ R) by tauto end; apply syn_mi; simpl; intros; auto.

Lemma sc_mono n m : n <= m ->
  (forall A, scty n A -> scty m A) /\ (forall t, sctm n t -> sctm m t) /\ (forall s, scsub n s -> scsub m s).
Proof. intro; syn; intuition lia. Qed.

Lemma lens_comp r s : lens (comp r s) = lens r (K:=K).
Proof. induction r; simpl; congruence. Qed.

Lemma lookups_comp r s i : i < lens r -> lookups (comp r s) i = sbtm (lookups r i) s (K:=K).
Proof.
  induction r; simpl; intros; [lia|]. rewrite lens_comp.
  destruct (N.eqb_spec i (lens r)); auto. apply IHr; lia.
Qed.

Lemma ext_ s x :
  (forall A, scty (lens s) A -> sbty A (scons s x) = sbty A s) /\
  (forall t, sctm (lens s) t -> sbtm t (scons s x) = sbtm t s) /\
  (forall r, scsub (lens s) r -> comp r (scons s x) = comp r s :> sub K).
Proof.
  syn; try (f_equal; intuition auto; fail).
  destruct (N.eqb_spec i (lens s)); auto; lia.
Qed.

Lemma assoc_ r s :
  (forall A, scty (lens r) A -> sbty (sbty A r) s = sbty A (comp r s)) /\
  (forall t, sctm (lens r) t -> sbtm (sbtm t r) s = sbtm t (comp r s)) /\
  (forall q, scsub (lens r) q -> comp (comp q r) s = comp q (comp r s) :> sub K).
Proof. syn; try (f_equal; intuition auto; fail). now rewrite lookups_comp. Qed.

Lemma closed_ s :
  (forall A, scty 0 A -> sbty A s = A) /\ (forall t, sctm 0 t -> sbtm t s = t) /\
  (forall r, scsub 0 r -> comp r s = r :> sub K).
Proof. syn; try (f_equal; intuition auto; fail). lia. Qed.

Lemma sc_lookup n s i : i < lens s -> scsub n s -> sctm n (lookups s i).
Proof.
  induction s; simpl; intros; [lia|].
  destruct (N.eqb_spec i (lens s)); [tauto|apply IHs; [lia|tauto]].
Qed.

Lemma sc_sub n s : scsub n s ->
  (forall A, scty (lens s) A -> scty n (sbty A s)) /\ (forall t, sctm (lens s) t -> sctm n (sbtm t s)) /\
  (forall r, scsub (lens s) r -> scsub n (comp r s)).
Proof. intro; syn; intuition auto. now apply sc_lookup. Qed.
End Scope.

Section Subst.
Context (S : Sig) (side : ctx S -> ty S -> tm S -> tm S -> bool).
Hypothesis closed : forall k, scty 0 (kty S k).
Local Abbreviation wfctx := (wfctx S side). Local Abbreviation wfty := (wfty S side).
Local Abbreviation wftm := (wftm S side). Local Abbreviation wfsub := (wfsub S side).

(* Well-typed syntax is scoped. *)
Lemma scoped :
  (forall G, wfctx G -> forall i A, lookup G i = Some A -> i < len G /\ scty (len G) A) /\
  (forall G A, wfty G A -> scty (len G) A) /\
  (forall G t A, wftm G t A -> sctm (len G) t /\ scty (len G) A) /\
  (forall G s D, wfsub G s D -> scsub (len G) s /\ lens s = len D).
Proof.
  apply wf_mi.
  - discriminate.
  - simpl. intros G A _ IH _ IA i B e. destruct (N.eqb_spec i (len G)).
    + injection e as <-. split; [lia|]. now apply (proj1 (sc_mono _ _ (N.le_succ_diag_r _))).
    + destruct (IH _ _ e). split; [lia|]. now apply (proj1 (sc_mono _ _ (N.le_succ_diag_r _))).
  - simpl; auto.
  - simpl; tauto.
  - intros G i A _ IH e. now apply IH.
  - intros G D A t u s _ _ _ _ IA _ _ [a l]. rewrite <- l in IA. split; auto. now apply sc_sub.
  - split; [exact I|]. now apply (proj1 (sc_mono _ _ (N.le_0_l _))).
  - simpl; auto.
  - simpl. intros G s D t A _ [a l] _ [b _]. rewrite l. auto.
Qed.

Lemma ty_sc G A : wfty G A -> scty (len G) A. Proof. apply scoped. Qed.
Lemma sub_len G s D : wfsub G s D -> lens s = len D. Proof. intro H; now apply scoped in H. Qed.
Lemma sub_ctx G s D : wfsub G s D -> wfctx G. Proof. induction 1; auto. Qed.

Lemma lookup_sub G i A : wfctx G -> lookup G i = Some A ->
  forall D s, wfsub D s G -> wftm D (lookups s i) (sbty A s).
Proof.
  induction G as [|G IH B]; simpl; [discriminate|]; intros w e D s h.
  inversion w; inversion h; subst. pose proof (sub_len _ _ _ H7) as l. simpl. rewrite l.
  destruct (N.eqb_spec i (len G)).
  - injection e as <-. rewrite (proj1 (ext_ s0 t)); auto. rewrite l. now apply ty_sc.
  - rewrite (proj1 (ext_ s0 t)); auto. rewrite l. now apply (proj1 scoped G H1 i).
Qed.

Theorem subst_ :
  (forall G, wfctx G -> True) /\
  (forall G A, wfty G A -> forall D s, wfsub D s G -> wfty D (sbty A s)) /\
  (forall G t A, wftm G t A -> forall D s, wfsub D s G -> wftm D (sbtm t s) (sbty A s)) /\
  (forall G r T, wfsub G r T -> wfctx T -> forall D s, wfsub D s G -> wfsub D (comp r s) T).
Proof.
  apply wf_mi; intros; auto; try (simpl; econstructor; eauto using sub_ctx; fail).
  - eapply lookup_sub; eauto.
  - rewrite (proj1 (assoc_ s s0)).
    + apply wf_coh; auto.
    + rewrite (sub_len _ _ _ H5). now apply ty_sc.
  - rewrite (proj1 (closed_ s)) by auto. constructor; eauto using sub_ctx.
  - inversion H3; subst. simpl. constructor; auto.
    rewrite <- (proj1 (assoc_ s s0)); auto.
    rewrite (sub_len _ _ _ H). now apply ty_sc.
Qed.

(* Weakening: levels never move. *)
Lemma lookup_wk G B i A : wfctx G -> lookup G i = Some A -> lookup (ext G B) i = Some A.
Proof.
  intros w e. simpl. destruct (N.eqb_spec i (len G)); auto.
  apply (proj1 scoped G w) in e; lia.
Qed.
Lemma wk B : (forall G, wfctx G -> True) /\
  (forall G A, wfty G A -> wfctx (ext G B) -> wfty (ext G B) A) /\
  (forall G t A, wftm G t A -> wfctx (ext G B) -> wftm (ext G B) t A) /\
  (forall G s D, wfsub G s D -> wfctx (ext G B) -> wfsub (ext G B) s D).
Proof. apply wf_mi; intros; auto; econstructor; eauto using lookup_wk. Qed.
End Subst.
