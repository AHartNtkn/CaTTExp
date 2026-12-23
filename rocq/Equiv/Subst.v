(* Substitution is admissible for the kernel without marks: if Γ ⊢ t : A
   and σ : Δ → Γ, then Δ ⊢ t[σ] : A[σ]. Also for types, witnesses and
   substitutions. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules.
Import ListNotations.

Definition scoped (n : nat) (xs : list nat) := forall i, In i xs -> i < n.

Lemma scoped_app n xs ys : scoped n (xs ++ ys) <-> scoped n xs /\ scoped n ys.
Proof.
  unfold scoped; split.
  - intros h; split; intros i k; apply h; apply in_or_app; auto.
  - intros [h k] i [e|e]%in_app_or; auto.
Qed.

Lemma sub_len_compose r s : sub_len (compose r s) = sub_len r.
Proof. induction r; cbn; auto. Qed.

Lemma lookup_compose r s i : i < sub_len r -> subst_tm (sub_lookup r i) s = sub_lookup (compose r s) i.
Proof.
  induction r as [|r IH t]; cbn; [lia|]. rewrite sub_len_compose.
  destruct (Nat.eqb_spec i (sub_len r)); auto. intros h. apply IH. lia.
Qed.

Ltac scoped_split :=
  repeat match goal with
  | [ h : scoped _ (_ ++ _) |- _ ] => apply scoped_app in h as [? ?]
  end.

Lemma assoc :
  (forall A, forall r s, scoped (sub_len r) (fv_ty A) -> subst_ty (subst_ty A r) s = subst_ty A (compose r s)) /\
  (forall t, forall r s, scoped (sub_len r) (fv_tm t) -> subst_tm (subst_tm t r) s = subst_tm t (compose r s)) /\
  (forall w, forall r s, scoped (sub_len r) (fv_wit w) -> subst_wit (subst_wit w r) s = subst_wit w (compose r s)) /\
  (forall G : Ctx, True) /\
  (forall q, forall r s, scoped (sub_len r) (fv_sub q) -> compose (compose q r) s = compose q (compose r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm subst_wit compose fv_ty fv_tm fv_wit fv_sub] in *;
    scoped_split; f_equal; auto.
  apply lookup_compose. apply H. now left.
Qed.

(* The generic sphere depends on the shape of A only; its substitution
   reads A's boundary. *)
Lemma sphere_subst A s :
  sphere (subst_ty A s) = let '(Sp, G, r) := sphere A in (Sp, G, compose r s).
Proof.
  induction A as [|B IH t u|B IH t u]; cbn; auto;
    rewrite IH; destruct (sphere B) as [[Sp G] r]; reflexivity.
Qed.

Lemma comp_subst A x y z p q s :
  subst_tm (comp A x y z p q) s = comp (subst_ty A s) (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (subst_tm q s).
Proof.
  unfold comp, comp_ctx. rewrite sphere_subst. destruct (sphere A) as [[Sp G] r]. reflexivity.
Qed.
Lemma unit_subst A x s : subst_tm (unit A x) s = unit (subst_ty A s) (subst_tm x s).
Proof. unfold unit, unit_ctx. rewrite sphere_subst. destruct (sphere A) as [[Sp G] r]. reflexivity. Qed.
Lemma bar_subst A a b c s :
  subst_tm (bar A a b c) s = bar (subst_ty A s) (subst_tm a s) (subst_tm b s) (subst_tm c s).
Proof.
  unfold bar. rewrite sphere_subst. pose proof (unit_subst A a s) as e.
  destruct (sphere A) as [[Sp G] r]. cbn. f_equal. exact e.
Qed.

Lemma scoped_mono n m xs : n <= m -> scoped n xs -> scoped m xs.
Proof. intros h k i e. specialize (k i e). lia. Qed.

(* A substitution may be extended past the variables a term mentions. *)
Lemma extend_irrelevant :
  (forall A, forall r t, scoped (sub_len r) (fv_ty A) -> subst_ty A (sub_extend r t) = subst_ty A r) /\
  (forall u, forall r t, scoped (sub_len r) (fv_tm u) -> subst_tm u (sub_extend r t) = subst_tm u r) /\
  (forall w, forall r t, scoped (sub_len r) (fv_wit w) -> subst_wit w (sub_extend r t) = subst_wit w r) /\
  (forall G : Ctx, True) /\
  (forall q, forall r t, scoped (sub_len r) (fv_sub q) -> compose q (sub_extend r t) = compose q r).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm subst_wit compose fv_ty fv_tm fv_wit fv_sub sub_lookup] in *;
    scoped_split; f_equal; auto.
  assert (h : n < sub_len r) by (apply H; now left).
  destruct (Nat.eqb_spec n (sub_len r)); [lia|reflexivity].
Qed.

Lemma lookup_len G i A : lookup G i = Some A -> i < len G.
Proof.
  induction G as [|G IH B]; cbn; [discriminate|].
  destruct (Nat.eqb_spec i (len G)); [lia|]. intros e. specialize (IH e). lia.
Qed.

Section Admissible.
Variable eqv_coh : bool.
Variable coh_case op_case : Ctx -> Ty -> Tm -> Tm -> bool.
Variable pasting : Ctx -> bool.
Local Notation wf_ctx := (wf_ctx eqv_coh coh_case op_case pasting).
Local Notation wf_ty := (wf_ty eqv_coh coh_case op_case pasting).
Local Notation has_ty := (has_ty eqv_coh coh_case op_case pasting).
Local Notation wit_ok := (wit_ok eqv_coh coh_case op_case pasting).
Local Notation wf_sub := (wf_sub eqv_coh coh_case op_case pasting).

Lemma typing_scoped :
  (forall G, wf_ctx G -> True) /\
  (forall G A, wf_ty G A -> scoped (len G) (fv_ty A)) /\
  (forall G t A, has_ty G t A -> scoped (len G) (fv_tm t)) /\
  (forall G t A a b w, wit_ok G t A a b w -> scoped (len G) (fv_wit w)) /\
  (forall G s D, wf_sub G s D -> scoped (len G) (fv_sub s) /\ sub_len s = len D).
Proof.
  apply typing_ind; intros; cbn [fv_ty fv_tm fv_wit fv_sub sub_len len] in *;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    rewrite ?scoped_app; repeat split; auto;
    try solve [intros ? []]; try congruence.
  all: try (intros j [<-|[]]; eapply lookup_len; eauto).
Qed.

Lemma lookup_scoped G i A : wf_ctx G -> lookup G i = Some A -> scoped (len G) (fv_ty A).
Proof.
  intros wf. induction wf as [|G B wf IH wB]; cbn; [discriminate|].
  destruct (Nat.eqb_spec i (len G)).
  - intros [= <-]. apply (scoped_mono (len G)); [lia|]. now apply (proj1 (proj2 typing_scoped)) in wB.
  - intros e. apply (scoped_mono (len G)); [lia|auto].
Qed.

Lemma var_subst G i A X s : wf_ctx G -> lookup G i = Some A -> wf_sub X s G ->
  has_ty X (sub_lookup s i) (subst_ty A s).
Proof.
  intros wf. revert i A X s. induction wf as [|G B wf IH wB]; cbn; [discriminate|].
  intros i A X s e ws. inversion ws as [|? r ? t ? wr ht]; subst. cbn.
  pose proof (proj2 (proj2 (proj2 (proj2 typing_scoped))) _ _ _ wr) as [_ lr].
  destruct (Nat.eqb_spec i (len G)) as [->|ne].
  - injection e as <-. rewrite lr, Nat.eqb_refl, (proj1 extend_irrelevant); auto.
    rewrite lr. now apply (proj1 (proj2 typing_scoped)) in wB.
  - rewrite <- lr in ne. apply Nat.eqb_neq in ne. rewrite ne, (proj1 extend_irrelevant); auto.
    rewrite lr. eapply lookup_scoped; eauto.
Qed.

Ltac scopes :=
  repeat match goal with
  | [ h : wf_ty _ _ |- _ ] =>
      let k := fresh in pose proof (proj1 (proj2 typing_scoped) _ _ h) as k; revert h
  | [ h : has_ty _ _ _ |- _ ] =>
      let k := fresh in pose proof (proj1 (proj2 (proj2 typing_scoped)) _ _ _ h) as k; revert h
  | [ h : wf_sub _ _ _ |- _ ] =>
      let k := fresh in pose proof (proj2 (proj2 (proj2 (proj2 typing_scoped))) _ _ _ h) as [k ?]; revert h
  end; intros.

Ltac sc :=
  cbn [len motive_ctx sub_len] in *;
  repeat match goal with e : sub_len _ = _ |- _ => rewrite e; clear e end; assumption.

Ltac specialize_ihs :=
  repeat match goal with
  | [ IH : forall X s, wf_ctx ?G -> wf_sub X s ?G -> _, hc : wf_ctx ?G, hs : wf_sub _ _ ?G |- _ ] =>
      specialize (IH _ _ hc hs)
  | [ IH : wf_ctx ?D -> forall X s, wf_ctx ?G -> wf_sub X s ?G -> _,
      hD : wf_ctx ?D, hc : wf_ctx ?G, hs : wf_sub _ _ ?G |- _ ] =>
      specialize (IH hD _ _ hc hs)
  end.

Ltac normalize :=
  repeat match goal with
  | [ h : context [subst_ty (subst_ty ?A ?r) ?q] |- _ ] => rewrite ((proj1 assoc) A r q) in h by sc
  | [ h : context [subst_tm (subst_tm ?a ?r) ?q] |- _ ] => rewrite ((proj1 (proj2 assoc)) a r q) in h by sc
  | [ |- context [subst_ty (subst_ty ?A ?r) ?q] ] => rewrite ((proj1 assoc) A r q) by sc
  | [ |- context [subst_tm (subst_tm ?a ?r) ?q] ] => rewrite ((proj1 (proj2 assoc)) a r q) by sc
  | _ => progress cbn [compose subst_tm subst_ty] in *
  end.

Theorem substitution :
  (forall G, wf_ctx G -> True) /\
  (forall G A, wf_ty G A -> forall X s, wf_ctx G -> wf_sub X s G -> wf_ty X (subst_ty A s)) /\
  (forall G t A, has_ty G t A -> forall X s, wf_ctx G -> wf_sub X s G -> has_ty X (subst_tm t s) (subst_ty A s)) /\
  (forall G t A a b w, wit_ok G t A a b w -> forall X s, wf_ctx G -> wf_sub X s G ->
     wit_ok X (subst_tm t s) (subst_ty A s) (subst_tm a s) (subst_tm b s) (subst_wit w s)) /\
  (forall G r D, wf_sub G r D -> wf_ctx D -> forall X s, wf_ctx G -> wf_sub X s G -> wf_sub X (compose r s) D).
Proof.
  apply typing_ind; intros; cbn [subst_ty subst_tm subst_wit compose] in *.
  all: try solve [econstructor; eauto].
  all: try solve [eapply var_subst; eauto].
  - constructor; auto. destruct A; auto.
  - scopes. rewrite (proj1 assoc) by sc. constructor; auto.
  - scopes. specialize_ihs. normalize. econstructor; eauto.
  - scopes. specialize_ihs. normalize. econstructor; eauto.
  - rewrite bar_subst. econstructor; eauto.
  - specialize (H _ _ H3 H4). specialize (H0 _ _ H3 H4). specialize (H1 _ _ H3 H4). specialize (H2 _ _ H3 H4).
    cbn [subst_ty] in *. rewrite !comp_subst, !unit_subst in *. econstructor; eauto.
  - constructor. destruct t as [| ? [] | | | | |]; cbn in *; auto; discriminate.
  - match goal with h : wf_ctx (extend _ _) |- _ => inversion h; subst end.
    scopes. specialize_ihs. normalize. econstructor; eauto.
Qed.

(* Weakening: with de Bruijn levels, a judgment in Γ holds in Γ, B as it is. *)
Theorem weakening :
  (forall G, wf_ctx G -> True) /\
  (forall G A, wf_ty G A -> forall B, wf_ty (extend G B) A) /\
  (forall G t A, has_ty G t A -> forall B, has_ty (extend G B) t A) /\
  (forall G t A a b w, wit_ok G t A a b w -> forall B, wit_ok (extend G B) t A a b w) /\
  (forall G r D, wf_sub G r D -> forall B, wf_sub (extend G B) r D).
Proof.
  apply typing_ind; intros; try solve [econstructor; eauto].
  constructor. cbn. pose proof (lookup_len _ _ _ e) as h.
  destruct (Nat.eqb_spec i (len G)); [lia|assumption].
Qed.

Lemma lookup_id s i : i < sub_len s -> sub_lookup (sub_extend s (var (sub_len s))) i = sub_lookup s i.
Proof. cbn. destruct (Nat.eqb_spec i (sub_len s)); [lia|reflexivity]. Qed.

Lemma sub_len_id n : sub_len (id_sub_n n) = n.
Proof. induction n; cbn; auto. Qed.
Lemma lookup_id_sub n i : i < n -> sub_lookup (id_sub_n n) i = var i.
Proof.
  induction n; cbn; [lia|]. rewrite sub_len_id. destruct (Nat.eqb_spec i n); [now subst|].
  intros h. apply IHn. lia.
Qed.

Lemma subst_id :
  (forall A n, scoped n (fv_ty A) -> subst_ty A (id_sub_n n) = A) /\
  (forall t n, scoped n (fv_tm t) -> subst_tm t (id_sub_n n) = t) /\
  (forall w n, scoped n (fv_wit w) -> subst_wit w (id_sub_n n) = w) /\
  (forall G : Ctx, True) /\
  (forall q n, scoped n (fv_sub q) -> compose q (id_sub_n n) = q).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm subst_wit compose fv_ty fv_tm fv_wit fv_sub] in *;
    scoped_split; f_equal; auto.
  apply lookup_id_sub. apply H. now left.
Qed.

(* The identity substitution: so (ind) with Θ := Γ and σ := id is the rule of
   the spec, displayed in Γ. *)
Theorem id_sub_ok G : wf_ctx G -> wf_sub G (id_sub G) G.
Proof.
  unfold id_sub. induction 1 as [|G A wf IH wA]; cbn; constructor.
  - now apply (proj2 (proj2 (proj2 (proj2 weakening)))).
  - rewrite (proj1 subst_id) by now apply (proj1 (proj2 typing_scoped)) in wA.
    constructor. cbn. now rewrite Nat.eqb_refl.
Qed.
End Admissible.
