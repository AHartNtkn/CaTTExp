From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax TypingWith.
Import ListNotations.

(* The total duality D = D_{2,3,...} of notes/kernel-duality.md on raw syntax.

   D reverses every cell of dimension >= 2 of the ambient: a type arr A t u
   with dim A >= 1 becomes arr (D A) (D u) (D t). Objects and maps keep
   their direction. Variables, and the order of context entries, are kept.
   So D sends any context, Desc^mu included, to a context of the same shape.

   A coherence is the one place where the order of entries matters, because
   its context must be a pasting context and the reversed context is not one.
   For instance the reversed (x, y, f, g, a : f => g) is not built by (pse).
   So D on a coherence is parameterised by a coherence duality:
   - cd D, the dual pasting context;
   - ct D X, which moves a type X over D to cd D along the variable
     correspondence (it is applied to the dual of the coherence type);
   - cq D j, the entry of D that entry j of cd D comes from.
   The arguments are reordered by cq. The instance is the reversal of the
   children at depth >= 1 of the Batanin tree of D. This file proves the laws
   that do not depend on that instance, with its properties as premises
   (Section hypotheses), as Suspension.v does for the side condition.

   Formers map their kind by dk (for DESC, v = + to v = -) and dualize their
   data entrywise. Typing preservation (dual_wf_* ) is for the typing of
   TypingWith.v, which has rules for variables, coherences and constants only:
   for formers only the raw map and its substitution law are proved here.
   The premise coh_dual is the whole coherence case: cd D is pasting, the dual
   type is well formed, the side condition holds, the reordered arguments
   typecheck, and the type equation holds. *)

Section Dual.
Context {K : Type} (dk : K -> K).
Context (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K) (cq : Ctx K -> nat -> nat).

(* reorder q r: entry j is entry q j of r, read only inside r's range. *)
Fixpoint reorder_upto (q : nat -> nat) (r : Sub K) (n : nat) : Sub K :=
  match n with
  | 0 => sub_empty
  | S m => sub_extend (reorder_upto q r m)
             (if Nat.ltb (q m) (sub_len K r) then sub_lookup K r (q m) else sub_lookup K r m)
  end.

Definition reorder (q : nat -> nat) (r : Sub K) : Sub K := reorder_upto q r (sub_len K r).

Fixpoint dual_ty (A : Ty K) : Ty K :=
  match A with
  | star => star
  | arr B t u =>
      if Nat.eqb (dim K B) 0 then arr (dual_ty B) (dual_tm t) (dual_tm u)
      else arr (dual_ty B) (dual_tm u) (dual_tm t)
  end
with dual_tm (t : Tm K) : Tm K :=
  match t with
  | var i => var i
  | coh G A s => coh (cd G) (ct G (dual_ty A)) (reorder (cq G) (dual_sub s))
  | cst k => cst (dk k)
  | former k ix s => former (dk k) (dual_data ix) (dual_sub s)
  end
with dual_ctx (G : Ctx K) : Ctx K :=
  match G with
  | empty => empty
  | extend G' A => extend (dual_ctx G') (dual_ty A)
  end
with dual_sub (s : Sub K) : Sub K :=
  match s with
  | sub_empty => sub_empty
  | sub_extend s' t => sub_extend (dual_sub s') (dual_tm t)
  end
with dual_data (d : Data K) : Data K :=
  match d with
  | d_nil => d_nil
  | d_ctx G ms d' => d_ctx (dual_ctx G) ms (dual_data d')
  | d_ty A d' => d_ty (dual_ty A) (dual_data d')
  | d_tm t d' => d_tm (dual_tm t) (dual_data d')
  | d_sub s d' => d_sub (dual_sub s) (dual_data d')
  end.

(* Shape facts. *)

Lemma dual_ty_dim A : dim K (dual_ty A) = dim K A.
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  simpl. destruct (Nat.eqb (dim K B) 0); simpl; now rewrite IH.
Qed.

Lemma subst_ty_dim A (s : Sub K) : dim K (subst_ty A s) = dim K A.
Proof. induction A; simpl; congruence. Qed.

Lemma dual_sub_len s : sub_len K (dual_sub s) = sub_len K s.
Proof. induction s; simpl; congruence. Qed.

Lemma dual_ctx_len G : len (dual_ctx G) = len G.
Proof. induction G; simpl; congruence. Qed.

Lemma dual_sub_lookup s i : sub_lookup K (dual_sub s) i = dual_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; [reflexivity|].
  simpl. rewrite dual_sub_len. now destruct (Nat.eqb i (sub_len K s)).
Qed.

Lemma dual_ctx_lookup G i : lookup (dual_ctx G) i = option_map dual_ty (lookup G i).
Proof.
  induction G as [|G IH A]; [reflexivity|].
  simpl. rewrite dual_ctx_len. now destruct (Nat.eqb i (len G)).
Qed.

(* Reordering commutes with the dual and with composition. *)

Lemma reorder_upto_len q r n : sub_len K (reorder_upto q r n) = n.
Proof. induction n; simpl; congruence. Qed.

Lemma reorder_len q r : sub_len K (reorder q r) = sub_len K r.
Proof. apply reorder_upto_len. Qed.

Lemma dual_reorder_upto q r n :
  dual_sub (reorder_upto q r n) = reorder_upto q (dual_sub r) n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  simpl. rewrite IH, dual_sub_len, !dual_sub_lookup.
  now destruct (Nat.ltb (q n) (sub_len K r)).
Qed.

Lemma dual_reorder q r : dual_sub (reorder q r) = reorder q (dual_sub r).
Proof. unfold reorder. now rewrite dual_reorder_upto, dual_sub_len. Qed.

Lemma reorder_upto_compose q r s n :
  n <= sub_len K r ->
  reorder_upto q (compose K r s) n = compose K (reorder_upto q r n) s.
Proof.
  induction n as [|n IH]; intros bound; [reflexivity|].
  simpl. rewrite IH by lia. rewrite compose_length. f_equal.
  destruct (Nat.ltb (q n) (sub_len K r)) eqn:inside.
  - apply Nat.ltb_lt in inside. now apply lookup_compose.
  - apply lookup_compose. lia.
Qed.

Lemma reorder_compose q r s : reorder q (compose K r s) = compose K (reorder q r) s.
Proof.
  unfold reorder. rewrite compose_length. now apply reorder_upto_compose.
Qed.

(* D commutes with substitution. *)

Theorem dual_subst :
  (forall A s, dual_ty (subst_ty A s) = subst_ty (dual_ty A) (dual_sub s)) /\
  (forall t s, dual_tm (subst_tm K t s) = subst_tm K (dual_tm t) (dual_sub s)) /\
  (forall (G : Ctx K), True) /\
  (forall r s, dual_sub (compose K r s) = compose K (dual_sub r) (dual_sub s)).
Proof.
  apply syntax_ind; intros; simpl; try exact I.
  - reflexivity.
  - rewrite subst_ty_dim. destruct (Nat.eqb (dim K A) 0); now rewrite H, H0, H1.
  - symmetry. apply dual_sub_lookup.
  - now rewrite H1, reorder_compose.
  - reflexivity.
  - now rewrite H.
  - reflexivity.
  - now rewrite H, H0.
Qed.

Corollary dual_subst_ty A s : dual_ty (subst_ty A s) = subst_ty (dual_ty A) (dual_sub s).
Proof. apply dual_subst. Qed.

Corollary dual_subst_tm t s : dual_tm (subst_tm K t s) = subst_tm K (dual_tm t) (dual_sub s).
Proof. apply dual_subst. Qed.

Corollary dual_compose r s : dual_sub (compose K r s) = compose K (dual_sub r) (dual_sub s).
Proof. apply dual_subst. Qed.

(* Involutivity. It needs the coherence duality to be involutive, and the
   coherences of the term to be well formed: a pasting context, a coherence
   type that is itself well formed in this sense, and as many arguments as
   entries. Typing guarantees this. The premises on (cd, ct, cq) are asked only
   there. On arguments of the wrong length reordering loses entries, so
   ct_invol fails for unrestricted raw types. *)

Fixpoint coh_args_tm (t : Tm K) : Prop :=
  match t with
  | var _ | cst _ => True
  | coh G A s => inhabited (pasting G) /\ coh_args_ty A /\ sub_len K s = len G /\ coh_args_sub s
  | former _ ix s => coh_args_data ix /\ coh_args_sub s
  end
with coh_args_sub (s : Sub K) : Prop :=
  match s with
  | sub_empty => True
  | sub_extend s' t => coh_args_sub s' /\ coh_args_tm t
  end
with coh_args_ty (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => coh_args_ty B /\ coh_args_tm t /\ coh_args_tm u
  end
with coh_args_ctx (G : Ctx K) : Prop :=
  match G with
  | empty => True
  | extend G' A => coh_args_ctx G' /\ coh_args_ty A
  end
with coh_args_data (d : Data K) : Prop :=
  match d with
  | d_nil => True
  | d_ctx G _ d' => coh_args_ctx G /\ coh_args_data d'
  | d_ty A d' => coh_args_ty A /\ coh_args_data d'
  | d_tm t d' => coh_args_tm t /\ coh_args_data d'
  | d_sub s d' => coh_args_sub s /\ coh_args_data d'
  end.

Hypothesis dk_invol : forall k, dk (dk k) = k.
Hypothesis cd_pasting : forall G, inhabited (pasting G) -> inhabited (pasting (cd G)).
Hypothesis cd_invol : forall G, inhabited (pasting G) -> cd (cd G) = G.
Hypothesis cd_len : forall G, inhabited (pasting G) -> len (cd G) = len G.
Hypothesis ct_invol : forall G A, inhabited (pasting G) -> coh_args_ty A -> ct (cd G) (ct G A) = A.
Hypothesis ct_dual : forall G A, inhabited (pasting G) -> dual_ty (ct G A) = ct G (dual_ty A).
Hypothesis cq_range : forall G j, inhabited (pasting G) -> j < len G -> cq G j < len G.
Hypothesis cq_invol : forall G j, inhabited (pasting G) -> j < len G -> cq G (cq (cd G) j) = j.

Lemma sub_eq_lookup (r s : Sub K) :
  sub_len K r = sub_len K s ->
  (forall j, j < sub_len K r -> sub_lookup K r j = sub_lookup K s j) -> r = s.
Proof.
  revert s. induction r as [|r IH t]; intros [|s u]; simpl; try discriminate; [reflexivity|].
  intros same at_j. injection same as same'. f_equal.
  - apply IH; [exact same'|]. intros j bound.
    specialize (at_j j). rewrite <- same' in at_j.
    destruct (Nat.eqb j (sub_len K r)) eqn:last; [apply Nat.eqb_eq in last; lia|].
    apply at_j. lia.
  - specialize (at_j (sub_len K r)). rewrite <- same', Nat.eqb_refl in at_j. apply at_j. lia.
Qed.

Lemma reorder_upto_lookup q r n j :
  j < n -> sub_lookup K (reorder_upto q r n) j =
    if Nat.ltb (q j) (sub_len K r) then sub_lookup K r (q j) else sub_lookup K r j.
Proof.
  induction n as [|n IH]; intros bound; [lia|].
  simpl. rewrite reorder_upto_len.
  destruct (Nat.eqb j n) eqn:last.
  - apply Nat.eqb_eq in last. now subst.
  - apply Nat.eqb_neq in last. apply IH. lia.
Qed.

Lemma reorder_invol G r :
  inhabited (pasting G) -> sub_len K r = len G ->
  reorder (cq (cd G)) (reorder (cq G) r) = r.
Proof.
  intros ps same. apply sub_eq_lookup.
  - now rewrite !reorder_len.
  - rewrite !reorder_len. intros j bound.
    unfold reorder at 1. rewrite reorder_len.
    rewrite reorder_upto_lookup by exact bound. rewrite reorder_len.
    assert (inner : cq (cd G) j < sub_len K r).
    { rewrite same. rewrite <- (cd_len G ps). apply cq_range; [auto|]. rewrite cd_len by exact ps. lia. }
    rewrite (proj2 (Nat.ltb_lt _ _) inner).
    unfold reorder. rewrite reorder_upto_lookup by exact inner.
    rewrite cq_invol by (exact ps || lia).
    now rewrite (proj2 (Nat.ltb_lt _ _) bound).
Qed.

Theorem dual_invol :
  (forall A, coh_args_ty A -> dual_ty (dual_ty A) = A) /\
  (forall t, coh_args_tm t -> dual_tm (dual_tm t) = t) /\
  (forall G, coh_args_ctx G -> dual_ctx (dual_ctx G) = G) /\
  (forall s, coh_args_sub s -> dual_sub (dual_sub s) = s) /\
  (forall d, coh_args_data d -> dual_data (dual_data d) = d).
Proof.
  apply syntax_data_ind.
  - reflexivity.
  - intros A IA t It u Iu [hA [ht hu]].
    simpl. destruct (Nat.eqb (dim K A) 0) eqn:low; simpl; rewrite dual_ty_dim, low;
      now rewrite (IA hA), (It ht), (Iu hu).
  - reflexivity.
  - intros G IG A IA s Is [ps [hA [hs args]]]. simpl.
    rewrite (cd_invol G ps), (ct_dual G _ ps), (IA hA), (ct_invol G A ps hA), dual_reorder, (Is args).
    f_equal. now apply reorder_invol.
  - intros k. simpl. now rewrite dk_invol.
  - intros k ix Iix s Is [hix hs]. simpl. now rewrite dk_invol, (Iix hix), (Is hs).
  - reflexivity.
  - intros G IG A IA [hG hA]. simpl. now rewrite (IG hG), (IA hA).
  - reflexivity.
  - intros s Is t It [hs ht]. simpl. now rewrite (Is hs), (It ht).
  - reflexivity.
  - intros G IG ms d Id [hG hd]. simpl. now rewrite (IG hG), (Id hd).
  - intros A IA d Id [hA hd]. simpl. now rewrite (IA hA), (Id hd).
  - intros t It d Id [ht hd]. simpl. now rewrite (It ht), (Id hd).
  - intros r Ir d Id [hr hd]. simpl. now rewrite (Ir hr), (Id hd).
Qed.

End Dual.

(* D preserves typing, for any signature and side condition, given that the
   coherence duality sends valid coherences to valid coherences of the dual
   type (coh_dual) and that dk sends constants to constants of the dual
   type. coh_dual is where the pasting reorder and the symmetry of the side
   condition under D_{2,3,...} (Theorem D2, spec 2.7) enter. *)
Section DualTyping.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (dk : K -> K) (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K)
        (cq : Ctx K -> nat -> nat).

Local Abbreviation dty := (dual_ty dk cd ct cq).
Local Abbreviation dtm := (dual_tm dk cd ct cq).
Local Abbreviation dctx := (dual_ctx dk cd ct cq).
Local Abbreviation dsub := (dual_sub dk cd ct cq).

Hypothesis dk_ty : forall k, const_ty sig (dk k) = dty (const_ty sig k).
Hypothesis dk_valid : forall k, valid sig k -> valid sig (dk k).
Hypothesis coh_dual : forall G D A t u s,
  pasting D -> wf_ctx sig side D -> wf_ty sig side D (arr A t u) ->
  side D A t u = true ->
  wf_ctx sig side (dctx D) -> wf_ty sig side (dctx D) (dty (arr A t u)) ->
  wf_sub sig side (dctx G) (dsub s) (dctx D) ->
  wf_tm sig side (dctx G) (coh (cd D) (ct D (dty (arr A t u))) (reorder (cq D) (dsub s)))
        (dty (subst_ty (arr A t u) s)).

Fixpoint dual_wf_ctx G (d : wf_ctx sig side G) : wf_ctx sig side (dctx G)
with dual_wf_ty G A (d : wf_ty sig side G A) : wf_ty sig side (dctx G) (dty A)
with dual_wf_tm G t A (d : wf_tm sig side G t A) : wf_tm sig side (dctx G) (dtm t) (dty A)
with dual_wf_sub G s D (d : wf_sub sig side G s D) : wf_sub sig side (dctx G) (dsub s) (dctx D).
Proof.
  - destruct d as [|G A dG dA]; simpl; constructor; auto.
  - destruct d as [G dG|G A t u dt du]; simpl.
    + constructor. auto.
    + destruct (Nat.eqb (dim K A) 0); constructor; auto.
  - destruct d as [G i A dG found|G D A t u s past dD dA test ds|G k dG ok].
    + simpl. constructor; [auto|]. now rewrite dual_ctx_lookup, found.
    + simpl. apply coh_dual; auto.
    + simpl. rewrite <- dk_ty. constructor; auto.
  - destruct d as [G dG|G s D t A ds dt]; simpl.
    + constructor. auto.
    + constructor; [auto|]. rewrite <- dual_subst_ty. auto.
Defined.

End DualTyping.
