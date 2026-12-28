(* Certificates for (coh) in the kernel without marks (notes/port-scope.md, N7).
   A certificate of DagGray.v is checked on the pure syntax of Syntax.v, with no
   constants and no marks. What it proves is a derivation of TypingWith.v at the
   Gray side condition. Here such a derivation is carried into Core/Typing.v,
   for every table whose side conditions are those of Core/Side.v. So the
   pure-CaTT certificate checker certifies the core's pure coherences over pure
   contexts, and no mark table is read. A coherence with refl, ind or another
   former in its substitution is not certified directly: it is an instance of
   the generic one, by Core/Subst.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax Pasting PastingCheck GraySupport TypingWith DerivedWithBase DagTable DagIndexed DagSchedule DagGray.
Require CaTTExp.Pure.
Module Old := CaTTExp.Syntax.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Side.

Section Lift.
Context {K : Type}.

(* The pure syntax inside the core. A constant of the pure signature, or a
   former over it, has a name in Empty_set, so there is none. *)
Fixpoint lift_ty (A : Old.Ty Empty_set) : Ty K := match A with
  | Old.star => star
  | Old.arr B t u => arr (lift_ty B) (lift_tm t) (lift_tm u) end
with lift_tm (t : Old.Tm Empty_set) : Tm K := match t with
  | Old.var i => var i
  | Old.coh D A s => coh (lift_ctx D) (lift_ty A) (lift_sub s)
  | Old.cst k | Old.former k _ _ => match k with end end
with lift_ctx (G : Old.Ctx Empty_set) : Ctx K := match G with
  | Old.empty => empty
  | Old.extend G A => extend (lift_ctx G) (lift_ty A) end
with lift_sub (s : Old.Sub Empty_set) : Sub K := match s with
  | Old.sub_empty => sub_empty
  | Old.sub_extend s t => sub_extend (lift_sub s) (lift_tm t) end.

Lemma lift_ctx_len G : len (lift_ctx G) = Old.len G.
Proof. induction G; cbn; auto. Qed.
Lemma lift_sub_len s : sub_len (lift_sub s) = Old.sub_len _ s.
Proof. induction s; cbn; auto. Qed.

Lemma lift_lookup G i : lookup (lift_ctx G) i = option_map lift_ty (Old.lookup G i).
Proof.
  induction G as [|G IH A]; cbn; auto. rewrite lift_ctx_len. destruct (Nat.eqb i (Old.len G)); auto.
Qed.
Lemma lift_sub_lookup s i : sub_lookup (lift_sub s) i = lift_tm (Old.sub_lookup _ s i).
Proof.
  induction s as [|s IH t]; cbn; auto. rewrite lift_sub_len. destruct (Nat.eqb i (Old.sub_len _ s)); auto.
Qed.

Lemma lift_subst : (forall A s, lift_ty (Old.subst_ty A s) = subst_ty (lift_ty A) (lift_sub s)) /\
  (forall t s, lift_tm (Old.subst_tm _ t s) = subst_tm (lift_tm t) (lift_sub s)) /\
  (forall r s, lift_sub (Old.compose _ r s) = compose (lift_sub r) (lift_sub s)).
Proof.
  enough (both : (forall t s, lift_tm (Old.subst_tm _ t s) = subst_tm (lift_tm t) (lift_sub s)) /\
    (forall r s, lift_sub (Old.compose _ r s) = compose (lift_sub r) (lift_sub s))).
  { destruct both as [tm sb]. split; [|split; assumption].
    intros A; induction A as [|B IH t u]; intros s; cbn; [reflexivity|]. now rewrite IH, !tm. }
  pose proof (Old.syntax_data_ind Empty_set (fun _ => True)
    (fun t => forall s, lift_tm (Old.subst_tm _ t s) = subst_tm (lift_tm t) (lift_sub s)) (fun _ => True)
    (fun r => forall s, lift_sub (Old.compose _ r s) = compose (lift_sub r) (lift_sub s)) (fun _ => True)) as all.
  split; apply all; cbn; intros; try exact I; try destruct k; auto;
    first [symmetry; apply lift_sub_lookup | f_equal; auto].
Qed.

(* Lifted things are pure, and Core/Side.v reads them as they were. *)
Lemma lift_pure : (forall A, pure_ty (lift_ty A) = true /\ has_arrows (lift_ty A) = true) /\
  (forall t, pure_tm (lift_tm t) = true) /\ (forall s, pure_sub (lift_sub s) = true).
Proof.
  enough (both : (forall t, pure_tm (lift_tm t) = true) /\ (forall s, pure_sub (lift_sub s) = true)).
  { destruct both as [tm sb]. split; [|split; assumption].
    intros A; induction A as [|B IH t u]; cbn; [auto|]. now rewrite (proj1 IH), !tm. }
  pose proof (Old.syntax_data_ind Empty_set (fun _ => True) (fun t => pure_tm (lift_tm t) = true) (fun _ => True)
    (fun s => pure_sub (lift_sub s) = true) (fun _ => True)) as all.
  split; apply all; cbn; intros; try exact I; try destruct k; auto.
  all: rewrite ?andb_true_iff; auto.
Qed.
Lemma lift_pure_ctx G : pure_ctx (lift_ctx G) = true.
Proof. induction G; cbn; auto. now rewrite IHG, (proj1 (proj1 lift_pure _)). Qed.

Lemma plain_lift : (forall A, plain_ty (lift_ty A) = A) /\ (forall t, plain_tm (lift_tm t) = t) /\
  (forall G, plain_ctx (lift_ctx G) = G) /\ (forall s, plain_sub (lift_sub s) = s).
Proof.
  pose proof (Old.syntax_data_ind Empty_set (fun A => plain_ty (lift_ty A) = A) (fun t => plain_tm (lift_tm t) = t)
    (fun G => plain_ctx (lift_ctx G) = G) (fun s => plain_sub (lift_sub s) = s) (fun _ => True)) as all.
  repeat split; apply all; cbn; intros; try exact I; try destruct k; congruence.
Qed.
End Lift.

Section Carry.
Context {K : Type} (T : table K).
(* The side conditions of Core/Side.v *)
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.

Local Notation side := (GraySupport.gray_side (K:=Empty_set)).
Local Notation wf_ctx := (TypingWith.wf_ctx CaTTExp.Pure.pure side).
Local Notation wf_ty := (TypingWith.wf_ty CaTTExp.Pure.pure side).
Local Notation wf_tm := (TypingWith.wf_tm CaTTExp.Pure.pure side).
Local Notation wf_sub := (TypingWith.wf_sub CaTTExp.Pure.pure side).

(* The context of a term is carried first, and given to the rest. *)
Fixpoint carry_ctx G (d : wf_ctx G) {struct d} : ok_ctx K T (lift_ctx G)
with carry_ty G A (d : wf_ty G A) {struct d} : ok_ctx K T (lift_ctx G) -> ok_ty K T (lift_ctx G) (lift_ty A)
with carry_tm G t A (d : wf_tm G t A) {struct d} : ok_ctx K T (lift_ctx G) -> ok_tm K T (lift_ctx G) (lift_tm t) (lift_ty A)
with carry_sub G s D (d : wf_sub G s D) {struct d} : ok_ctx K T (lift_ctx G) -> ok_sub K T (lift_ctx G) (lift_sub s) (lift_ctx D).
Proof.
  - destruct d as [|G A dG dA].
    + exact (ok_empty K T).
    + pose proof (carry_ctx _ dG) as cG. exact (ok_extend K T _ _ cG (carry_ty _ _ dA cG)).
  - intros cG. destruct d as [G dG|G A t u dt du].
    + exact (ok_star K T _).
    + pose proof (carry_tm _ _ _ dt cG) as ct.
      apply (ok_arr K T); [exact (proj2 (proj1 lift_pure A))|exact (Core.Subst.typed_type K T _ _ _ cG ct)|exact ct|exact (carry_tm _ _ _ du cG)].
  - intros cG. destruct d as [G i A dG found|G D A t u s pD dD dA sd ds|G k _ _].
    + apply (ok_var K T). rewrite lift_lookup. change (TypingWith.constants CaTTExp.Pure.pure) with Empty_set in found. now rewrite found.
    + rewrite (proj1 lift_subst). cbn [lift_ty lift_tm].
      pose proof (carry_ctx _ dD) as cD.
      apply (ok_coh K T); [| | | |exact cD|exact (carry_ty _ _ dA cD)|exact (carry_sub _ _ _ ds cG)].
      * rewrite T_pasting. unfold is_pasting. rewrite (proj1 (proj2 (proj2 plain_lift))).
        exact (PastingCheck.check_pasting_complete Side.no_name D pD).
      * apply lift_pure_ctx.
      * exact (proj1 (proj1 lift_pure (Old.arr A t u))).
      * rewrite T_coherence, T_operation. unfold gray_coherence, gray_operation.
        rewrite (proj1 (proj2 (proj2 plain_lift))), (proj1 plain_lift), !(proj1 (proj2 plain_lift)). exact sd.
    + destruct k.
  - intros cG. destruct d as [G dG|G s D t A ds dt].
    + exact (ok_nil K T _).
    + cbn [lift_ctx lift_sub]. apply (ok_snoc K T); [exact (carry_sub _ _ _ ds cG)|]. rewrite <- (proj1 lift_subst). exact (carry_tm _ _ _ dt cG).
Defined.

Definition tm_ambient G t A (d : wf_tm G t A) : wf_ctx G :=
  match d with
  | TypingWith.wf_var _ _ _ _ _ w _ => w
  | TypingWith.wf_coh _ _ _ _ _ _ _ _ _ _ _ _ ds => TypingWith.substitution_ambient _ _ _ _ _ ds
  | TypingWith.wf_cst _ _ _ _ w _ => w
  end.

Theorem carry G t A (d : wf_tm G t A) : ok_ctx K T (lift_ctx G) * ok_tm K T (lift_ctx G) (lift_tm t) (lift_ty A).
Proof. pose proof (carry_ctx _ (tm_ambient _ _ _ d)) as cG. exact (cG, carry_tm _ _ _ d cG). Qed.

(* An accepted certificate of DagGray.v, with its query read off the index,
   is a derivation of the core. *)
Theorem check_scheduled_gray_core items actions q :
  DagGray.check_scheduled_gray items actions q = true ->
  { index : @DagIndexed.indexed Empty_set & { G : Old.Ctx Empty_set & { t : Old.Tm Empty_set & { A : Old.Ty Empty_set &
    ((DagIndexed.read_indexed items = Some index) *
     (DagTable.ctx_at (DagIndexed.decoded index) (DagTable.query_ctx q) = Some G) *
     (DagTable.term_at (DagIndexed.decoded index) (DagTable.query_term q) = Some t) *
     (DagTable.eval_rty (DagIndexed.decoded index) (DagTable.query_ty q) = Some A) *
     ok_ctx K T (lift_ctx G) * ok_tm K T (lift_ctx G) (lift_tm t) (lift_ty A))%type } } } }.
Proof.
  intros accepted. destruct (DagGray.check_scheduled_gray_sound items actions q accepted)
    as (index & G & t & A & [[[[r c] m] y] d]).
  destruct (carry _ _ _ d) as [cG ct].
  exact (existT _ index (existT _ G (existT _ t (existT _ A (r, c, m, y, cG, ct))))).
Defined.
End Carry.
