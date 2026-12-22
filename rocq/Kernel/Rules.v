From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks.
Import ListNotations.

(* A former is described by closed data computed from its name and index.
   notes/rocq-kernel-design.md explains the fields. *)
Section Rules.
Context (K : Type).

(* The first [parameters] entries of every premise context are the first entries
   of the arity. Premises are checked under the marks that the arguments have. *)
Inductive premise :=
| has_ctx (D : Ctx K) (ms : marks)
| has_ty (D : Ctx K) (ms : marks) (A : Ty K)
| has_tm (D : Ctx K) (ms : marks) (t : Tm K) (A : Ty K) (required : list mark)
| has_sub (D : Ctx K) (ms : marks) (s : Sub K) (E : Ctx K) (ns : marks)
(* The n-th term of the index. When [lifted] is set, the former is a lift of
   this cell, and possibly of others, and it is inv when all of them are. *)
| has_item (D : Ctx K) (ms : marks) (n : nat) (A : Ty K) (required : list mark) (lifted : bool).

Record rule := {
  parameters : nat;
  premises : list premise;
  arity : Ctx K;
  arity_marks : marks;
  result : Ty K;
  declared : verdict;                 (* marks that every application has *)
  is_lift : bool;                     (* inv when every lifted premise is *)
  shape : option (Tm K)               (* what a side condition reads: only (DES) has one *)
}.
End Rules.

Arguments has_ctx {K} _ _.
Arguments has_ty {K} _ _ _.
Arguments has_tm {K} _ _ _ _ _.
Arguments has_sub {K} _ _ _ _ _.
Arguments has_item {K} _ _ _ _ _ _.
Arguments parameters {K} _.
Arguments premises {K} _.
Arguments arity {K} _.
Arguments arity_marks {K} _.
Arguments result {K} _.
Arguments declared {K} _.
Arguments is_lift {K} _.
Arguments shape {K} _.

Section Scope.
Context {K : Type}.

Fixpoint item (n : nat) (ix : Data K) : option (Tm K) :=
  match ix with
  | d_nil => None
  | d_ctx _ _ rest | d_ty _ rest | d_sub _ rest => item n rest
  | d_tm t rest => match n with 0 => Some t | S n => item n rest end
  end.

Fixpoint tm_scoped (n : nat) (t : Tm K) : bool :=
  match t with
  | var i => Nat.ltb i n
  | coh _ _ s => sub_scoped n s
  | former _ _ s => sub_scoped n s
  | cst _ => true
  end
with sub_scoped n s :=
  match s with
  | sub_empty => true
  | sub_extend r t => sub_scoped n r && tm_scoped n t
  end.

Fixpoint ty_scoped (n : nat) (A : Ty K) : bool :=
  match A with
  | star => true
  | arr B t u => ty_scoped n B && (tm_scoped n t && tm_scoped n u)
  end.

Lemma scope_test n :
  (forall A, ty_scoped n A = true <-> scoped_ty n A) /\
  (forall t, tm_scoped n t = true <-> scoped_tm n t) /\
  (forall G : Ctx K, True) /\
  (forall s, sub_scoped n s = true <-> scoped_sub n s).
Proof.
  apply syntax_ind; cbn [ty_scoped tm_scoped sub_scoped scoped_ty scoped_tm scoped_sub]; intros;
    rewrite ?andb_true_iff, ?Nat.ltb_lt; tauto.
Qed.

Fixpoint ctx_scoped (G : Ctx K) : bool :=
  match G with
  | empty => true
  | extend G A => ctx_scoped G && ty_scoped (len G) A
  end.

Definition closed_context (D : Ctx K) :=
  forall i A, lookup D i = Some A -> scoped_ty i A.

Lemma closed_context_prefix D A : closed_context (extend D A) -> closed_context D.
Proof. intros closed i B found. exact (closed i B (lookup_extend D i B A found)). Qed.

Lemma closed_context_last D A : closed_context (extend D A) -> scoped_ty (len D) A.
Proof. intros closed. apply closed. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.

Lemma closed_context_extend D A :
  closed_context D -> scoped_ty (len D) A -> closed_context (extend D A).
Proof.
  intros closed last i B. cbn [lookup]. destruct (Nat.eqb i (len D)) eqn:test.
  - apply Nat.eqb_eq in test. subst i. now intros [= <-].
  - apply closed.
Qed.

Lemma ctx_scope_test G : ctx_scoped G = true <-> closed_context G.
Proof.
  induction G as [|G IH A]; [split; [discriminate|reflexivity]|].
  cbn [ctx_scoped]. rewrite andb_true_iff, IH, (proj1 (scope_test (len G)) A).
  split.
  - intros [closed last]. now apply closed_context_extend.
  - intros closed. split; [exact (closed_context_prefix G A closed)|exact (closed_context_last G A closed)].
Qed.

(* Only rules whose result and arity mention nothing else are used, so no
   former has to prove this by itself. *)
Definition rule_scoped (r : rule K) : bool :=
  Nat.leb (parameters r) (len (arity r)) &&
  (ctx_scoped (arity r) && ty_scoped (len (arity r)) (result r)).

End Scope.

Section Heads.
Context {K : Type}.
Context (rule_of : K -> Data K -> option (rule K)).

Definition head k ix : option (rule K) :=
  match rule_of k ix with
  | Some r => if rule_scoped r then Some r else None
  | None => None
  end.

Lemma head_rule k ix r : head k ix = Some r -> rule_of k ix = Some r.
Proof.
  unfold head. destruct (rule_of k ix) as [r'|]; [|discriminate].
  now destruct (rule_scoped r').
Qed.

Lemma head_scope k ix r : head k ix = Some r ->
  parameters r <= len (arity r) /\ closed_context (arity r) /\ scoped_ty (len (arity r)) (result r).
Proof.
  unfold head. destruct (rule_of k ix) as [r'|]; [|discriminate].
  destruct (rule_scoped r') eqn:scope; [|discriminate]. intros [= <-].
  unfold rule_scoped in scope.
  rewrite !andb_true_iff, Nat.leb_le, ctx_scope_test, (proj1 (scope_test _)) in scope. tauto.
Qed.

(* A coherence's context and type may contain no former except (DES)'s
   destructors, which are read through their cell argument (spec 1.4). *)
Fixpoint shape_ty (A : Ty K) : option (Ty K) :=
  match A with
  | star => Some star
  | arr B t u =>
      match shape_ty B, shape_tm t, shape_tm u with
      | Some B, Some t, Some u => Some (arr B t u)
      | _, _, _ => None
      end
  end
with shape_tm (t : Tm K) : option (Tm K) :=
  match t with
  | var i => Some (var i)
  | cst _ => None
  | coh D A r =>
      match shape_ctx D, shape_ty A, shape_sub r with
      | Some D, Some A, Some r => Some (coh D A r)
      | _, _, _ => None
      end
  | former k ix r =>
      match head k ix with
      | Some h =>
          match shape h, shape_sub r with
          | Some u, Some r => Some (subst_tm K u r)
          | _, _ => None
          end
      | None => None
      end
  end
with shape_ctx (G : Ctx K) : option (Ctx K) :=
  match G with
  | empty => Some empty
  | extend G A =>
      match shape_ctx G, shape_ty A with
      | Some G, Some A => Some (extend G A)
      | _, _ => None
      end
  end
with shape_sub (s : Sub K) : option (Sub K) :=
  match s with
  | sub_empty => Some sub_empty
  | sub_extend r t =>
      match shape_sub r, shape_tm t with
      | Some r, Some t => Some (sub_extend r t)
      | _, _ => None
      end
  end.

Definition shape_side (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool) D A t u :=
  match shape_ctx D, shape_ty A, shape_tm t, shape_tm u with
  | Some D, Some A, Some t, Some u => side D A t u
  | _, _, _, _ => false
  end.

Definition coherence_case := shape_side gray_coherence.
Definition operation_case := shape_side gray_operation.
Definition kernel_side D A t u := coherence_case D A t u || operation_case D A t u.
End Heads.
