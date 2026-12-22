From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.

Inductive mark := inv | ps_mark | grpd (grade : nat) | trunc (offset : nat).
Definition marks := list (nat * mark).

Definition mark_eqb a b :=
  match a, b with
  | inv, inv | ps_mark, ps_mark => true
  | grpd i, grpd j | trunc i, trunc j => Nat.eqb i j
  | _, _ => false
  end.

Fixpoint marks_eqb (xs ys : marks) : bool :=
  match xs, ys with
  | [], [] => true
  | (i, a) :: rest, (j, b) :: others =>
      Nat.eqb i j && (mark_eqb a b && marks_eqb rest others)
  | _, _ => false
  end.

Lemma marks_eqb_refl ms : marks_eqb ms ms = true.
Proof.
  induction ms as [|[i tag] rest IH]; cbn [marks_eqb]; [reflexivity|].
  now destruct tag; cbn [mark_eqb]; rewrite ?Nat.eqb_refl, IH.
Qed.

Lemma marks_eqb_sound xs ys : marks_eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|[i a] rest IH]; intros [|[j b] others]; cbn [marks_eqb];
    try discriminate; [reflexivity|].
  rewrite !andb_true_iff, Nat.eqb_eq. intros [-> [tag tail]]. rewrite (IH _ tail).
  destruct a, b; cbn [mark_eqb] in tag; try discriminate; try reflexivity;
    now apply Nat.eqb_eq in tag; subst.
Qed.

(* CaTTExp.Syntax. Indices are de Bruijn levels, counted from the left. *)
Section Syntax.
Context (K : Type).

Inductive Ty : Type :=
| star : Ty
| arr : Ty -> Tm -> Tm -> Ty
with Tm : Type :=
| var : nat -> Tm
| coh : Ctx -> Ty -> Sub -> Tm
| cst : K -> Tm
| operation : K -> Ctx -> marks -> Ty -> Sub -> Tm
with Ctx : Type :=
| empty : Ctx
| extend : Ctx -> Ty -> Ctx
with Sub : Type :=
| sub_empty : Sub
| sub_extend : Sub -> Tm -> Sub.

Scheme Ty_ind_mut := Induction for Ty Sort Prop
with Tm_ind_mut := Induction for Tm Sort Prop
with Ctx_ind_mut := Induction for Ctx Sort Prop
with Sub_ind_mut := Induction for Sub Sort Prop.
Combined Scheme syntax_ind from Ty_ind_mut, Tm_ind_mut, Ctx_ind_mut, Sub_ind_mut.

Fixpoint len (G : Ctx) : nat :=
  match G with empty => 0 | extend G' _ => S (len G') end.

Fixpoint sub_len (s : Sub) : nat :=
  match s with sub_empty => 0 | sub_extend s' _ => S (sub_len s') end.

Fixpoint lookup (G : Ctx) (i : nat) : option Ty :=
  match G with
  | empty => None
  | extend G' A => if Nat.eqb i (len G') then Some A else lookup G' i
  end.

Fixpoint sub_lookup (s : Sub) (i : nat) : Tm :=
  match s with
  | sub_empty => var i
  | sub_extend s' t => if Nat.eqb i (sub_len s') then t else sub_lookup s' i
  end.

(* The coherence context and type are closed. Substitution acts on its arguments. *)
Fixpoint subst_tm (t : Tm) (s : Sub) : Tm :=
  match t with
  | var i => sub_lookup s i
  | coh G A r => coh G A (compose r s)
  | cst k => cst k
  | operation k G ms A r => operation k G ms A (compose r s)
  end
with compose (r s : Sub) {struct r} : Sub :=
  match r with
  | sub_empty => sub_empty
  | sub_extend r' t => sub_extend (compose r' s) (subst_tm t s)
  end.

Fixpoint subst_ty (A : Ty) (s : Sub) : Ty :=
  match A with
  | star => star
  | arr B t u => arr (subst_ty B s) (subst_tm t s) (subst_tm u s)
  end.

Fixpoint id_sub_n (n : nat) : Sub :=
  match n with 0 => sub_empty | S m => sub_extend (id_sub_n m) (var m) end.

Definition id_sub (G : Ctx) : Sub := id_sub_n (len G).

Fixpoint dim (A : Ty) : nat :=
  match A with star => 0 | arr B _ _ => S (dim B) end.

Fixpoint dim_ctx (G : Ctx) : nat :=
  match G with empty => 0 | extend G' A => Nat.max (dim A) (dim_ctx G') end.

Fixpoint fv_tm (t : Tm) : list nat :=
  match t with
  | var i => [i]
  | coh _ _ s => fv_sub s
  | cst _ => []
  | operation _ _ _ _ s => fv_sub s
  end
with fv_sub (s : Sub) : list nat :=
  match s with sub_empty => [] | sub_extend s' t => fv_sub s' ++ fv_tm t end.

Fixpoint fv_ty (A : Ty) : list nat :=
  match A with
  | star => []
  | arr B t u => fv_ty B ++ fv_tm t ++ fv_tm u
  end.

Definition fv_tm_ty (t : Tm) (A : Ty) := fv_tm t ++ fv_ty A.

Fixpoint down_from (n : nat) : list nat :=
  match n with 0 => [] | S m => m :: down_from m end.

Definition vars_ctx (G : Ctx) := down_from (len G).

Fixpoint drop_last (xs : list nat) : list nat :=
  match xs with
  | x :: ((_ :: _) as rest) => x :: drop_last rest
  | _ => []
  end.

(* Boundary variable sets on contexts already known to be pasting contexts. *)
Fixpoint src_vars (i : nat) (G : Ctx) : list nat :=
  match G with
  | empty => []
  | extend empty _ => [0]
  | extend (extend G' A) _ =>
      if Nat.ltb i (S (dim A)) then src_vars i G'
      else src_vars i G' ++ [len G'; S (len G')]
  end.

Fixpoint tgt_vars (i : nat) (G : Ctx) : list nat :=
  match G with
  | empty => []
  | extend empty _ => [0]
  | extend (extend G' A) _ =>
      if Nat.ltb i (dim A) then tgt_vars i G'
      else if Nat.eqb (dim A) i then drop_last (tgt_vars i G') ++ [len G']
      else tgt_vars i G' ++ [len G'; S (len G')]
  end.

Definition src_boundary (G : Ctx) := src_vars (dim_ctx G - 1) G.
Definition tgt_boundary (G : Ctx) := tgt_vars (dim_ctx G - 1) G.

Context (eqb_const : K -> K -> bool).

Fixpoint eqb_ty (A B : Ty) {struct A} : bool :=
  match A, B with
  | star, star => true
  | arr A t u, arr B t' u' => eqb_ty A B && (eqb_tm t t' && eqb_tm u u')
  | _, _ => false
  end
with eqb_tm (t u : Tm) {struct t} : bool :=
  match t, u with
  | var i, var j => Nat.eqb i j
  | coh G A s, coh D B r => eqb_ctx G D && (eqb_ty A B && eqb_sub s r)
  | cst k, cst l => eqb_const k l
  | operation k G ms A s, operation l D ns B r =>
      eqb_const k l && (eqb_ctx G D && (marks_eqb ms ns && (eqb_ty A B && eqb_sub s r)))
  | _, _ => false
  end
with eqb_ctx (G D : Ctx) {struct G} : bool :=
  match G, D with
  | empty, empty => true
  | extend G A, extend D B => eqb_ctx G D && eqb_ty A B
  | _, _ => false
  end
with eqb_sub (s r : Sub) {struct s} : bool :=
  match s, r with
  | sub_empty, sub_empty => true
  | sub_extend s t, sub_extend r u => eqb_sub s r && eqb_tm t u
  | _, _ => false
  end.

Hypothesis eqb_const_sound : forall k l, eqb_const k l = true -> k = l.

Lemma syntax_eqb_sound :
  (forall A B, eqb_ty A B = true -> A = B) /\
  (forall t u, eqb_tm t u = true -> t = u) /\
  (forall G D, eqb_ctx G D = true -> G = D) /\
  (forall s r, eqb_sub s r = true -> s = r).
Proof.
  apply syntax_ind; intros; subst;
    match goal with
    | H : _ = true |- _ => revert H
    end;
    match goal with
    | |- context [eqb_ty _ ?x] => destruct x
    | |- context [eqb_tm _ ?x] => destruct x
    | |- context [eqb_ctx _ ?x] => destruct x
    | |- context [eqb_sub _ ?x] => destruct x
    end;
    simpl; try discriminate; intro test_eq;
    repeat match goal with
    | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
    end;
    try apply Nat.eqb_eq in test_eq;
    f_equal; eauto using marks_eqb_sound.
Qed.

End Syntax.

Arguments star {K}.
Arguments arr {K} _ _ _.
Arguments var {K} _.
Arguments coh {K} _ _ _.
Arguments cst {K} _.
Arguments operation {K} _ _ _ _ _.
Arguments empty {K}.
Arguments extend {K} _ _.
Arguments sub_empty {K}.
Arguments sub_extend {K} _ _.
Arguments len {K} _.
Arguments lookup {K} _ _.
Arguments subst_ty {K} _ _.

Section SubstitutionLaws.
Context {K : Type}.

Lemma compose_length (r s : Sub K) :
  sub_len K (compose K r s) = sub_len K r.
Proof.
  induction r; simpl; congruence.
Qed.

Lemma lookup_compose (r s : Sub K) i :
  i < sub_len K r ->
  sub_lookup K (compose K r s) i = subst_tm K (sub_lookup K r i) s.
Proof.
  induction r as [|r IH t].
  - simpl. intros bound. now inversion bound.
  - simpl. rewrite compose_length. intros bound.
    destruct (Nat.eqb i (sub_len K r)) eqn:at_end.
    + reflexivity.
    + apply IH. apply Nat.eqb_neq in at_end. lia.
Qed.

End SubstitutionLaws.
