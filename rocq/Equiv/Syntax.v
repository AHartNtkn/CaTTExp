(* Syntax of the kernel without marks (notes/kernel-without-marks.md §1.1,
   with the conditions of
   notes/reviews/kernel-without-marks-degenerate-instances-2026-12-23.md). This directory is a design test, not a part of rocq/Kernel/.

   Types: ⋆, t →_A u, and the second cell type t ≡_A u.
   Terms: variables, coherences coh Δ A σ, refl t,
   induction on ≡ (ind) with its computation cell (ind_comp), and the rule
   (inv) that makes an ≡-cell from two-sided inverse data (path) with its
   comparison cell (path_co). The coercion |c| is defined by (ind), in
   Equiv/Rules.v (kernel-without-marks.md §1.1, revised 2026-12-23).

   Like coh, ind and ind_comp carry a closed context Θ in which the motive
   lives, and a substitution σ : Θ → Γ. Substitution stops at Θ, so there
   are no binders. Taking σ the identity gives the usual rule (Equiv/Subst.v, id_sub_ok).

   Indices are de Bruijn levels, counted from the left, as in rocq/Syntax.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.

Inductive Ty : Type :=
| star : Ty
| arr : Ty -> Tm -> Tm -> Ty
| eqv : Ty -> Tm -> Tm -> Ty
with Tm : Type :=
| var : nat -> Tm
| coh : Ctx -> Ty -> Sub -> Tm
| refl : Tm -> Tm
(* ind Θ B a A σ d b c : with Θ ⊢ a : B and Θ, b : B, c : a ≡_B b ⊢ A *)
| ind : Ctx -> Ty -> Tm -> Ty -> Sub -> Tm -> Tm -> Tm -> Tm
| ind_comp : Ctx -> Ty -> Tm -> Ty -> Sub -> Tm -> Tm
(* (path) with a witness that t : a → b is invertible. The witness is
   either inverse data (s, s', l, r) with s, s' : b → a, l : s ; t ≡ 1_b and
   r : t ; s' ≡ 1_a, or (wcoh) "t is a coherence in the coherence case". *)
| path : Tm -> Wit -> Tm
| path_co : Tm -> Wit -> Tm
with Wit : Type :=
| wdata : Tm -> Tm -> Tm -> Tm -> Wit
| wcoh : Wit
with Ctx : Type :=
| empty : Ctx
| extend : Ctx -> Ty -> Ctx
with Sub : Type :=
| sub_empty : Sub
| sub_extend : Sub -> Tm -> Sub.

Scheme Ty_ind_mut := Induction for Ty Sort Prop
with Tm_ind_mut := Induction for Tm Sort Prop
with Wit_ind_mut := Induction for Wit Sort Prop
with Ctx_ind_mut := Induction for Ctx Sort Prop
with Sub_ind_mut := Induction for Sub Sort Prop.
Combined Scheme syntax_ind from Ty_ind_mut, Tm_ind_mut, Wit_ind_mut, Ctx_ind_mut, Sub_ind_mut.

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

Fixpoint subst_tm (t : Tm) (s : Sub) : Tm :=
  match t with
  | var i => sub_lookup s i
  | coh G A r => coh G A (compose r s)
  | refl u => refl (subst_tm u s)
  | ind T B a A r d b c =>
      ind T B a A (compose r s) (subst_tm d s) (subst_tm b s) (subst_tm c s)
  | ind_comp T B a A r d => ind_comp T B a A (compose r s) (subst_tm d s)
  | path t' w => path (subst_tm t' s) (subst_wit w s)
  | path_co t' w => path_co (subst_tm t' s) (subst_wit w s)
  end
with subst_wit (w : Wit) (s : Sub) : Wit :=
  match w with
  | wdata u u' l r => wdata (subst_tm u s) (subst_tm u' s) (subst_tm l s) (subst_tm r s)
  | wcoh => wcoh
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
  | eqv B t u => eqv (subst_ty B s) (subst_tm t s) (subst_tm u s)
  end.

Fixpoint id_sub_n (n : nat) : Sub :=
  match n with 0 => sub_empty | S m => sub_extend (id_sub_n m) (var m) end.
Definition id_sub (G : Ctx) : Sub := id_sub_n (len G).

Fixpoint dim (A : Ty) : nat :=
  match A with star => 0 | arr B _ _ | eqv B _ _ => S (dim B) end.
Fixpoint dim_ctx (G : Ctx) : nat :=
  match G with empty => 0 | extend G' A => Nat.max (dim A) (dim_ctx G') end.

(* Free variables. Θ, B, a, A of ind are closed; only σ, d, b, c count. *)
Fixpoint fv_tm (t : Tm) : list nat :=
  match t with
  | var i => [i]
  | coh _ _ s => fv_sub s
  | refl c => fv_tm c
  | ind _ _ _ _ s d b c => fv_sub s ++ fv_tm d ++ fv_tm b ++ fv_tm c
  | ind_comp _ _ _ _ s d => fv_sub s ++ fv_tm d
  | path t w | path_co t w => fv_tm t ++ fv_wit w
  end
with fv_wit (w : Wit) : list nat :=
  match w with wdata u u' l r => fv_tm u ++ fv_tm u' ++ fv_tm l ++ fv_tm r | wcoh => [] end
with fv_sub (s : Sub) : list nat :=
  match s with sub_empty => [] | sub_extend s' t => fv_sub s' ++ fv_tm t end.

Fixpoint fv_ty (A : Ty) : list nat :=
  match A with
  | star => []
  | arr B t u | eqv B t u => fv_ty B ++ fv_tm t ++ fv_tm u
  end.

(* Syntactic equality *)
Fixpoint eqb_ty (A B : Ty) {struct A} : bool :=
  match A, B with
  | star, star => true
  | arr A t u, arr B t' u' | eqv A t u, eqv B t' u' => eqb_ty A B && (eqb_tm t t' && eqb_tm u u')
  | _, _ => false
  end
with eqb_tm (t u : Tm) {struct t} : bool :=
  match t, u with
  | var i, var j => Nat.eqb i j
  | coh G A s, coh D B r => eqb_ctx G D && (eqb_ty A B && eqb_sub s r)
  | refl c, refl c' => eqb_tm c c'
  | ind T B a A s d b c, ind T' B' a' A' s' d' b' c' =>
      eqb_ctx T T' && (eqb_ty B B' && (eqb_tm a a' && (eqb_ty A A' && (eqb_sub s s'
      && (eqb_tm d d' && (eqb_tm b b' && eqb_tm c c'))))))
  | ind_comp T B a A s d, ind_comp T' B' a' A' s' d' =>
      eqb_ctx T T' && (eqb_ty B B' && (eqb_tm a a' && (eqb_ty A A' && (eqb_sub s s' && eqb_tm d d'))))
  | path t w, path t' w' | path_co t w, path_co t' w' => eqb_tm t t' && eqb_wit w w'
  | _, _ => false
  end
with eqb_wit (w v : Wit) {struct w} : bool :=
  match w, v with
  | wdata u u' l r, wdata x x' l' r' =>
      eqb_tm u x && (eqb_tm u' x' && (eqb_tm l l' && eqb_tm r r'))
  | wcoh, wcoh => true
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

Lemma eqb_sound :
  (forall A B, eqb_ty A B = true -> A = B) /\ (forall t u, eqb_tm t u = true -> t = u) /\
  (forall w v, eqb_wit w v = true -> w = v) /\
  (forall G D, eqb_ctx G D = true -> G = D) /\ (forall s r, eqb_sub s r = true -> s = r).
Proof.
  apply syntax_ind; intros;
    match goal with
    | [ |- _ = ?y ] => destruct y; cbn [eqb_ty eqb_tm eqb_wit eqb_ctx eqb_sub] in *;
        try discriminate; rewrite ?andb_true_iff in *; repeat match goal with
        | [ h : _ /\ _ |- _ ] => destruct h end;
        repeat match goal with
        | [ h : Nat.eqb _ _ = true |- _ ] => apply Nat.eqb_eq in h
        | [ ih : forall _, ?f ?x _ = true -> _ = _, h : ?f ?x ?y = true |- _ ] =>
            apply ih in h; clear ih
        end; subst; reflexivity
    end.
Qed.

Lemma eqb_refl :
  (forall A, eqb_ty A A = true) /\ (forall t, eqb_tm t t = true) /\ (forall w, eqb_wit w w = true) /\
  (forall G, eqb_ctx G G = true) /\ (forall s, eqb_sub s s = true).
Proof.
  apply syntax_ind; intros; cbn [eqb_ty eqb_tm eqb_wit eqb_ctx eqb_sub];
    rewrite ?Nat.eqb_refl; repeat match goal with h : _ = true |- _ => rewrite h; clear h end; reflexivity.
Qed.
