From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax.
From CaTTExp Require Export GrayBasis GrayChain.
Import ListNotations.

(* The value ⟦t⟧ of a term over a pasting context: the generators in its top dimension.
   The value of a coherence is the one cell of its type (sheet §4, (coh!)). *)
Section Value.
Context {K : Type}.

Fixpoint top_support (t : Tm K) : support :=
  match t with
  | var v => [[v]]
  | cst _ | former _ _ _ | coh _ star _ => []
  | coh D (arr A u v) s =>
      image_support (sub_tops s) (match only_cell D A u v (top_support u) (top_support v) with Some c => c | None => [] end)
  end
with sub_tops (s : Sub K) : list support :=
  match s with
  | sub_empty => []
  | sub_extend r t => sub_tops r ++ [top_support t]
  end.

Fixpoint type_support (A : Ty K) : support :=
  match A with
  | star | arr star _ _ => []
  | arr (arr _ _ _ as B) t u => type_support B ++ top_support t ++ top_support u
  end.
Definition term_support t A := top_support t ++ type_support A.

(* t ≡ u: the values are equal *)
Definition gray_coherence (G : Ctx K) (A : Ty K) (t u : Tm K) : bool := same_cell A t u (top_support t) (top_support u).
(* t → u: there is exactly one cell *)
Definition value_between (G : Ctx K) (A : Ty K) (t u : Tm K) : support :=
  match only_cell G A t u (top_support t) (top_support u) with Some c => c | None => [] end.
Definition gray_operation (G : Ctx K) (A : Ty K) (t u : Tm K) : bool :=
  match only_cell G A t u (top_support t) (top_support u) with Some _ => true | None => false end.
Definition gray_side := gray_operation.

End Value.
