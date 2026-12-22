From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax.
Import ListNotations.

(* Composites of two discs glued along a k-cell, as coherences: the vertical
   and horizontal composites and the whiskers that the naturality cylinders
   use (notes/relative-coherence.md §2.2; Agda: CaTTExp.DerivedBoundary).

   Levels count from the left. In the disc Dⁿ the variable at level 2i is the
   i-source and the one at level 2i+1 the i-target (i < n); the top cell is at
   level 2n. This is the pasting order. The context [glue p q k] is Dᵖ
   followed by the part of D^q above dimension k: D^q's k-source is Dᵖ's
   k-target (level 2k+1), its k-target is level 2p+1, and its d-source and
   d-target (k < d < q) are at levels 2p+2(d−k) and 2p+2(d−k)+1. Its top cell
   is at level 2p+2(q−k). *)
Section Glue.
Context {K : Type}.
Local Notation Ty := (Ty K).
Local Notation Tm := (Tm K).
Local Notation Ctx := (Ctx K).
Local Notation Sub := (Sub K).

(* The type of the i-cells of a disc. *)
Fixpoint sph (i : nat) : Ty :=
  match i with
  | 0 => star
  | S j => arr (sph j) (var (2 * j)) (var (2 * j + 1))
  end.

Fixpoint disc (n : nat) : Ctx :=
  match n with
  | 0 => extend empty star
  | S m => extend (extend (disc m) (sph m)) (sph (S m))
  end.

(* The second disc of [glue p q k]: its d-source and d-target, d ≥ k. *)
Definition src2 p k d := if Nat.eqb d k then 2 * k + 1 else 2 * p + 2 * (d - k).
Definition tgt2 p k d := if Nat.eqb d k then 2 * p + 1 else 2 * p + 2 * (d - k) + 1.

(* The type of its d-cells, for d ≥ k: by recursion on e = d − k. *)
Fixpoint ty2 p k e : Ty :=
  match e with
  | 0 => sph k
  | S f => arr (ty2 p k f) (var (src2 p k (k + f))) (var (tgt2 p k (k + f)))
  end.

(* Its entries above the shared part: t_k, then s_d, t_d for k < d < q, then the top. *)
Fixpoint second_low p k (e : nat) (G : Ctx) : Ctx :=
  match e with
  | 0 => G
  | S f => extend (extend (second_low p k f G) (ty2 p k (S f))) (ty2 p k (S f))
  end.

Definition glue p q k : Ctx :=
  extend (second_low p k (q - k - 1) (extend (disc p) (sph k))) (ty2 p k (q - k)).

(* The substitutions from glue p' q' k to glue p q k that send the tops to the
   sources (side = 0) or targets (side = 1) of the tops of glue p q k, for
   p' = p or p − 1 and q' = q or q − 1. *)
Fixpoint ids (n : nat) : Sub :=
  match n with 0 => sub_empty | S m => sub_extend (ids m) (var m) end.

Fixpoint shifted (s : Sub) (from to e : nat) : Sub :=
  match e with
  | 0 => s
  | S f => sub_extend (shifted s from to f) (var (to + f))
  end.

Definition face p q k p' q' side : Sub :=
  let top1 := if Nat.eqb p' p then 2 * p else 2 * p' + side in
  let first := sub_extend (ids (2 * p')) (var top1) in
  let low := shifted first (2 * p' + 1) (2 * p + 1) (2 * (q' - k) - 1) in
  let top2 := if Nat.eqb q' q then 2 * p + 2 * (q - k) else 2 * p + 2 * (q' - k) + side in
  sub_extend low (var top2).

(* The type of the composite of the two tops, by recursion on fuel = max p q − k. *)
Fixpoint comp_ty (fuel p q k : nat) : Ty :=
  match fuel with
  | 0 => star
  | S f =>
      if Nat.eqb p (S k) && Nat.eqb q (S k)
      then arr (sph k) (var (2 * k)) (var (2 * p + 1))
      else
        let n := Nat.max p q in
        let p' := if Nat.eqb p n then p - 1 else p in
        let q' := if Nat.eqb q n then q - 1 else q in
        let C := comp_ty f p' q' k in
        arr (subst_ty C (face p q k p' q' 0))
          (coh (glue p' q' k) C (face p q k p' q' 0))
          (coh (glue p' q' k) C (face p q k p' q' 1))
  end.

Definition glue_ty p q k := comp_ty (Nat.max p q - k) p q k.

(* The boundary list of a cell type: s₀, t₀, …, s_{n−1}, t_{n−1}. *)
Fixpoint bd (A : Ty) : list Tm :=
  match A with
  | star => []
  | arr B s t => bd B ++ [s; t]
  end.

Fixpoint of_list (s : Sub) (xs : list Tm) : Sub :=
  match xs with
  | [] => s
  | x :: rest => of_list (sub_extend s x) rest
  end.

(* c₁ ∗ₖ c₂ for c₁ : C₁ of dimension p and c₂ : C₂ of dimension q. *)
Definition comp_args k (c1 : Tm) (C1 : Ty) (c2 : Tm) (C2 : Ty) : Sub :=
  of_list sub_empty (bd C1 ++ [c1] ++ [nth (2 * k + 1) (bd C2) (var 0)]
                       ++ skipn (2 * k + 2) (bd C2) ++ [c2]).

Definition comp k (c1 : Tm) (C1 : Ty) (c2 : Tm) (C2 : Ty) : Tm :=
  coh (glue (dim K C1) (dim K C2) k) (glue_ty (dim K C1) (dim K C2) k) (comp_args k c1 C1 c2 C2).

(* Its type, as the coherence rule gives it. *)
Definition comp_type k (c1 : Tm) (C1 : Ty) (c2 : Tm) (C2 : Ty) : Ty :=
  subst_ty (glue_ty (dim K C1) (dim K C2) k) (comp_args k c1 C1 c2 C2).

(* The type of the i-cells of a type's chain (i ≤ dim A). *)
Fixpoint cells_ty (i : nat) (A : Ty) : Ty :=
  match A with
  | star => star
  | arr B _ _ => if Nat.eqb (dim K A) i then A else cells_ty i B
  end.

Definition src_at i (A : Ty) : Tm := nth (2 * i) (bd A) (var 0).
Definition tgt_at i (A : Ty) : Tm := nth (2 * i + 1) (bd A) (var 0).

(* The whiskers of Agda's DerivedBoundary: c ▹ₖ h with h : t_k c → z, and
   h ◃ₖ c with h : x → s_k c. For c of dimension k + 1 these are composites. *)
Definition rw k (c : Tm) (C : Ty) (z h : Tm) : Tm :=
  comp k c C h (arr (cells_ty k C) (tgt_at k C) z).

Definition lw k (h x c : Tm) (C : Ty) : Tm :=
  comp k h (arr (cells_ty k C) x (src_at k C)) c C.

Definition rw_type k (c : Tm) (C : Ty) (z h : Tm) : Ty :=
  comp_type k c C h (arr (cells_ty k C) (tgt_at k C) z).

Definition lw_type k (h x c : Tm) (C : Ty) : Ty :=
  comp_type k h (arr (cells_ty k C) x (src_at k C)) c C.

End Glue.
