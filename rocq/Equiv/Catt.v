(* Globular CaTT's side conditions (Finster–Mimram), for the examples of the
   kernel without marks. The kernel's Gray side condition can be plugged into
   Equiv/Rules.v in their place. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Equiv.Syntax.
Import ListNotations.

Fixpoint descend (n x : nat) (A : Ty) {struct A} : option (nat * Ty) :=
  if Nat.eqb (dim A) n then Some (x, A)
  else match A with arr B (var _) (var y) => descend n y B | _ => None end.

Definition attach (G : Ctx) (state : nat * Ty) (A B : Ty) :=
  match descend (dim A) (fst state) (snd state) with
  | Some (x, A') =>
      if eqb_ty A' A && eqb_ty (arr A (var x) (var (len G))) B then Some (S (len G), B) else None
  | None => None
  end.

Fixpoint run (G : Ctx) : option (nat * Ty) :=
  match G with
  | extend empty star => Some (0, star)
  | extend (extend G' A) B =>
      match run G' with Some st => attach G' st A B | None => None end
  | _ => None
  end.

Definition pasting (G : Ctx) : bool :=
  match run G with
  | Some (x, A) => match descend 0 x A with Some _ => true | None => false end
  | None => false
  end.

Fixpoint down_from (n : nat) : list nat :=
  match n with 0 => [] | S m => m :: down_from m end.
Fixpoint drop_last (xs : list nat) : list nat :=
  match xs with x :: ((_ :: _) as rest) => x :: drop_last rest | _ => [] end.
Fixpoint src_vars (i : nat) (G : Ctx) : list nat :=
  match G with
  | empty => []
  | extend empty _ => [0]
  | extend (extend G' A) _ =>
      if Nat.ltb i (S (dim A)) then src_vars i G' else src_vars i G' ++ [len G'; S (len G')]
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

Definition set_eq (xs ys : list nat) :=
  forallb (fun x => existsb (Nat.eqb x) ys) xs && forallb (fun y => existsb (Nat.eqb y) xs) ys.

Definition coherence_case (D : Ctx) (B : Ty) (t u : Tm) : bool :=
  set_eq (fv_tm t ++ fv_ty B) (down_from (len D)) && set_eq (fv_tm u ++ fv_ty B) (down_from (len D)).
Definition operation_case (D : Ctx) (B : Ty) (t u : Tm) : bool :=
  set_eq (fv_tm t ++ fv_ty B) (src_vars (dim_ctx D - 1) D)
  && set_eq (fv_tm u ++ fv_ty B) (tgt_vars (dim_ctx D - 1) D).
