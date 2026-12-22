From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax.

Definition level_member n := existsb (Nat.eqb n).
Definition level_subset xs ys := forallb (fun x => level_member x ys) xs.
Definition level_eqb xs ys := level_subset xs ys && level_subset ys xs.

(* Finster–Mimram's side condition. The committed DagSmall/DagMid and
   Horiz3 query 2 certificates use this instance of the generic checker. *)
Definition catt_coherence {K} (G : Ctx K) (A : Ty K) (t u : Tm K) :=
  level_eqb (fv_tm_ty K t A) (vars_ctx K G) &&
  level_eqb (fv_tm_ty K u A) (vars_ctx K G).

Definition catt_operation {K} (G : Ctx K) (A : Ty K) (t u : Tm K) :=
  level_eqb (fv_tm_ty K t A) (src_boundary K G) &&
  level_eqb (fv_tm_ty K u A) (tgt_boundary K G).

Definition catt_side {K} (G : Ctx K) (A : Ty K) (t u : Tm K) :=
  catt_coherence G A t u || catt_operation G A t u.
