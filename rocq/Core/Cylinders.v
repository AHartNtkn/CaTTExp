(* The cylinder of a cone context that β needs, computed by Naturality/ on the
   raw syntax of Syntax.v and read back into Core/Syntax.v. A cone context and
   its cylinder have only variables and coherences, so they are the same in
   both syntaxes (Core/Side.v's plain_ctx reads one way; [unplain_ctx] reads
   back). Nothing is assumed about the result: the rules that use it check it
   with is_ctx or is_sub premises. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Syntax Naturality.Cylinder Naturality.DimOne Naturality.TopFillerCore.
Module Old := CaTTExp.Syntax.
From CaTTExp Require Import Core.Syntax Core.Side.
Import ListNotations.

Section Cylinders.
Context {K : Type}.

Fixpoint unplain_ty (A : Old.Ty Empty_set) : Ty K := match A with
  | Old.star => star | Old.arr B t u => arr (unplain_ty B) (unplain_tm t) (unplain_tm u) end
with unplain_tm (t : Old.Tm Empty_set) : Tm K := match t with
  | Old.var i => var i | Old.coh D A s => coh (unplain_ctx D) (unplain_ty A) (unplain_sub s) | _ => var 0 end
with unplain_ctx (G : Old.Ctx Empty_set) : Ctx K := match G with
  | Old.empty => empty | Old.extend G A => extend (unplain_ctx G) (unplain_ty A) end
with unplain_sub (s : Old.Sub Empty_set) : Sub K := match s with
  | Old.sub_empty => sub_empty | Old.sub_extend s t => sub_extend (unplain_sub s) (unplain_tm t) end.

(* Θ of dimension at most 1: objects and arrows between variables *)
Definition low_dim (Θ : Ctx K) : bool :=
  forallb (fun i => match lookup Θ i with
                    | Some star => true | Some (arr star (var _) (var _)) => true | _ => false end) (seq 0 (len Θ)).

(* The fillers: Naturality/DimOne.v's k1 for Θ of dimension at most 1, and
   Naturality/TopFillerCore.v's family otherwise, with no opposites (a filler
   that needs one is junk, which the kernel refuses). *)
Definition old_filler (Θ : Ctx K) : Naturality.Cylinder.filler (K:=Empty_set) :=
  if low_dim Θ then Naturality.DimOne.k1
  else Naturality.TopFillerCore.top_filler no_name (fun _ => Naturality.Cylinder.junk) (S (S (len Θ))).

(* The cylinder of C with the selection Y, read back *)
Definition cylinder (Θ : Ctx K) (C : Ctx K) (Y : list bool) : Ctx K :=
  unplain_ctx (Naturality.Cylinder.cyl_ctx (old_filler Θ) (plain_ctx C) Y).
End Cylinders.
