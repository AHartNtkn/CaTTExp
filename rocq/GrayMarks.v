From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith GraySupport.
Import ListNotations.

(* The object annotations consulted by the cell rules are inputs.
   This judgment has no object formers or object-mark introduction rules. *)
Definition is_inv m := match m with inv => true | _ => false end.
Definition is_ps m := match m with ps_mark => true | _ => false end.
Definition is_scheme n m := match m with scheme k => Pos.eqb n k | _ => false end.
Definition is_mix lo gap hi m :=
  match m with mix a b c => Nat.eqb lo a && (Nat.eqb gap b && Nat.eqb hi c) | _ => false end.

Definition grpd_le (h : nat) (m : mark) : bool :=
  match m with
  | grpd k => Nat.leb k h
  | _ => false
  end.

Definition has_mark (test : mark -> bool) (ms : marks) (x : nat) :=
  existsb (fun '(y,m) => Nat.eqb x y && test m) ms.

Record verdict := { jinv : bool; jps : bool }.
Definition no_marks := {| jinv := false; jps := false |}.

Record factor := {
  factor_dim : nat;
  factor_marks : verdict;
  target_grpd : nat -> bool
}.

Definition positive f := Nat.ltb 0 (factor_dim f).

Fixpoint ps_factor (seen : bool) (fs : list factor) : bool :=
  match fs with
  | [] => false
  | f :: rest =>
      (seen && (positive f && jps (factor_marks f))) ||
      ps_factor (seen || positive f) rest
  end.

Fixpoint obj_segment (prefix_dim : nat) (fs : list factor) : bool :=
  match fs with
  | [] => false
  | f :: rest =>
      let grade := prefix_dim + factor_dim f in
      target_grpd f grade || obj_segment grade rest
  end.

Definition gray_inv (fs : list factor) : bool :=
  existsb (fun f => positive f && jinv (factor_marks f)) fs ||
  (forallb (fun f => negb (positive f) && jinv (factor_marks f)) fs ||
  (ps_factor false fs || obj_segment 0 fs)).

Definition gray_ps fs :=
  gray_inv fs || existsb (fun f => positive f && jps (factor_marks f)) fs.

Section Marks.
Context (sig : Signature).
Local Notation K := (constants sig).

Definition obj_grpd (ms : marks) (h : nat) (t : Tm K) : bool :=
  match t with
  | var x => has_mark (grpd_le h) ms x
  | _ => false
  end.

Definition obj_rule (ms : marks) (mt : option (Ty K)) : bool :=
  match mt with
  | Some A =>
      match endpoints A with
      | Some (_, b) => obj_grpd ms (dim K A - 1) b && Nat.ltb 1 (dim K A)
      | None => false
      end
  | None => false
  end.

Definition dim_at_least_two (mt : option (Ty K)) : bool :=
  match mt with Some A => Nat.ltb 1 (dim K A) | None => false end.

Definition cell_dim (cs : list cell) (v : nat) : nat :=
  match find (fun c => Nat.eqb (level c) v) cs with
  | Some c => hom_dim c
  | None => 0
  end.

Fixpoint factors (ms : marks) (cs : list cell) (judgments : list verdict)
    (args : list (Tm K)) (os : list nat) (g : tuple) : list factor :=
  match os, g with
  | o :: rest, v :: vs =>
      {| factor_dim := cell_dim cs v;
         factor_marks := nth v judgments no_marks;
         target_grpd := fun h =>
           match nth_error args o with Some t => obj_grpd ms h t | None => false end |}
      :: factors ms cs judgments args rest vs
  | _, _ => []
  end.

Fixpoint sub_terms (s : Sub K) : list (Tm K) :=
  match s with
  | sub_empty => []
  | sub_extend r t => sub_terms r ++ [t]
  end.

Definition coherence_verdict ms D B (judgments : list verdict) (s : Sub K) :=
  match B with
  | star => no_marks
  | arr A t u =>
      let ty := Some (subst_ty B s) in
      let top := top_chain (homs D) in
      let fs := factors ms (cells D) judgments (sub_terms s) (tl (objects D)) in
      let op := gray_operation D A t u in
      let i := gray_coherence D A t u ||
               ((op && forallb (fun g => gray_inv (fs g)) top) || obj_rule ms ty) in
      let p := dim_at_least_two ty && ((op && forallb (fun g => gray_ps (fs g)) top) || i) in
      {| jinv := i; jps := p |}
  end.

Fixpoint judge (ms : marks) (G : Ctx K) (t : Tm K) : verdict :=
  match t with
  | var x =>
      let ty := lookup G x in
      let i := has_mark is_inv ms x || obj_rule ms ty in
      {| jinv := i; jps := has_mark is_ps ms x || (i && dim_at_least_two ty) |}
  | cst k =>
      let ty := Some (const_ty sig k) in
      let i := obj_rule ms ty in
      {| jinv := i; jps := i && dim_at_least_two ty |}
  | coh D B s => coherence_verdict ms D B (judge_sub ms G s) s
  | former _ _ _ => no_marks
  end
with judge_sub (ms : marks) (G : Ctx K) (s : Sub K) : list verdict :=
  match s with
  | sub_empty => []
  | sub_extend r t => judge_sub ms G r ++ [judge ms G t]
  end.

End Marks.
