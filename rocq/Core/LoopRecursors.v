(* Loop recursors, their postcomposition, and the reading of their
   first-structure lift data. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.StructureNames Core.PointMorphisms Core.GroupoidFibrations.
From CaTTExp Require Import Core.LoopNaturality.
Import ListNotations.
Module N := LoopNaturality.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation W := (v 0).
Local Abbreviation A := (v 1).
Local Abbreviation E := loop_signature.
Local Definition ix := sig_ix E.
Definition free_loop := at_head st s_form true 1 1 ix (ids 1).
Definition loop_point := at_head st s_gen true 1 2 ix (ids 1).
Definition loop_arrow := at_head st s_gen true 1 3 ix (ids 1).
Definition loop_rec := at_head st s_lift true 1 1 ix (ids 4).
Local Abbreviation L := free_loop.

Definition loop_fusion_context := ncx st cell bare_same (@multimap Empty_set) 1 E 4.
Local Definition rec_source := loop_rec.
Local Definition rec_target := subst_tm loop_rec (subs [W; v 4; v 5; v 6]).
Local Definition fusion_type := eqv (hom L (v 4))
  (comp L A rec_source (v 4) (v 7)) rec_target.
Local Definition fusion :=
  former (st (mk_st s_nat true 1 0)) (d_ctx E [] (d_ty fusion_type d_nil))
    (sub_extend (ids 10) (pf (one_r cell (mp L A rec_source)))).
Local Lemma fusion_ok : ok_tm K bare_kernel loop_fusion_context fusion fusion_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition loop_postcomposition_context := extend (extend E star) (ob 1 4).
Local Abbreviation G := loop_postcomposition_context.
Local Definition destination := v 4.
Local Definition m := v 5.
Local Definition f := v 2.
Local Definition f_m := comp W A f destination m.
Local Definition alpha_m := whisker W A f f (v 3) destination m.
Local Definition prefix := subs [W; A; f; v 3; destination; f_m; m].
Local Definition raw_point := subst_tm (pf N.point_ar) prefix.
Local Definition normalization_args := sub_extend prefix raw_point.
Local Definition read_point := subst_tm (pf loop_morphism_point) normalization_args.
Local Definition normalize :=
  let H := ob 0 1 in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let e := thn cell (turn cell p) p in
  FibData.under cell [star; star; H; H; eq_ty p] (eq_ty e) (pf e) (pf (same cell (rhs_m p)))
    [W; destination; subst_tm N.point_natural prefix; f_m; raw_point].
Local Definition reading := subst_tm loop_raw_comparison normalization_args.
Local Definition arrow_from := subst_tm N.lhs_loop normalization_args.
Local Definition arrow_middle := subst_tm N.moved_loop normalization_args.
Local Definition normalize_arrow :=
  let H := ob 0 1 in
  let T := arr H (v 2) (v 3) in
  let p := eqn (v 0) (v 1) (v 2) (v 2) (v 5) in
  let q := eqn (v 0) (v 1) (v 3) (v 3) (v 6) in
  let moved := carry (v 0) (v 1) (v 2) (v 3) (v 2) (v 3) (pf (turn cell p)) (pf (turn cell q)) (v 4) in
  FibData.under cell
    [star; star; H; H; T; eq_ty p; eq_ty q;
      eqv (eq_ty p) (pf p) (pf (same cell (lhs_m p)));
      eqv (eq_ty q) (pf q) (pf (same cell (lhs_m q)))]
    T moved (v 4) [W; destination; f_m; f_m; alpha_m; read_point; read_point; normalize; normalize].
Local Definition raw_arrow :=
  N.join_arrows W destination f_m f_m arrow_from arrow_middle alpha_m reading normalize_arrow.
Local Definition fusion_args := subs [W; A; f; v 3; destination; f_m; alpha_m; m; raw_point; raw_arrow].
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args loop_fusion_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition loop_rec_postcomposition := subst_tm fusion fusion_args.
Definition loop_rec_postcomposition_type :=
  eqv (hom L destination) (comp L A loop_rec destination m)
    (subst_tm loop_rec (subs [W; destination; f_m; alpha_m])).
Theorem loop_rec_postcomposition_ok :
  ok_tm K bare_kernel G loop_rec_postcomposition loop_rec_postcomposition_type.
Proof. exact (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ fusion_ok). Qed.
Print Assumptions loop_rec_postcomposition_ok.


Local Definition raw_lift := lift_sub st true 1 ix E.
Local Definition lift_morphism :=
  subs ([W; L; loop_point; loop_arrow; A; f] ++ map (sub_lookup raw_lift) [4;5]).
Local Lemma lift_morphism_ok :
  ok_sub K bare_kernel E lift_morphism loop_comparison_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition loop_rec_point := subst_tm (pf loop_morphism_point) lift_morphism.
Local Definition rec_loop := whisker W L loop_point loop_point loop_arrow A loop_rec.
Local Definition read_arrow :=
  carry W A f f (comp W L loop_point A loop_rec) (comp W L loop_point A loop_rec)
    (pf (turn cell (eqn W A (comp W L loop_point A loop_rec) f loop_rec_point)))
    (pf (turn cell (eqn W A (comp W L loop_point A loop_rec) f loop_rec_point))) rec_loop.
Local Definition raw_lift_arrow := sub_lookup raw_lift 6.
Local Definition raw_lift_arrow_start := subst_tm N.lhs_loop lift_morphism.
Definition loop_rec_arrow :=
  N.join_arrows W A f f read_arrow raw_lift_arrow_start (v 3)
    (
     let X := arr (ob 0 1) (v 2) (v 3) in
     FibData.under cell [star; star; ob 0 1; ob 0 1; X; X; eqv X (v 4) (v 5)]
       X (v 5) (v 4)
       [W; A; f; f; raw_lift_arrow_start; read_arrow; subst_tm loop_raw_comparison lift_morphism])
    raw_lift_arrow.
Theorem loop_rec_read_ok :
  (ok_tm K bare_kernel E loop_rec_point
    (eqv (hom W A) (comp W L loop_point A loop_rec) f) *
   ok_tm K bare_kernel E loop_rec_arrow (eqv (arr (hom W A) f f) read_arrow (v 3)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions loop_rec_read_ok.
