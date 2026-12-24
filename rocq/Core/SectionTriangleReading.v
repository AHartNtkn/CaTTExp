(* Reading the raw last square of a section cone as compatibility
   with the action of the prefix on the evaluation domain. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Structures Core.StructureNames
  Core.Equations Core.Telescope Core.PointMorphisms Core.ConstantTargets Core.ExtensionSections
  Core.PullbackCompositionBoundary.
From CaTTExp Require Import Core.SectionExtensionAction Core.ActionUnitTriangles.
From CaTTExp Require Core.PullLifts.
Import ListNotations.
Module Action := SectionExtensionAction.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := extension_sections_signature.
Local Abbreviation R := (v 1).
Local Abbreviation M := (v 3).
Local Abbreviation P := Action.source.
Local Abbreviation m := (mp M R (v 4)).
Local Definition p := mp P R Action.first.
Local Definition e := mp P M (v 7).
Local Definition d := eqn P R (tm (cmp e m)) (tm p) (v 8).
Local Definition before_e := Brep.take 8 E.

Local Definition target := subs (Row 0 5 ++ Row 9 3).
Local Definition H := hom P M.

Local Definition zeta := eqn P P Action.at_identity (unit_ star P) Action.beta.
Local Definition identity_return := action_unit_return zeta e.
Local Definition hold_src := Row 0 7.
Local Definition hold_tgt := Row 9 2.
Local Definition hold_mor := Row 12 2.
Local Definition at_action := subs (hold_src ++ hold_tgt ++ hold_mor).
Local Definition action := mp P (subst_tm P target) (subst_tm section_extension_action at_action).
Local Definition e_target := mp (cod_ action) M (v 11).
Local Definition p_target := mp (cod_ action) R (subst_tm Action.first target).
Local Definition left_held e' t h :=
  constant st 5 section_extension_prefix H hold_src t h e'.
Local Definition left_nat e' t h :=
  along st 5 section_extension_prefix H hold_src t h e'.
Local Definition e_origin := tm (cmp (mp P P Action.at_identity) e).
Local Definition held := eqn P M (left_nat e_origin hold_tgt hold_mor) e_origin
  (left_held e_origin hold_tgt hold_mor).
Local Definition eval_comparison := path cell identity_return
  [turn cell held; eqn P M (lhs held) (tm (cmp action e_target)) (v 14)].
Definition section_raw_left := thn cell (post_ cell eval_comparison m) (assoc cell action e_target m).
Definition section_raw_right :=
  eqn P R (tm p) (tm (cmp action p_target)) (subst_tm section_extension_action_projection at_action).
Local Definition moved left right :=
  cv P R (lhs left) (lhs right) (v 8) (rhs left) (pf left) (rhs right) (pf right).
Local Definition raw_motive := eqv (raw_t 5 E 8) (raw_c 5 E 8)
  (moved section_raw_left section_raw_right).
Local Definition raw_index := over_frame before_e (eq_ty d) raw_motive.

Local Definition ones := PointMorphisms.ones 5 E 8.
Local Definition identity_args := subs (Row 0 9 ++ Row 5 3 ++ ones).
Local Definition at_one t := subst_tm t identity_args.
Local Definition held_one := eqn P M (at_one (lhs held)) e_origin (at_one (pf held)).
Local Definition raw_e_one := eqn P M (lhs held_one) e_origin (nth 2 ones (v 0)).
Local Definition held_beta :=
  kn_beta 5 (ConstantTargets.over_frame section_extension_prefix H
    (constant_C st 5 section_extension_prefix H))
    (hold_src ++ [e_origin; along_one st 5 section_extension_prefix H hold_src e_origin]).
Local Definition eval_one := at_one (pf eval_comparison).
Local Definition eval_one_normal :=
  let H := ob 0 1 in
  let edge a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in
  let r := edge 2 3 5 in let s := edge 4 3 6 in let t := edge 4 3 7 in
  let loop := path cell r [turn cell s; t] in
  FibData.under cell
    [star; star; H; H; H; eq_ty r; eq_ty s; eq_ty t; eqv (eq_ty s) (pf s) (pf t)]
    (eq_ty r) (pf loop) (pf r)
    [P; M; tm e; e_origin; lhs held_one; pf identity_return; pf held_one; pf raw_e_one; held_beta].
Local Definition left_one := eqn P R (lhs d)
  (comp P P Action.at_identity R (lhs d)) (at_one (pf section_raw_left)).
Local Definition right_one := eqn P R (rhs d)
  (comp P P Action.at_identity R (rhs d)) (at_one (pf section_raw_right)).
Local Definition standard_left := action_unit_return zeta (lhs_m d).
Local Definition standard_right := action_unit_return zeta (rhs_m d).
Local Definition interim_left := thn cell (post_ cell identity_return m)
  (assoc cell (mp P P Action.at_identity) e m).
Local Definition left_one_mid :=
  let f := mp (v 0) (v 1) (v 3) in let g := mp (v 0) (v 1) (v 4) in
  let k := mp (v 1) (v 2) (v 5) in
  let a := eqn (v 0) (v 1) (tm f) (tm g) (v 6) in
  let b := eqn (v 0) (v 1) (tm f) (tm g) (v 7) in
  let c := eqn (v 0) (v 2) (tm (cmp g k)) (v 9) (v 10) in
  let first := thn cell (post_ cell a k) c in
  FibData.under cell
    [star; star; star; ob 0 1; ob 0 1; ob 1 2; eq_ty a; eq_ty b; eqv (eq_ty a) (pf a) (pf b); ob 0 2; eq_ty c]
    (eq_ty first) (pf first) (pf (thn cell (post_ cell b k) c))
    [P; M; R; tm e; e_origin; tm m; eval_one; pf identity_return; eval_one_normal;
     rhs left_one; pf (assoc cell (mp P P Action.at_identity) e m)].
Local Definition left_one_normal :=
  PullbackCompositionBoundary.join left_one interim_left standard_left left_one_mid
    (subst_tm ActionUnitTriangles.Composite.proof
      (subs [P; R; Action.at_identity; Action.beta; M; tm e; tm m])).
Local Definition right_one_normal := kn_beta 5
  (d_ctx section_extension_prefix [] (d_ty section_extension_action_projection_type d_nil))
  (hold_src ++ [Action.base]).
Local Definition paste_one := moved left_one right_one.
Local Definition paste_units := moved standard_left standard_right.
Local Definition cv_change :=
  PullLifts.nn [P; R; lhs d; rhs d; pf d; rhs left_one; pf standard_left;
    rhs right_one; pf standard_right; pf left_one; left_one_normal;
    pf right_one; right_one_normal].
Local Definition join_sides :=
  let H := ob 0 1 in
  let T := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; T; T; eqv T (v 4) (v 5)] T (v 5) (v 4)
    [P; R; rhs left_one; rhs right_one; paste_one; paste_units; cv_change].
Local Definition b_whisk := whisk st cell bare_same (@multimap Empty_set) 5 E
  (ids 9) (ids 9) (fun k => unit_ star (v k)) (one_at st cell bare_same (@multimap Empty_set) 5 E)
  (eq_ty d) (v 8).
Local Definition b_beta := kn_beta 5 (raw_head 5 E 8 (eq_ty d)) (Row 0 8 ++ [b_whisk]).
Local Definition pre_b :=
  BU P P Action.at_identity R (lhs d) (rhs d) (pf d).
Local Definition b_to_pre := WB P P Action.at_identity R (lhs d) (rhs d) (pf d).
Local Definition pre_to_units :=
  subst_tm ActionUnitTriangles.Path.proof (subs [P; R; Action.at_identity; Action.beta; lhs d; rhs d; pf d]).
Local Definition at_one_type := subst_ty raw_motive identity_args.
Local Definition centre :=
  tr2 P R (rhs left_one) (rhs right_one) (at_one (raw_c 5 E 8)) b_whisk paste_one b_beta
    (tr2 P R (rhs left_one) (rhs right_one) b_whisk pre_b paste_one b_to_pre
      (tr2 P R (rhs left_one) (rhs right_one) pre_b paste_units paste_one pre_to_units join_sides)).
Local Lemma centre_ok : ok_tm K bare_kernel E centre at_one_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition raw_component k :=
  comp_ty st cell bare_same (@multimap Empty_set) 5 E k (entry E k) (ids 9) target
    (fun i => v (12 + (i - 5))) (fun i => v (12 + (i - 5))).
Definition section_triangle_reading_context :=
  fold_left (@extend K) (map (fun i => subst_ty (entry E i) target) (seq 5 3) ++
    [hom (v 5) (v 9); raw_component 6; raw_component 7]) E.
Definition section_triangle_reading :=
  former (st (mk_st s_nat true 5 0)) raw_index (sub_extend (ids 15) centre).
Theorem section_triangle_reading_ok :
  ok_tm K bare_kernel section_triangle_reading_context section_triangle_reading raw_motive.
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
Qed.
Print Assumptions section_triangle_reading_ok.
