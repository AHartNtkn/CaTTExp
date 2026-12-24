(* A path between test triangles induces a path of pullback maps with
   the family projection prescribed by the two lift comparisons. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Subst Core.Equations Core.FibData Core.InductionEvery.
From CaTTExp Require Import Core.PullbackTestChangeMap.
Import ListNotations.
Module Test := PullbackTestChangeMap.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := pullback_test_change_context.
Local Abbreviation P := Test.P.
Local Abbreviation Q := Test.Q.
Local Abbreviation R := (v 0).
Local Abbreviation H := (eq_ty Test.label).
Local Definition label := v 8.
Local Definition args (c : Tm K) := sub_extend (ids 8) c.
Local Definition original := mp P Q pullback_test_change.
Local Definition updated c := mp P Q (subst_tm pullback_test_change (args c)).
Local Definition identity := Equations.same cell original.
Local Definition map_type c := eqv (hom P Q) (tm original) (tm (updated c)).
Definition pullback_test_triangle_change_context := motive_ctx G H label.
Definition pullback_test_triangle_change :=
  InductionEvery.J cell G H label (map_type (v 9)) (ids 9) (pf identity) (v 9) (v 10).
Theorem pullback_test_triangle_change_ok :
  ok_tm K bare_kernel pullback_test_triangle_change_context pullback_test_triangle_change (map_type (v 9)).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition first := eqn P R (tm Test.l) (tm (cmp original Test.l')) pullback_test_change_family.
Local Definition second c :=
  eqn P R (tm Test.l) (tm (cmp (updated c) Test.l')) (subst_tm pullback_test_change_family (args c)).
Local Definition j_path c eta :=
  eqn P Q (tm original) (tm (updated c))
    (InductionEvery.J cell G H label (map_type (v 9)) (ids 9) (pf identity) c eta).
Local Definition family_type c eta :=
  let changed := post_ cell (j_path c eta) Test.l' in
  eqv (eq_ty changed) (pf changed) (pf (thn cell (turn cell first) (second c))).
Local Definition label_refl := refl_ cell H label.
Local Definition beta := J_comp cell G H label (map_type (v 9)) (ids 9) (pf identity).
Local Definition base :=
  let h := mp (v 0) (v 1) (v 3) in let p := mp (v 1) (v 2) (v 4) in
  let path_type := eqv (hom (v 0) (v 1)) (tm h) (tm h) in
  let x := eqn (v 0) (v 1) (tm h) (tm h) (v 5) in
  let d := eqn (v 0) (v 2) (v 7) (tm (cmp h p)) (v 8) in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; path_type;
    eqv path_type (v 5) (pf (Equations.same cell h)); ob 0 2; eq_ty d]
    (eq_ty (post_ cell x p)) (pf (post_ cell x p)) (pf (thn cell (turn cell d) d))
    [P; Q; R; tm original; tm Test.l'; pf (j_path label label_refl); beta; tm Test.l; pf first].
Local Lemma base_ok : ok_tm K bare_kernel G base (family_type label label_refl).
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition pullback_test_triangle_change_family :=
  InductionEvery.J cell G H label (family_type (v 9) (v 10)) (ids 9) base (v 9) (v 10).
Theorem pullback_test_triangle_change_family_ok :
  ok_tm K bare_kernel pullback_test_triangle_change_context pullback_test_triangle_change_family (family_type (v 9) (v 10)).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_test_triangle_change_ok.
Print Assumptions pullback_test_triangle_change_family_ok.
