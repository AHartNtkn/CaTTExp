(* A monic map into a groupoid equips its source with groupoid data. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.GroupoidFibrations Core.CarrierData Core.MonicCancellation.
From CaTTExp Require Import Core.LoopNaturality Core.MonicLoopReflection
  Core.ArrowTransportLaws Core.ArrowTransportPostcomposition.
Import ListNotations.
Module N := LoopNaturality.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition m := mp A B (v 2).
Local Definition kernel_pair := pull st A B (tm m) A (tm m).
Local Definition mono := eqn kernel_pair A
  (p_up st A B (tm m) A (tm m)) (p_down st A B (tm m) A (tm m)) (v 3).
Local Definition mono_over := post_ cell mono m.
Definition monic_groupoid_context :=
  ctx_of [star; star; ob 0 1; eq_ty mono;
    eqv (eq_ty mono_over) (pf mono_over) (p_cell st A B (tm m) A (tm m));
    datum_c st B; datum_r st cell B 5].
Local Definition W := v 7.
Local Definition x := v 8.
Local Definition y := v 9.
Local Definition alpha := v 10.
Local Definition H := hom W A.
Local Definition H' := hom W B.
Definition monic_groupoid_arrow_context :=
  extend (extend (extend (extend monic_groupoid_context star) H) H) (arr H x y).
Local Abbreviation G := monic_groupoid_arrow_context.
Local Definition x_m := comp W A x B (tm m).
Local Definition y_m := comp W A y B (tm m).
Local Definition alpha_m := whisker W A x y alpha B (tm m).
Local Definition img_args := subs [B; v 5; v 6; W; x_m; y_m; alpha_m].
Local Definition image_path := eqn W B x_m y_m (subst_tm phi_bar img_args).
Local Definition image_arrow_law := subst_tm phi_eq img_args.
Local Definition cancel_args := subs [A; B; tm m; W; x; y; pf image_path; v 3; v 4].
Definition monic_groupoid_path := subst_tm monic_cancellation_path cancel_args.
Local Definition e := eqn W A x y monic_groupoid_path.
Local Definition e_m := post_ cell e m.
Local Definition image_path_law := subst_tm monic_cancellation_over_base cancel_args.
Local Definition unit_x := same cell (mp W A x).
Local Definition unit_x_m := post_ cell unit_x m.
Local Definition path_arr d := arrow_of cell (hom (from d) (to d)) (lhs d) (rhs d) (pf d).
Local Definition normal := carry W A x x x y (pf unit_x) (pf e) alpha.
Local Definition normal_m := whisker W A x x normal B (tm m).
Local Definition mapped a := carry W B x_m x_m x_m y_m (pf unit_x_m) (pf e_m) a.

Local Definition generic_swap W A a b e e' pair :=
  let H0 := ob 0 1 in let T := arr H0 (v 2) (v 3) in
  FibData.under cell [star; star; H0; H0; T; T; eqv T (v 4) (v 5)]
    T (v 5) (v 4) [W; A; a; b; e; e'; pair].

Local Definition compare_image_arrows :=
  let H0 := ob 0 1 in let T := arr H0 (v 2) (v 3) in
  let p := eqv H0 (v 2) (v 3) in
  let directed h := arrow_of cell H0 (v 2) (v 3) h in
  FibData.under cell [star; star; H0; H0; p; p; eqv p (v 4) (v 5)]
    T (directed (v 5)) (directed (v 4)) [W; B; x_m; y_m; pf e_m; pf image_path; image_path_law].
Local Definition image_is_arrow_of_path :=
  N.join_arrows W B x_m y_m alpha_m (path_arr image_path) (path_arr e_m)
    (generic_swap W B x_m y_m (path_arr image_path) alpha_m image_arrow_law)
    compare_image_arrows.
Local Definition compare_transport :=
  subst_tm arrow_transport_postcomposition
    (subs [W; A; B; x; x; x; y; pf unit_x; pf e; alpha; tm m]).
Local Definition replace_image :=
  subst_tm arrow_transport_congruence
    (subs [W; B; x_m; x_m; x_m; y_m; pf unit_x_m; pf e_m;
      alpha_m; path_arr e_m; image_is_arrow_of_path]).

Local Definition right_unit_after_transport :=
  let px := mp (v 0) (v 1) (v 3) in
  let d := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in
  let g := mp (v 1) (v 2) (v 6) in
  let xg := tm (cmp px g) in
  let a := post_ cell (same cell px) g in let b := post_ cell d g in
  let U := hom (v 0) (v 2) in
  FibData.under cell [star; star; star; ob 0 1; ob 0 1; eq_ty d; ob 1 2]
    (arr U xg xg)
    (carry (v 0) (v 2) xg xg xg (rhs b) (pf a) (pf b) (path_arr b))
    (unit_ U xg) [W; A; B; x; y; pf e; tm m].
Local Definition image_normal_trivial :=
  N.join_arrows W B x_m x_m normal_m (mapped alpha_m) (unit_ H' x_m)
    compare_transport
    (N.join_arrows W B x_m x_m (mapped alpha_m) (mapped (path_arr e_m))
      (unit_ H' x_m) replace_image right_unit_after_transport).
Local Definition reflection_args := subs [A; B; tm m; v 3; v 4; W; x; normal; image_normal_trivial].
Local Definition normal_trivial := subst_tm monic_loop_reflection reflection_args.

Local Lemma reflection_args_ok : ok_sub K bare_kernel G reflection_args monic_loop_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma normal_trivial_ok :
  ok_tm K bare_kernel G normal_trivial (eqv (arr H x x) normal (unit_ H x)).
Proof.
  exact (tm_subst K bare_kernel monic_loop_context G reflection_args reflection_args_ok
    eq_refl _ _ monic_loop_reflection_ok).
Qed.

(* Assemble the two comparisons after reflecting the identity of the loop. *)
Local Definition finish_H : Ty K := ob 0 1.
Local Definition finish_path := eqn (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition finish_unit := same cell (mp (v 0) (v 1) (v 2)).
Local Definition finish_normal :=
  carry (v 0) (v 1) (v 2) (v 2) (v 2) (v 3) (pf finish_unit) (v 4) (v 5).
Local Definition finish_context :=
  ctx_of [star; star; finish_H; finish_H; eq_ty finish_path;
    arr finish_H (v 2) (v 3); eqv (arr finish_H (v 2) (v 2))
      finish_normal (unit_ finish_H (v 2))].
Local Definition finish_term :=
  let W := v 0 in let A := v 1 in let x := v 2 in let y := v 3 in
  let H := hom W A in let e := finish_path in let a := v 5 in
  let rt := pf (turn cell finish_unit) in let rp := pf (turn cell e) in
  let back b := carry W A x y x x rt rp b in
  let normal := finish_normal in let u := unit_ H x in
  let base := FibData.under cell [star; star; H; H; eq_ty e] (arr H x y)
    (path_arr e) (back u) [W; A; x; y; pf e] in
  let lifted := subst_tm arrow_transport_congruence
    (subs [W; A; x; y; x; x; rt; rp; u; normal;
      generic_swap W A x x normal u (v 6)]) in
  let restored := subst_tm arrow_transport_inverse
    (subs [W; A; x; x; x; y; pf finish_unit; pf e; a]) in
  N.join_arrows W A x y (path_arr e) (back u) a base
    (N.join_arrows W A x y (back u) (back normal) a lifted restored).
Local Definition finish_type := eqv (arr finish_H (v 2) (v 3)) (path_arr finish_path) (v 5).
Local Lemma finish_ok : ok_tm K bare_kernel finish_context finish_term finish_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition finish_args := subs [W; A; x; y; pf e; alpha; normal_trivial].
Local Lemma finish_args_ok : ok_sub K bare_kernel G finish_args finish_context.
Proof.
  apply ok_snoc; [|exact normal_trivial_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition monic_groupoid_arrow := subst_tm finish_term finish_args.
Theorem monic_groupoid_arrow_ok :
  ok_tm K bare_kernel G monic_groupoid_arrow (eqv (arr H x y) (path_arr e) alpha).
Proof. exact (tm_subst K bare_kernel _ _ _ finish_args_ok eq_refl _ _ finish_ok). Qed.
Theorem monic_groupoid_path_ok : ok_tm K bare_kernel G monic_groupoid_path (eq_ty e).
Proof.
  assert (good : ok_sub K bare_kernel G cancel_args monic_cancellation_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (fst (monic_cancellation_at _ _ good)).
Qed.

Local Definition datum_args :=
  subs [A; B; tm m; v 3; v 4; v 5; v 6; cot st A; end_a st A; end_b st A; ucell st A].
Local Lemma datum_args_ok : ok_sub K bare_kernel monic_groupoid_context datum_args G.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition monic_groupoid_datum := subst_tm monic_groupoid_path datum_args.
Definition monic_groupoid_datum_law := subst_tm monic_groupoid_arrow datum_args.
Theorem monic_groupoid_datum_ok :
  (ok_tm K bare_kernel monic_groupoid_context monic_groupoid_datum (datum_c st A) *
   ok_tm K bare_kernel monic_groupoid_context monic_groupoid_datum_law
    (eqv (arr (hom (cot st A) A) (end_a st A) (end_b st A))
      (arrow_of cell (hom (cot st A) A) (end_a st A) (end_b st A) monic_groupoid_datum)
      (ucell st A)))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ datum_args_ok eq_refl _ _ monic_groupoid_path_ok).
  - exact (tm_subst K bare_kernel _ _ _ datum_args_ok eq_refl _ _ monic_groupoid_arrow_ok).
Qed.
Print Assumptions monic_groupoid_datum_ok.
