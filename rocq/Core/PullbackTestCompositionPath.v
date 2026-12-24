(* The ordinary maps induced by two changes of test compose to the
   map for the composite test arrow and its pasted triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Import Core.PullbackCones.
From CaTTExp Require Import Core.PullbackTestConeChange Core.PullbackTestComposeCone Core.PullbackTestChangeComposition Core.PullbackTestChangeMap.
Import ListNotations.
Module Test := PullbackTestChangeMap.
Module Comp := PullbackTestChangeComposition.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := pullback_test_composition_context.
Local Abbreviation R := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation P := Test.P.
Local Abbreviation F := Comp.F.
Local Abbreviation U := (v 9).
Local Abbreviation u := Test.u.
Local Abbreviation w := Test.w.
Local Abbreviation t := Test.t.
Local Abbreviation w'' := Comp.w''.
Local Abbreviation r := Test.r.
Local Abbreviation l := Test.l.
Local Abbreviation g := Test.g.
Local Abbreviation b := Comp.b.
Local Definition map := cmp g b.
Local Definition label := pullback_test_composite_label g b w'' Test.label Comp.label'.
Local Definition args := subs [R; S0; tm u; v 3; tm w; U; tm w''; tm map; pf label].
Definition pullback_test_composite_map := subst_tm pullback_test_change args.
Local Definition direct := pullback_test_changed_cone r map w'' Test.d label.
Local Definition left := Equations.same cell l.
Local Definition right := assoc cell r g b.
Local Definition final := turn cell (post_ cell right w'').
Local Definition without_left := thn cell direct final.
Local Definition with_left := path cell (post_ cell left u) [direct; final].
Local Definition solved_prefix :=
  subs [R; S0; tm u; U; tm w''; P; tm l; tm (cmp (cmp r g) b); tm l; tm (cmp r map); pf direct;
    pf left; pf right; pf Comp.further_source].
Local Lemma solved_prefix_ok :
  ok_sub K bare_kernel G solved_prefix (Brep.take 14 compatible_pullback_cones_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition algebra_args :=
  subs [P; v 3; v 5; U; S0; tm r; tm g; tm b; tm w; tm t; tm w''; pf Test.label; pf Comp.label';
    lhs Test.d; pf Test.d].
Local Definition algebra :=
  subst_tm pullback_test_compose_cone algebra_args.
Local Lemma algebra_args_ok : ok_sub K bare_kernel G algebra_args pullback_test_compose_cone_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition identity_post (f p : map_ (K := K)) :=
  let f0 := mp (v 0) (v 1) (v 3) in let p0 := mp (v 1) (v 2) (v 4) in
  let d := post_ cell (Equations.same cell f0) p0 in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2]
    (eq_ty d) (pf d) (pf (Equations.same cell (cmp f0 p0))) [dom f; cod_ f; cod_ p; tm f; tm p].
Local Definition attach_identity :=
  let H := ob 0 1 in
  let d := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let e := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in
  let p := eqn (v 0) (v 1) (v 2) (v 2) (v 7) in
  FibData.under cell [star; star; H; H; H; eq_ty d; eq_ty e; eq_ty p;
    eqv (eq_ty p) (v 7) (pf (Equations.same cell (lhs_m d)))]
    (eq_ty (thn cell d e)) (pf (thn cell d e)) (pf (path cell p [d; e]))
    [P; S0; lhs direct; rhs direct; rhs final; pf direct; pf final; pf (post_ cell left u); identity_post l u].
Local Lemma attach_identity_ok :
  ok_tm K bare_kernel G attach_identity (eqv (eq_ty without_left) (pf without_left) (pf with_left)).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition concat_context : Ctx K :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)].
Local Definition concat_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6).
Local Definition concat := coh_ cell concat_context concat_type (ids 9).
Local Lemma concat_ok : ok_tm K bare_kernel concat_context concat concat_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition concat_prefix :=
  subs [P; S0; lhs with_left; rhs with_left; pf Comp.further_source; pf without_left; pf with_left].
Local Lemma concat_prefix_ok :
  ok_sub K bare_kernel G concat_prefix (Brep.take 7 concat_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition concatenated := subst_tm concat (sub_extend (sub_extend concat_prefix algebra) attach_identity).
Local Definition solved := sub_extend solved_prefix concatenated.
Local Lemma solved_ok : ok_sub K bare_kernel G solved compatible_pullback_cones_context.
Proof.
  apply ok_snoc; [exact solved_prefix_ok|].
  assert (typed : ok_sub K bare_kernel G
    (sub_extend (sub_extend concat_prefix algebra) attach_identity) concat_context).
  { apply ok_snoc; [|exact attach_identity_ok].
    apply ok_snoc; [exact concat_prefix_ok|].
    exact (tm_subst K bare_kernel _ _ _ algebra_args_ok eq_refl _ _ pullback_test_compose_cone_ok). }
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ concat_ok).
Qed.

Local Definition compare :=
  eqn P F pullback_test_change_twice pullback_test_composite_map
    (subst_tm compatible_pullback_cones_comparison solved).
Local Definition fuse :=
  eqn P F (tm (cmp Comp.first Comp.second)) pullback_test_change_twice pullback_test_change_composition.
Definition pullback_test_composite_path := pf (thn cell fuse compare).
Definition pullback_test_composite_path_type :=
  eqv (hom P F) (lhs fuse) (rhs compare).

Theorem pullback_test_composite_path_ok :
  ok_tm K bare_kernel G pullback_test_composite_path pullback_test_composite_path_type.
Proof.
  assert (wf : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  exact (good_thn G wf fuse compare pullback_test_change_composition_ok
    (fst (compatible_pullback_cones_at _ _ solved_ok)) eq_refl eq_refl eq_refl).
Qed.
Print Assumptions pullback_test_composite_path_ok.
