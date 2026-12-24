(* The ordinary comparison of compatible pullback cones with the same
   domain, with its path at either projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.PointMorphisms Core.Cells Core.Subst.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.CoverPoints Core.PullbackFusion.
Import ListNotations.
Local Abbreviation name := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var name).
Local Abbreviation thn := (thn cell).
Local Abbreviation path := (path cell).
Local Abbreviation turn := (turn cell).
Local Abbreviation pre_ := (pre_ cell).
Local Abbreviation post_ := (post_ cell).
Local Abbreviation assoc := (assoc cell).
Local Abbreviation one_l := (one_l cell).

Local Definition p := mpv 0 1 2.
Local Definition u := mpv 3 1 4.
Local Definition h := id_ (v 5) (K:=name).
Local Definition e1 := mpv 5 0 6.
Local Definition r1 := mpv 5 3 7.
Local Definition e2 := mpv 5 0 8.
Local Definition r2 := mpv 5 3 9.
Local Definition c2 := eqn (v 5) (v 1) (tm (cmp e2 p)) (tm (cmp r2 u)) (v 10).
Local Definition alpha := eqn (v 5) (v 0) (tm e1) (tm e2) (v 11).
Local Definition beta := eqn (v 5) (v 3) (tm r1) (tm r2) (v 12).
Local Definition ua := thn alpha (turn (one_l e2)).
Local Definition ub := thn beta (turn (one_l r2)).
Local Definition with_identity := path (post_ ua p)
  [assoc h e2 p; pre_ h c2; turn (assoc h r2 u); turn (post_ ub u)].
Local Definition direct := path (post_ alpha p) [c2; turn (post_ beta u)].
Local Definition normalize_cone_context : list (Ty name) :=
  [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3;
    ob 5 0; ob 5 3; eq_ty c2; eq_ty alpha; eq_ty beta].
Local Definition project_after_unit (a : eq_ (K := name)) (p : map_ (K := name)) :=
  let a_ := eqvv 0 1 (v 2) (v 3) 4 in
  let p_ := mpv 1 5 6 in
  let i := id_ (v 0) in
  let target := rhs_m a_ in
  let left := post_ (thn a_ (turn (one_l target))) p_ in
  let right := path (post_ a_ p_) [turn (one_l (cmp target p_)); turn (assoc i target p_)] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty a_; star; ob 1 5]
    (eq_ty left) (pf left) (pf right) [from a; to a; lhs a; rhs a; pf a; cod_ p; tm p].

Local Definition precompose_by_unit (a : eq_ (K := name)) :=
  let a_ := eqvv 0 1 (v 2) (v 3) 4 in
  let left := pre_ (id_ (v 0)) a_ in
  let right := path (one_l (lhs_m a_)) [a_; turn (one_l (rhs_m a_))] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty a_]
    (eq_ty left) (pf left) (pf right) [from a; to a; lhs a; rhs a; pf a].

Local Definition normalize_cone_comparison :=
  CoverPoints.calc
    [(0, true, post_ alpha p); (1, true, c2); (2, false, post_ beta u);
     (1, false, one_l (cmp e2 p)); (2, false, one_l (cmp r2 u));
     (4, false, assoc h e2 p); (5, false, assoc h r2 u)]
    [(0, 6, post_ ua p, (fun g _ => path (g 0) [turn (g 3); turn (g 5)]), project_after_unit alpha p);
     (3, 7, post_ ub u, (fun g _ => path (g 2) [turn (g 4); turn (g 6)]), project_after_unit beta u);
     (4, 5, pre_ h c2, (fun g _ => path (g 3) [g 1; turn (g 4)]), precompose_by_unit c2)]
    (fun g _ => path (g 0) [g 1; turn (g 2)])
    (fun g s => path (s 0) [g 5; s 2; turn (g 6); turn (s 1)]).

Local Lemma normalize_cone_comparison_ok :
  ok_tm name T (ctx_of normalize_cone_context) normalize_cone_comparison
    (eqv (eq_ty direct) (pf direct) (pf with_identity)).
Proof. refine (snd (checks_sound name T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Abbreviation st := (@structure Empty_set).
Local Definition P := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition c1 := eqn (v 5) (v 1) (lhs direct) (rhs direct) (v 13).
Definition compatible_pullback_cones_context : Ctx name :=
  ctx_of (normalize_cone_context ++
    [eq_ty c1; eqv (eq_ty c1) (pf c1) (pf direct)]).
Local Definition left_lift :=
  pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 13).
Local Definition right_lift :=
  pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 10).
Local Definition normal_compatibility :=
  tr2 (v 5) (v 1) (lhs direct) (rhs direct) (v 13) (pf direct)
    (pf with_identity) (v 14) normalize_cone_comparison.

Local Definition fuse_arguments :=
  subs [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 13;
    v 5; v 8; v 9; v 10; tm h; pf ua; pf ub; normal_compatibility].

Local Definition fused_lifts :=
  eqn (v 5) P (tm (cmp h (mp (v 5) P right_lift))) left_lift
    (subst_tm PullLiftLoops.PFs fuse_arguments).

Definition compatible_pullback_cones_comparison :=
  pf (thn (turn fused_lifts) (one_l (mp (v 5) P right_lift))).

Definition compatible_pullback_cones_comparison_type : Ty name :=
  eqv (hom (v 5) P) left_lift right_lift.

Lemma compatible_pullback_cones_comparison_checked :
  checks name T 60 compatible_pullback_cones_context compatible_pullback_cones_comparison
    compatible_pullback_cones_comparison_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem compatible_pullback_cones_comparison_ok :
  ok_tm name T compatible_pullback_cones_context compatible_pullback_cones_comparison
    compatible_pullback_cones_comparison_type.
Proof. exact (snd (checks_sound name T 60 _ _ _ compatible_pullback_cones_comparison_checked)). Qed.

Local Definition post_unit (f p : map_ (K := name)) :=
  let f' := mpv 0 1 2 in
  let p' := mpv 1 3 4 in
  let h' := id_ (v 0) in
  let start := post_ (one_l f') p' in
  let finish := thn (assoc h' f' p') (one_l (cmp f' p')) in
  FibData.under cell [star; star; ob 0 1; star; ob 1 3]
    (eq_ty start) (pf start) (pf finish) [dom f; cod_ f; tm f; cod_ p; tm p].

Local Definition post_inverse_then (d e : eq_ (K := name)) (p : map_ (K := name)) :=
  let d' := eqvv 0 1 (v 3) (v 2) 4 in
  let e' := eqvv 0 1 (v 3) (v 5) 6 in
  let p' := mpv 1 7 8 in
  let start := post_ (thn (turn d') e') p' in
  let finish := thn (turn (post_ d' p')) (post_ e' p') in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty d'; ob 0 1; eq_ty e'; star; ob 1 7]
    (eq_ty start) (pf start) (pf finish)
    [from d; to d; rhs d; lhs d; pf d; rhs e; pf e; cod_ p; tm p].

Local Definition first_cone := [v 5; v 6; v 7; v 13].
Local Definition second_cone := [v 5; v 8; v 9; v 10].
Local Definition span := [v 0; v 1; v 2; v 3; v 4].
Local Definition right_map := mp (v 5) P right_lift.
Local Definition leg_index (test : bool) := if test then 7 else 6.
Local Definition leg_object (test : bool) := if test then v 3 else v 0.
Local Definition leg_cell test cone :=
  lk 5 PullLifts.PS span cone (leg_index test) (leg_object test).
Local Definition leg_projection (test : bool) :=
  let projection := if test then p_down else p_up in
  mp P (leg_object test) (projection st (v 0) (v 1) (v 2) (v 3) (v 4)).

Local Definition projected_cone_comparison test :=
  post_ (thn (turn fused_lifts) (one_l right_map)) (leg_projection test).
Local Definition computed_cone_comparison (test : bool) :=
  path (turn (leg_cell test first_cone)) [if test then beta else alpha; leg_cell test second_cone].

Definition compatible_pullback_cones_at_projection (test : bool) :=
  let first := leg_cell test first_cone in
  let second := leg_cell test second_cone in
  let between := if test then beta else alpha in
  let over_identity := if test then ub else ua in
  let target := if test then r2 else e2 in
  let projection := leg_projection test in
  CoverPoints.calc
    [(0, true, first); (0, true, between); (2, true, second);
     (2, false, one_l target); (3, false, one_l (cmp right_map projection));
     (5, false, assoc h right_map projection)]
    [(0, 4, over_identity, (fun g _ => thn (g 1) (turn (g 3))), refl_ cell (eq_ty over_identity) (pf over_identity));
     (5, 4, pre_ h (turn second), (fun g _ => path (g 4) [turn (g 2); turn (g 3)]),
        precompose_by_unit (turn second));
     (6, 1, post_ fused_lifts projection, (fun g s => path (g 5) [s 1; turn (s 0); g 0]),
        subst_tm (PullbackFusion.fusion_projection test) fuse_arguments);
     (6, 3, post_ (one_l right_map) projection, (fun g _ => thn (g 5) (g 4)), post_unit right_map projection);
     (1, 3, projected_cone_comparison test, (fun _ s => thn (turn (s 2)) (s 3)),
        post_inverse_then fused_lifts (one_l right_map) projection)]
    (fun _ s => s 4) (fun g _ => path (turn (g 0)) [g 1; g 2]).

Definition compatible_pullback_cones_at_projection_type test :=
  let projected := projected_cone_comparison test in
  eqv (eq_ty projected) (pf projected) (pf (computed_cone_comparison test)).

Theorem compatible_pullback_cones_at_projection_ok test :
  ok_tm name T compatible_pullback_cones_context (compatible_pullback_cones_at_projection test)
    (compatible_pullback_cones_at_projection_type test).
Proof. destruct test; refine (snd (checks_sound name T 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition compatible_pullback_cones_at_base := compatible_pullback_cones_at_projection true.
Definition compatible_pullback_cones_at_base_type := compatible_pullback_cones_at_projection_type true.
Definition compatible_pullback_cones_at_base_ok := compatible_pullback_cones_at_projection_ok true.

Theorem compatible_pullback_cones_at D s :
  ok_sub name T D s compatible_pullback_cones_context ->
  (ok_tm name T D (subst_tm compatible_pullback_cones_comparison s)
     (subst_ty compatible_pullback_cones_comparison_type s) *
   ok_tm name T D (subst_tm compatible_pullback_cones_at_base s)
     (subst_ty compatible_pullback_cones_at_base_type s))%type.
Proof.
  intros args.
  pose proof (fst (checks_sound name T 60 _ _ _ compatible_pullback_cones_comparison_checked))
    as formed.
  pose proof (ctx_scope name T _ formed) as scope.
  split.
  - exact (tm_subst name T _ _ _ args scope _ _ compatible_pullback_cones_comparison_ok).
  - exact (tm_subst name T _ _ _ args scope _ _ compatible_pullback_cones_at_base_ok).
Qed.

Print Assumptions compatible_pullback_cones_at_projection_ok.
Print Assumptions compatible_pullback_cones_at.
