(* Recover the raw comparison at the comma arrow from the comparison
   of the carried arrows. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.Structures Core.StructureNames
  Core.CocartesianForm Core.ConstantTargets Core.PointMorphisms Core.GroupoidFibrations Core.Subst.
From CaTTExp Require Core.PullLifts.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition S := ext_sig true (K := K).
Local Definition nt (l : list (Tm K)) i := nth i l (v 0).
Local Definition params := Row 0 5.
Local Definition source := Row 5 4.
Local Definition target := Row 9 3.
Local Definition morphism := Row 12 3.

Local Definition source_leg i := comp (v 5) (v (if Nat.eqb i 6 then 0 else 3)) (v i)
  (v 1) (v (if Nat.eqb i 6 then 2 else 4)).
Local Definition after_legs (ta hs : list (Tm K)) i :=
  let X := v (if Nat.eqb i 6 then 0 else 3) in
  side X (v 1) (v (if Nat.eqb i 6 then 2 else 4)) (mp (v 5) (nt ta 0) (nt hs 0))
    (usual_op 5 S i params source ta hs X) (mp (nt ta 0) X (nt ta (i - 5))).
Local Definition reversed_arrow a b :=
  let W := from a in let X := to a in
  carry W X (rhs a) (rhs b) (lhs a) (lhs b)
    (sym_ cell W X (lhs a) (rhs a) (pf a))
    (sym_ cell W X (lhs b) (rhs b) (pf b)) (v 8).
Local Definition carried ta hs := reversed_arrow (after_legs ta hs 6) (after_legs ta hs 7).
Local Definition raw_type := raw_t 5 S 8.
Local Definition raw_arrow := raw_c 5 S 8.
Local Definition displayed_type := eqv raw_type raw_arrow (carried target morphism).

Local Definition identity_morphism := PointMorphisms.ones 5 S 8.
Local Definition first_side := after_legs (Row 5 3) identity_morphism 6.
Local Definition last_side := after_legs (Row 5 3) identity_morphism 7.
Local Definition unit_side i F f :=
  PullLifts.side_one (v 5) F (v i) (v 1) f
    (pf (usual_op 5 S i params source (Row 5 3) identity_morphism F))
    (usual_one 5 S i params source F).

Local Definition center_args : list (Ty K) :=
  let H := ob 0 1 in
  let L x := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) x in
  let P x := eqv H x (L x) in
  let unit x := pf (Equations.turn cell (one_l cell (mp (v 0) (v 1) x))) in
  [star; star; H; H; arr H (v 2) (v 3);
   P (v 2); eqv (P (v 2)) (v 5) (unit (v 2));
   P (v 3); eqv (P (v 3)) (v 7) (unit (v 3))].
Local Definition center_carry :=
  let W := v 0 in let X := v 1 in let I := unit_ star W in
  let L x := comp W W I X x in let a := v 2 in let b := v 3 in
  FibData.under cell center_args (arr (hom W X) (L a) (L b))
    (lwhisker W W I X a b (v 4))
    (carry W X (L a) (L b) a b (sym_ cell W X a (L a) (v 5)) (sym_ cell W X b (L b) (v 7)) (v 4))
    [v 5; v 1; source_leg 6; source_leg 7; v 8; pf first_side; unit_side 6 (v 0) (v 2);
     pf last_side; unit_side 7 (v 3) (v 4)].

Local Definition A8 := match lookup S 8 with Some A => A | None => star end.
Local Definition p0 := whisk st cell bare_same (@multimap Empty_set) 5 S (ids 9) (ids 9)
  (fun k => unit_ star (v k)) (one_at st cell bare_same (@multimap Empty_set) 5 S) A8 (v 8).
Local Definition beta := kn_beta 5 (raw_head 5 S 8 A8) (Row 0 8 ++ [p0]).
Local Definition center_type := subst_ty displayed_type (subs (Row 0 9 ++ Row 5 3 ++ identity_morphism)).
Local Definition center :=
  trans_ cell (v 5) (v 1) (rhs first_side) (rhs last_side)
    (lhs_of center_type) p0 (carried (Row 5 3) identity_morphism) beta center_carry.

Local Lemma center_ok : ok_tm K bare_kernel S center center_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition comma_raw_morphism_prefix :=
  instantiate S 8 (ids 8) (ncx st cell bare_same (@multimap Empty_set) 5 (Brep.take 8 S) 8).
Definition comma_raw_arrow_type := displayed_type.
Definition comma_raw_arrow_comparison :=
  former (st (mk_st s_nat true 5 0)) (over_frame (Brep.take 8 S) A8 displayed_type)
    (subs (Row 0 9 ++ Row 9 6 ++ [center])).

Theorem comma_raw_arrow_comparison_ok :
  ok_tm K bare_kernel comma_raw_morphism_prefix comma_raw_arrow_comparison comma_raw_arrow_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_raw_arrow_comparison_ok.

(* Solve the final raw component after supplying the two usual leg
   comparisons. Their round trips through raw_op enter the comparison
   of arrows along the same endpoints. *)
Local Definition full_target := Row 9 4.
Local Definition h := mp (v 5) (v 9) (v 13).
Local Definition legA := eqn (v 5) (v 0) (v 6) (tm (cmp h (mp (v 9) (v 0) (v 10)))) (v 14).
Local Definition legR := eqn (v 5) (v 3) (v 7) (tm (cmp h (mp (v 9) (v 3) (v 11)))) (v 15).
Local Definition projectedA a := side (v 0) (v 1) (v 2) h a (mp (v 9) (v 0) (v 10)).
Local Definition projectedR a := side (v 3) (v 1) (v 4) h a (mp (v 9) (v 3) (v 11)).
Local Definition source_arrow_carried := reversed_arrow (projectedA legA) (projectedR legR).
Local Definition target_ends i := comp (v 9) (v (if Nat.eqb i 10 then 0 else 3)) (v i)
  (v 1) (v (if Nat.eqb i 10 then 2 else 4)).
Local Definition target_arrow := lwhisker (v 5) (v 9) (v 13) (v 1) (target_ends 10) (target_ends 11) (v 12).
Local Definition arrow_boundary := arr (ob 5 1) (rhs (projectedA legA)) (rhs (projectedR legR)).

(* The span and the leg types are the same as in the pullback context.
   Its arrow entries here are directed. *)
Local Definition cone_types :=
  map (fun i => match lookup S i with Some T => T | None => star end) (seq 0 9).
Local Definition target_cone_types :=
  map (fun i => subst_ty
    (match lookup S i with Some T => T | None => star end)
    (subs (params ++ full_target))) (seq 5 4).
Definition comma_compatibility_context :=
  ctx_of (cone_types ++ target_cone_types ++ [ob 5 9; eq_ty legA; eq_ty legR;
    eqv arrow_boundary source_arrow_carried target_arrow]).

Local Definition raw_left := raw_op 5 S 6 params source full_target [v 13] (v 0) legA.
Local Definition raw_right := raw_op 5 S 7 params source full_target [v 13; raw_left] (v 3) legR.
Local Definition raw_prefix := [v 13; raw_left; raw_right].
Local Definition raw_args := subs (params ++ source ++ firstn 3 full_target ++ raw_prefix).
Local Definition usual_left := usual_op 5 S 6 params source full_target raw_prefix (v 0).
Local Definition usual_right := usual_op 5 S 7 params source full_target raw_prefix (v 3).
Local Definition left_comparison := uo 5 S 6 params source full_target raw_prefix (v 0) legA.
Local Definition right_comparison := uo 5 S 7 params source full_target raw_prefix (v 3) legR.

Local Definition carry_comparison_context : list (Ty K) :=
  let H := ob 0 1 in
  let P := eqv H (v 2) (v 4) in let Q := eqv H (v 3) (v 5) in
  [star; star; H; H; H; H; arr H (v 2) (v 3); P; Q; P; Q; eqv P (v 7) (v 9); eqv Q (v 8) (v 10)].
Local Definition local_carried i j :=
  carry (v 0) (v 1) (v 4) (v 5) (v 2) (v 3)
    (sym_ cell (v 0) (v 1) (v 2) (v 4) (v i))
    (sym_ cell (v 0) (v 1) (v 3) (v 5) (v j)) (v 6).
Local Definition compare_carries :=
  FibData.under cell carry_comparison_context (arr (ob 0 1) (v 4) (v 5))
    (local_carried 7 8) (local_carried 9 10).

Local Definition compare_after_c F f x x' a b p :=
  let W := v 0 in let V := v 1 in let F0 := v 2 in let X := v 3 in
  let h0 := mp W V (v 4) in let t := mp V F0 (v 6) in
  let T := eqv (hom W F0) (v 5) (tm (cmp h0 t)) in
  let eq i := eqn W F0 (v 5) (tm (cmp h0 t)) (v i) in
  let move i := side F0 X (v 7) h0 (eq i) t in
  FibData.under cell
    [star; star; star; star; ob 0 1; ob 0 2; ob 1 2; ob 2 3;
      T; T; eqv T (v 8) (v 9)] (eq_ty (move 8)) (pf (move 8)) (pf (move 9))
    [v 5; v 9; F; v 1; v 13; x; x'; f; a; b; p].

Local Definition arrow_transport :=
  compare_carries [v 5; v 1; source_leg 6; source_leg 7;
    rhs (projectedA legA); rhs (projectedR legR); v 8;
    pf (projectedA usual_left); pf (projectedR usual_right);
    pf (projectedA legA); pf (projectedR legR);
    compare_after_c (v 0) (v 2) (v 6) (v 10) (pf usual_left) (v 14) left_comparison;
    compare_after_c (v 3) (v 4) (v 7) (v 11) (pf usual_right) (v 15) right_comparison].

Local Definition reconstructed_carried := reversed_arrow (projectedA usual_left) (projectedR usual_right).
Local Definition join_comparisons :=
  let Z := rhs (projectedA legA) in let Y := rhs (projectedR legR) in
  trans_ cell (v 5) (v 1) Z Y (subst_tm raw_arrow raw_args) reconstructed_carried target_arrow
    (subst_tm comma_raw_arrow_comparison raw_args)
    (trans_ cell (v 5) (v 1) Z Y reconstructed_carried source_arrow_carried target_arrow arrow_transport (v 16)).
Local Definition fuse := pf (fuse_ 5 S params source full_target (raw_prefix ++ [join_comparisons])).

Definition compatible_comma_cones_fusion := fuse.
Definition compatible_comma_cones_fusion_type :=
  eq_ty (fuse_ 5 S params source full_target (raw_prefix ++ [join_comparisons])).

Theorem compatible_comma_cones_fusion_ok :
  ok_tm K bare_kernel comma_compatibility_context compatible_comma_cones_fusion
    compatible_comma_cones_fusion_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions compatible_comma_cones_fusion_ok.

Section Projection.
Variable right_projection : bool.
Local Definition k := if right_projection then 7 else 6.
Local Definition F := if right_projection then v 3 else v 0.
Local Definition leg_path := if right_projection then legR else legA.
Local Definition usual_leg := if right_projection then usual_right else usual_left.
Local Definition leg_comparison := if right_projection then right_comparison else left_comparison.

Local Definition fused_projection := at_k 5 S params source full_target (raw_prefix ++ [join_comparisons]) k F.
Local Definition comma_projection_path i :=
  let W := nt source 0 in
  let U := Uo 5 S params in
  let right := mp U F (gn 5 S params k) in
  let into := mp (v 9) U (lft 5 S params full_target) in
  path cell (assoc cell h into right)
    [pre_ cell h (Equations.turn cell (lk 5 S params full_target k F));
     Equations.turn cell i; lk 5 S params source k F].
Local Definition fused_projection_raw :=
  subst_tm (fuse_at_g 5 S k F) (subs (params ++ source ++ full_target ++ raw_prefix ++ [join_comparisons])).
Local Definition fuse_projection_type := eqv (eq_ty fused_projection) (pf fused_projection) (pf (comma_projection_path leg_path)).
Local Definition projected_comparison :=
  let W := v 0 in let X := v 1 in
  let H := hom W X in
  let eq i j k := eqn W X (v i) (v j) (v k) in
  let D := [star; star; H; H; H; eqv H (v 3) (v 4); eqv H (v 3) (v 4);
    eqv (eqv H (v 3) (v 4)) (v 5) (v 6); eqv H (v 2) (v 4); H; eqv H (v 3) (v 9)] in
  let take k := path cell (eq 2 4 8) [Equations.turn cell (eq 3 4 k); eq 3 9 10] in
  let U := Uo 5 S params in
  let into := mp (v 9) U (lft 5 S params full_target) in
  let right := mp U F (gn 5 S params k) in
  let front := thn cell (assoc cell h into right)
    (pre_ cell h (Equations.turn cell (lk 5 S params full_target k F))) in
  let rear := lk 5 S params source k F in
  FibData.under cell D (eq_ty (take 5)) (pf (take 5)) (pf (take 6))
    [v 5; F; lhs front; lhs leg_path; rhs leg_path; pf usual_leg; pf leg_path; leg_comparison;
     pf front; rhs rear; pf rear].
Definition compatible_comma_cones_fusion_projection :=
  let H := ob 0 1 in let P := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; P; P; P; eqv P (v 4) (v 5); eqv P (v 5) (v 6)]
    P (v 4) (v 6) [v 5; F; lhs fused_projection; rhs fused_projection;
      pf fused_projection; pf (comma_projection_path usual_leg); pf (comma_projection_path leg_path);
      fused_projection_raw; projected_comparison].

End Projection.

Theorem compatible_comma_cones_fusion_projection_ok right_projection :
  ok_tm K bare_kernel comma_compatibility_context
    (compatible_comma_cones_fusion_projection right_projection)
    (fuse_projection_type right_projection).
Proof. destruct right_projection; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition compatible_comma_cones_fusion_right := compatible_comma_cones_fusion_projection true.
Definition compatible_comma_cones_fusion_right_ok := compatible_comma_cones_fusion_projection_ok true.
Print Assumptions compatible_comma_cones_fusion_projection_ok.
