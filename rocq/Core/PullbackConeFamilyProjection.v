(* The comparison between compatible pullback cones computes at the
   family projection as well as at the test projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations
  Core.GroupoidFibrations Core.PointMorphisms.
From CaTTExp Require Core.CoverPoints Core.PullLifts Core.PullLiftLoops Core.PullbackCones.
Import ListNotations.
Module Cones := PullbackCones.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation h := Cones.h.
Local Abbreviation G := Cones.compatible_pullback_cones_context.
Local Definition p := mp Cones.P (v 0) (p_up st (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Definition lk1 := lk 5 PullLifts.PS Cones.span Cones.first_cone 6 (v 0).
Local Definition lk2 := lk 5 PullLifts.PS Cones.span Cones.second_cone 6 (v 0).
Local Definition beta := Cones.alpha.
Local Definition l2 := Cones.e2.
Local Definition fused_at_family :=
  subst_tm PullLifts.PAt (subs (map v (seq 0 16) ++ [PullLiftLoops.FKK])).
Local Definition projected := post_ cell
  (thn cell (turn cell Cones.fused_lifts) (one_l cell Cones.right_map)) p.
Local Definition computed := path cell (turn cell lk1) [beta; lk2].

Definition compatible_pullback_cones_at_family :=
  CoverPoints.calc
    [(0, true, lk1); (0, true, beta); (2, true, lk2);
     (2, false, one_l cell l2); (3, false, one_l cell (cmp Cones.right_map p));
     (5, false, assoc cell h Cones.right_map p)]
    [(0, 4, Cones.ua, (fun g _ => thn cell (g 1) (turn cell (g 3))), refl_ cell (eq_ty Cones.ua) (pf Cones.ua));
     (5, 4, pre_ cell h (turn cell lk2), (fun g _ => path cell (g 4) [turn cell (g 2); turn cell (g 3)]),
        Cones.precompose_by_unit (turn cell lk2));
     (6, 1, post_ cell Cones.fused_lifts p, (fun g s => path cell (g 5) [s 1; turn cell (s 0); g 0]),
        subst_tm fused_at_family Cones.fuse_arguments);
     (6, 3, post_ cell (one_l cell Cones.right_map) p, (fun g _ => thn cell (g 5) (g 4)), Cones.post_unit Cones.right_map p);
     (1, 3, projected, (fun _ s => thn cell (turn cell (s 2)) (s 3)),
        Cones.post_inverse_then Cones.fused_lifts (one_l cell Cones.right_map) p)]
    (fun _ s => s 4) (fun g _ => path cell (turn cell (g 0)) [g 1; g 2]).
Definition compatible_pullback_cones_at_family_type :=
  eqv (eq_ty projected) (pf projected) (pf computed).
Theorem compatible_pullback_cones_at_family_ok :
  ok_tm K bare_kernel G compatible_pullback_cones_at_family compatible_pullback_cones_at_family_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions compatible_pullback_cones_at_family_ok.
