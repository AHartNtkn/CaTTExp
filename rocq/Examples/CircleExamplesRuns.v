(* Examples of Core/CircleExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples.
Import ListNotations.
From CaTTExp Require Import Core.CircleExamples.
Local Notation v := (@var name).

Example circle_formed : ck none S1 star = true. Proof. vm_compute. reflexivity. Qed.
Example two_points : ck none (in_l n_st two point point (to_point two) (to_point two)) (hom point S1) = true /\ ck none (in_r n_st two point point (to_point two) (to_point two)) (hom point S1) = true.
Proof. vm_compute. split; reflexivity. Qed.
Example circle_ctx_ok : closed_ok circle_ctx = true. Proof. vm_compute. reflexivity. Qed.
(* The glued family is over S¹ *)
Example over_circle : ck circle_ctx (subst_tm (g_map (G t_eqv)) circle_args) (hom (subst_tm (g_total (G t_eqv)) circle_args) S1) = true.
Proof. vm_compute. reflexivity. Qed.
Example Z_accepted : closed_ok Z_sig = true /\ signature n_st Kernel.rule Kernel.bare_same Kernel.multimap true 1 Z_sig = true.
Proof. vm_compute. split; reflexivity. Qed.
