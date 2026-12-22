From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Syntax TypingWith GrayMarks Kernel.Names Kernel.Marks Naturality.Glue Naturality.Cylinder
  Naturality.Lid Naturality.LidTwo Naturality.TopFiller Naturality.TopFillerTest.
Import ListNotations.

(* Not in _RocqProject, because it takes more than two minutes. To run it after a build:
     rocq compile -Q . CaTTExp Naturality/PsiSteps.v
   Each of the 39 steps of LidTwo.psi acts on a 3-cell between two 2-cells H.
   The checker accepts the action with type exactly cyl_ty, and it is inv.
   The steps are taken one at a time: the action of their composite has not been
   checked. Context: x y u z b d H, with u : x → y inv, b d : y → z and
   H : u ; b ⇛ u ; d. *)
Definition pu : cell := (var 2, arr star (var 0) (var 1)).
Definition pb : cell := (var 4, arr star (var 1) (var 3)).
Definition pd : cell := (var 5, arr star (var 1) (var 3)).
Definition pH : cell := (var 6, arr (snd (cc 0 pu pb)) (fst (cc 0 pu pb)) (fst (cc 0 pu pd))).
Definition steps_ctx : Ctx kernel_name :=
  extend (extend (extend (extend (extend (extend (extend empty star) star) (snd pu)) star) (snd pb)) (snd pd)) (snd pH).
Definition acts (c : cell) : bool :=
  let Y := sel_of 7 [6] in
  let G := cyl_ctx Kf steps_ctx Y in
  let r := cyl Kf (gen Y) (fst c) in
  accepts [(2, inv)] G (r, cyl_ty Kf (gen Y) (fst c) (snd c)) && jinv (judge_term no_definitions [(2, inv)] G r).
Example psi_steps : let steps := snd (psi pu pb pd pH) in (length steps, forallb acts steps) = (39, true).
Proof. vm_compute. reflexivity. Qed.
