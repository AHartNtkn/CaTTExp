(* Cotensors with globes as last structures (Core/Structures.v): the objects
   C₁C of arrows and C₂C of 2-cells of an object C, the object of invertible
   arrows, and the degenerate maps d : C → C₁C and d₂ : C₁C → C₂C as lifts.
   These are the limits that the removed Core/BrepPhiExamples.v built as
   cones with fillers; here no cone has a composite boundary, so no correction data is
   needed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.StructuresExamples.
Import ListNotations.

Definition Cx := ctx [star].
(* (C; X; s, t : X → C; u : s ⇒ t) *)
Definition E1 := ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3)].
Definition C1 := hd s_form false 1 1 E1 (ids 1).
Definition src := hd s_gen false 1 2 E1 (ids 1).
Definition tgt := hd s_gen false 1 3 E1 (ids 1).
Definition ucell := hd s_gen false 1 4 E1 (ids 1).
Example C1_formed : checks Cx C1 star = true.
Proof. vm_compute. reflexivity. Qed.
Example C1_ends : (checks Cx src (arr star C1 (var 0)), checks Cx tgt (arr star C1 (var 0))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example C1_cell : checks Cx ucell (arr (arr star C1 (var 0)) src tgt) = true.
Proof. vm_compute. reflexivity. Qed.
Definition typed G t := infer name T (check_premises name T 60) G t.
Definition is_eqv (o : option (Ty name)) := match o with Some (eqv _ _ _) => true | _ => false end.

(* d : C → C₁C, the lift at (C; C; 1, 1; 1_1), and its cells *)
Definition deg := subs [var 0; var 0; one (var 0); one (var 0); unit_ (ar 0 0) (one (var 0))].
Definition d := hd s_lift false 1 1 E1 deg.
Example d_typed : checks Cx d (arr star (var 0) C1) = true.
Proof. vm_compute. reflexivity. Qed.
(* ζ : 1 ≡ d ; s, and 1 ≡ d ; t *)
Example d_ends : (checks Cx (subst_tm (usual false 1 2 (sig E1)) deg) (eqv (ar 0 0) (one (var 0)) (comp (var 0) C1 d (var 0) src)),
                  checks Cx (subst_tm (usual false 1 3 (sig E1)) deg) (eqv (ar 0 0) (one (var 0)) (comp (var 0) C1 d (var 0) tgt))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example d_cell : is_eqv (typed Cx (hd s_lift_cell false 1 4 E1 deg)) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: a lift at data that is not a structure (u of the wrong type) *)
Example d_refused : typed Cx (hd s_lift false 1 1 E1 (subs [var 0; var 0; one (var 0); one (var 0); one (var 0)])) = None.
Proof. vm_compute. reflexivity. Qed.

(* The object of invertible arrows: u : s ≡ t *)
Definition E1i := ctx [star; star; ar 1 0; ar 1 0; eqv (ar 1 0) (var 2) (var 3)].
Definition C1i := hd s_form false 1 1 E1i (ids 1).
Example C1i_cell : checks Cx (hd s_gen false 1 4 E1i (ids 1))
  (eqv (arr star C1i (var 0)) (hd s_gen false 1 2 E1i (ids 1)) (hd s_gen false 1 3 E1i (ids 1))) = true.
Proof. vm_compute. reflexivity. Qed.

(* C₂C: (C; X; s, t : X → C; u, v : s ⇒ t; α : u ⇛ v) *)
Definition E2 := ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3); arr (ar 1 0) (var 2) (var 3);
  arr (arr (ar 1 0) (var 2) (var 3)) (var 4) (var 5)].
Definition C2 := hd s_form false 1 1 E2 (ids 1).
Example C2_formed : checks Cx C2 star = true.
Proof. vm_compute. reflexivity. Qed.
Example C2_cell : checks Cx (hd s_gen false 1 6 E2 (ids 1))
  (arr (arr (arr star C2 (var 0)) (hd s_gen false 1 2 E2 (ids 1)) (hd s_gen false 1 3 E2 (ids 1)))
     (hd s_gen false 1 4 E2 (ids 1)) (hd s_gen false 1 5 E2 (ids 1))) = true.
Proof. vm_compute. reflexivity. Qed.
(* d₂ : C₁C → C₂C, the lift at (C; C₁C; s, t; u, u; 1_u) *)
Definition deg2 := subs [var 0; C1; src; tgt; ucell; ucell; unit_ (arr (arr star C1 (var 0)) src tgt) ucell].
Definition d2 := hd s_lift false 1 1 E2 deg2.
Example d2_typed : checks Cx d2 (arr star C1 C2) = true.
Proof. vm_compute. reflexivity. Qed.
Example d2_cells : map (fun i => is_eqv (typed Cx (hd s_lift_cell false 1 i E2 deg2))) [2; 3; 4; 5; 6] = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* (unit): the lift at the universal structure of C₁C is the identity *)
Example C1_unit : checks Cx (hd s_unit false 1 1 E1 (ids 1))
  (eqv (arr star C1 C1) (hd s_lift false 1 1 E1 (subs [var 0; C1; src; tgt; ucell])) (one C1)) = true.
Proof. vm_compute. reflexivity. Qed.
