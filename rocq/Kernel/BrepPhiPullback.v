From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Syntax GrayMarks Kernel.Names Kernel.Marks Kernel.Brep Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* Partially lax limits through marks on Θ, in the kernel: the pullback of a
   cospan Y → G ← T is ∀ over Θ = (Y, G, T, q : Y → G, g : T → G) with q and
   g marked inv, all of whose objects are parameters (q = 5, so θ may send
   them to any terms). Unmarked, the same ∀ is the lax limit. Evaluated
   checks: the build fails if any changes. *)
Local Notation K := kernel_name.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) := fold_left (@sub_extend K) ts sub_empty.
Definition obs x y : Ty K := arr star (var x) (var y).

Definition cospan := ctx [star; star; star; obs 0 1; obs 2 1].
Definition idc := id_sub_n K 5.
Definition square : marks := [(3, inv); (4, inv)].
Definition ixA tm : Data K := d_ctx cospan [] (d_ctx cospan tm (d_sub idc d_nil)).
Definition pb tm : Tm K := former (brep_phi (mk_phi g_all 0 5 0)) (ixA tm) idc.
Definition leg tm j : Tm K := former (brep_phi (mk_phi g_leg 0 5 j)) (ixA tm) idc.
Definition infer_at ms G t := infer_term 60 no_definitions ms G t.

Example pullback_formed : infer_at [] cospan (pb square) = Some star.
Proof. vm_compute. reflexivity. Qed.
(* the legs: π_Y, π_G, π_T, then π_q : π_G ⇒ π_Y ∗₀ q and π_g : π_G ⇒ π_T ∗₀ g *)
Definition typed ms G t := match infer_at ms G t with Some _ => true | None => false end.
Example legs_typed : forallb (fun j => typed [] cospan (leg square j)) (seq 0 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* the two squares of the universal cone are inv; unmarked they are not *)
Definition is_inv ms G t := jinv (judge_term no_definitions ms G t).
Example squares_inv :
  map (fun j => is_inv [] cospan (leg square j)) [3; 4] = [true; true] /\
  map (fun j => is_inv [] cospan (leg [] j)) [3; 4] = [false; false].
Proof. split; vm_compute; reflexivity. Qed.
(* Marks must be inv on entries of positive dimension *)
Example bad_marks : typed [] cospan (pb [(0, inv)]) = false /\ typed [] cospan (pb [(3, ps_mark)]) = false.
Proof. split; vm_compute; reflexivity. Qed.

(* Λ at a cone with apex W (level 5) and components 6–10: the parameter
   context is Cone(Θ; W). It needs the cone's squares inv. *)
Definition P := cone_ctx kernel_name_eqb [] cospan.
Definition ixLm ns tm : Data K :=
  d_ctx P ns (d_ctx cospan [] (d_ctx cospan tm (d_sub idc (d_sub idc (d_tm (var 5)
    (d_sub (subs [var 6; var 7; var 8; var 9; var 10]) d_nil)))))).
Definition lam ns tm : Tm K := former (brep_phi (mk_phi g_lam 11 5 0)) (ixLm ns tm) (id_sub_n K 11).
Definition sq_marks : marks := [(9, inv); (10, inv)].
Example lam_inv_cone : infer_at sq_marks P (lam sq_marks square) = Some (arr star (var 5) (pb square)).
Proof. vm_compute. reflexivity. Qed.
(* a lax cone does not factor through the pullback, but does through the lax limit *)
Example lam_lax_cone : typed [] P (lam [] square) = false /\ typed [] P (lam [] []) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* β at the pullback *)
Definition beta ns tm j : Tm K := former (brep_phi (mk_phi g_beta 11 5 j)) (d_sub sub_empty (ixLm ns tm)) (id_sub_n K 11).
Example beta_pullback : forallb (fun j => typed sq_marks P (beta sq_marks square j)) (seq 0 5) = true.
Proof. vm_compute. reflexivity. Qed.

(* Λ on cells into the pullback asks the cells over q and g to be inv. Over
   D0 = (cospan, W, f g : W → pb), the cells of cones are generic: D1 is D0
   followed by cell_ext's entries (the cells at 8–12), and P = D1, so that
   the rule's last premise checks a = (8, …, 12) against cell_ext over D1. *)
Definition D0 := extend (extend (extend cospan star) (arr star (var 5) (pb square))) (arr star (var 5) (pb square)).
Definition md := model D0 5 idc cospan.
Definition U := pb square.
Definition legs_md := upto 5 (fun t => leg_phi brep_phi cospan [] cospan square idc d_nil 5 t md) 5.
Definition args := lam_cell_args (sub_terms (compose K idc md)) (var 5) U (var 6) (var 7) legs_md.
Definition D1 := cell_ext kernel_name_eqb [] cospan [] args D0.
Definition lamcell (ns : marks) : Tm K := former (brep_phi (mk_phi g_lam_cell 13 5 5))
  (d_sub sub_empty (d_ctx D1 ns (d_ctx cospan [] (d_ctx cospan square (d_sub idc (d_sub idc (d_tm (var 5)
    (d_tm (var 6) (d_tm (var 7) (d_sub (subs [var 8; var 9; var 10; var 11; var 12]) d_nil))))))))))
  (id_sub_n K 13).
(* The cells must be inv where they are used (the marks are read at the
   arguments, so the ambient marks are what count). *)
Definition cell_marks : marks := [(11, inv); (12, inv)].
Example lam_cell_needs_inv :
  len D1 = 13 /\ typed cell_marks D1 (lamcell cell_marks) = true /\ typed [] D1 (lamcell []) = false.
Proof. split; [|split]; vm_compute; reflexivity. Qed.
