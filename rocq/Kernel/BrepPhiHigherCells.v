From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax Kernel.Names Kernel.Brep Kernel.BrepPhi Kernel.BrepPhiHigher.
Import ListNotations.
Local Notation K := kernel_name.

(* Slow (about ten minutes): run by slow-checks.sh, not part of _RocqProject. *)
(* Λ on cells at the 2-cell diagram: from a cell of cones f ; π ⇛ g ; π, a
   cell f ⇒ g. The cells of cones are generic: D1 is D0 = (Θ, W, f g : W → U)
   followed by the entries of cell_ext (cells at 8–12; the one at α is a
   4-cell, its ends built with the correction q_α at L = f and at L = g), and
   the parameter context is D1 itself. *)
Definition D0 := extend (extend (extend cellΘ star) (arr star (var 5) lim)) (arr star (var 5) lim).
Definition md := Brep.model D0 5 idΘ cellΘ.
Definition legs_md := upto 5 (fun t => leg_phi brep_phi cellΘ [] cellΘ [] idΘ d_nil 5 t md) 5.
Definition cargs := lam_cell_args (sub_terms (compose K idΘ md)) (var 5) lim (var 6) (var 7) legs_md.
Definition D1 := cell_ext kernel_name_eqb [] cellΘ [fst qα] cargs D0.
Definition lamcell_with (qs : Sub K) (cells : list (Tm K)) : Tm K := former (brep_phi (mk_phi g_lam_cell 13 5 5))
  (d_sub qs (d_ctx D1 [] (d_ctx cellΘ [] (d_ctx cellΘ [] (d_sub idΘ (d_sub idΘ (d_tm (var 5)
    (d_tm (var 6) (d_tm (var 7) (d_sub (subs cells) d_nil))))))))))
  (id_sub_n K 13).
Definition cells : list (Tm K) := [var 8; var 9; var 10; var 11; var 12].
Example lam_cell_higher :
  len D1 = 13 /\ infer_at D1 (lamcell_with (subs [fst qα]) cells) = Some (arr (arr star (var 5) lim) (var 6) (var 7)).
Proof. split; vm_compute; reflexivity. Qed.
(* refused without the correction, and with two cells swapped *)
Example lam_cell_higher_refused :
  (match infer_at D1 (lamcell_with sub_empty cells) with Some _ => true | None => false end,
   match infer_at D1 (lamcell_with (subs [fst qα]) [var 8; var 9; var 11; var 10; var 12]) with Some _ => true | None => false end)
  = (false, false).
Proof. vm_compute. reflexivity. Qed.
