(* The grpd_1 datum on rocq/Core, over the real cotensor C₁C of
   Core/BrepPhiExamples.v (notes/grpd-items-under-equiv.md §2; port item N11
   of notes/port-scope.md). Evaluated checks.

   Two forms of the datum are telescopes over (C):
   - the sheet's (spec/kernel-summary.md §4): s : C₁C → C and one entry
     ε : s ∗₀ d ≡ 1_{C₁C}, with d := Λ(1, 1, λ) : C → C₁C;
   - Inv(u) for the universal cell u of C₁C: c : a ≡ b and w : |c| ≡ u,
     which is the groupoid entries (c_f, r_f) of
     notes/core-and-points-operations.md §2C at the generic arrow.
   rocq/Equiv/Grpd.v derives the second from the first (the step (a ⇒ b) of
   use_1) with the β-cells as stand-ins. Core now has the one coherence rule
   (Core/Contract.v), and |c| is its arrow coherence arrow_of. The derived
   terms are not ported here yet. What is here is that
   both telescopes are well formed over the real former, and that the ≡
   entries are checked: an arrow in their place is refused. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cones Core.BrepPhi Core.BrepPhiExamples.
Import ListNotations.

(* u : a ⇒ b, read off its inferred type *)
Definition u := leg1 2.
Definition u_ty : Ty name := match typed Cx u with Some T => T | None => star end.
Definition u_base : Ty name := match u_ty with arr A _ _ => A | _ => star end.
Definition u_src : Tm name := match u_ty with arr _ a _ => a | _ => var 0 end.
Definition u_tgt : Tm name := match u_ty with arr _ _ b => b | _ => var 0 end.
Example u_is_a_2_cell : option_map (@dim name) (typed Cx u) = Some 2.
Proof. vm_compute. reflexivity. Qed.

Definition id_C1 : Tm name := coh (ctx [star]) (obs 0 0) (subs [C1]).
Definition d := d1 c1.
(* s ∗₀ d : C₁C → C₁C, for s := var 1 *)
Definition sd : Tm name := whisker 0 0 (arr star C1 (var 0)) (var 1) (arr star (var 0) C1) d.

(* The sheet's datum: (C, s, ε) *)
Definition sheet_datum : Ctx name := ctx [star; arr star C1 (var 0); eqv (arr star C1 C1) sd id_C1].
Example sheet_datum_ok : accepts sheet_datum (var 2) (eqv (arr star C1 C1) sd id_C1) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: ε as an arrow in place of the ≡ entry, used where ≡ is asked *)
Definition sheet_arrow : Ctx name := ctx [star; arr star C1 (var 0); arr (arr star C1 C1) sd id_C1].
Example sheet_arrow_not_eqv : accepts sheet_arrow (var 2) (eqv (arr star C1 C1) sd id_C1) = false.
Proof. vm_compute. reflexivity. Qed.

(* Inv(u): (C, c : a ≡ b, w : |c| ≡ u) *)
Definition inv_u : Ctx name :=
  ctx [star; eqv u_base u_src u_tgt; eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u].
Example inv_u_ok :
  accepts inv_u (var 2) (eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: c with its ends exchanged, so that |c| is not parallel to u *)
Definition inv_u_swapped : Ctx name :=
  ctx [star; eqv u_base u_tgt u_src; eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u].
Example inv_u_swapped_refused :
  accepts inv_u_swapped (var 2) (eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u) = false.
Proof. vm_compute. reflexivity. Qed.
(* refused: an arrow where the entry c : a ≡ b is asked *)
Definition inv_u_arrow : Ctx name :=
  ctx [star; arr u_base u_src u_tgt; eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u].
Example inv_u_arrow_refused :
  accepts inv_u_arrow (var 2) (eqv (arr u_base u_src u_tgt) (arrow_of nc u_base u_src u_tgt (var 1)) u) = false.
Proof. vm_compute. reflexivity. Qed.

(* The checks are sound: both telescopes are well formed. *)
Lemma sheet_datum_wf : ok_ctx name kernel sheet_datum.
Proof. exact (fst (checks_sound name kernel 12 _ _ _ sheet_datum_ok)). Qed.
Lemma inv_u_wf : ok_ctx name kernel inv_u.
Proof. exact (fst (checks_sound name kernel 12 _ _ _ inv_u_ok)). Qed.
