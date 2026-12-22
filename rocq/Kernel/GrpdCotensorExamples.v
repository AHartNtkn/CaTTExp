From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Brep Kernel.Cones Kernel.BrepPhi Kernel.BrepPhiExamples.
Import ListNotations.

(* grpd_1 as its cotensor datum (notes/grpd-k-cotensor.md §1, §2 and §9),
   in the kernel with BREP at a general Φ.

   Over an object C (the context Cx = (C)):
     C₁C := [I, C], the limit of the arrow diagram id_C : C → C (q = 1);
     r, t : C₁C → C its two end legs and u : r ⇒ t its universal cell;
     d := Λ(id, id, λ) : C → C₁C, the degenerate cell, from the cone
          (id_C, id_C, λ : id ⇒ id ∗₀ id);
     ζ := β₀ : d ∗₀ r ⇒ id_C, inv.
   The datum is a telescope over C: s : C₁C → C and ε : s ∗₀ d ⇒ id_{C₁C}
   with ε marked inv. Lemma R (s ≅ r) rests on two cells, checked here
   to be typed at their stated types and inv:
     (s ∗₀ d) ∗₀ r ⇒ id ∗₀ r      (ε whiskered by r)
     s ∗₀ (d ∗₀ r) ⇒ s ∗₀ id      (s whiskered by ζ).
   They are NOT composed here into a cell s ≅ r; that composite also needs
   the associator, the two unitors and an inverse of the first leg.

   What is NOT here: the mark clause itself. The kernel's [grpd 1] is still
   a primitive mark (Kernel/Marks.v); concluding it from the datum, and the
   use rule (Lemma U: the datum makes u inv), are kernel changes still to
   come (ledger S90). Levels k ≥ 2 need Λ on cells above dimension 1. *)

Definition judge ms G t := kernel_judge names kit (here ms G) G t.
Definition ty ms G t := match infer ms G t with Some _ => true | None => false end.

Definition Cx := ctx [star].
Definition idx : Tm name := coh (ctx [star]) (obs 0 0) (subs [var 0]).
Definition θ1 := subs [var 0; var 0; idx].
Definition C1 := all_ Cx arrowΘ θ1 1 (subs [var 0]).
Definition r1 := leg_ Cx arrowΘ θ1 1 0 (subs [var 0]).
Definition t1 := leg_ Cx arrowΘ θ1 1 1 (subs [var 0]).
Definition u1 := leg_ Cx arrowΘ θ1 1 2 (subs [var 0]).
Definition idid : Tm name := wh 0 0 (obs 0 0) idx (obs 0 0) idx.
Definition lunit : Tm name := coh (ctx [star]) (arr (obs 0 0) idx idid) (subs [var 0]).
Definition dc := subs [idx; idx; lunit].
Definition d1 := lam_ Cx Cx arrowΘ θ1 1 (subs [var 0]) (var 0) dc (id_sub_n name 1).
Definition ζ1 := beta_ Cx Cx arrowΘ θ1 1 (subs [var 0]) (var 0) dc 0.

Example cotensor_formed : checks [] Cx C1 star = true.
Proof. vm_compute. reflexivity. Qed.
Example ends_typed :
  (checks [] Cx r1 (arr star C1 (var 0)), checks [] Cx t1 (arr star C1 (var 0))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example universal_cell_typed :
  checks [] Cx u1 (arr (arr star C1 (var 0)) t1 (wh 0 0 (arr star C1 (var 0)) r1 (obs 0 0) idx)) = true.
Proof. vm_compute. reflexivity. Qed.
Example degenerate_typed : checks [] Cx d1 (arr star (var 0) C1) = true.
Proof. vm_compute. reflexivity. Qed.
Example zeta_typed :
  checks [] Cx ζ1 (arr (obs 0 0) (wh 0 0 (arr star (var 0) C1) d1 (arr star C1 (var 0)) r1) idx) = true.
Proof. vm_compute. reflexivity. Qed.
(* ζ is inv (β is), while u is not inv over a bare C: that is what the datum adds *)
Example zeta_inv_u_not : (jinv (judge [] Cx ζ1), jinv (judge [] Cx u1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.

(* the datum telescope D = (C, s : C₁C → C, ε : s ∗₀ d ⇒ id), ε inv *)
Definition idC1 : Tm name := coh (ctx [star]) (obs 0 0) (subs [C1]).
Definition sd : Tm name := wh 0 0 (arr star C1 (var 0)) (var 1) (arr star (var 0) C1) d1.
Definition D := ctx [star; arr star C1 (var 0); arr (arr star C1 C1) sd idC1].
Definition datum : marks := [(2, inv)].
Example datum_typed : ty datum D (var 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example datum_mark_read : (jinv (judge datum D (var 2)), jinv (judge [] D (var 2))) = (true, false).
Proof. vm_compute. reflexivity. Qed.

(* the two cells behind Lemma R, at their stated types *)
Definition rwh_ctx := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); star; obs 1 5].
Definition rwh_ty : Ty name :=
  arr (obs 0 5) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) (var 6)) (wh 0 0 (obs 0 1) (var 3) (obs 1 5) (var 6)).
Definition εr : Tm name := coh rwh_ctx rwh_ty (subs [C1; C1; sd; idC1; var 2; var 0; r1]).
Definition sζ : Tm name := wh 0 1 (arr star C1 (var 0)) (var 1) (tyof Cx ζ1) ζ1.
Example lemma_R_span :
  (checks datum D εr (arr (arr star C1 (var 0)) (wh 0 0 (arr star C1 C1) sd (arr star C1 (var 0)) r1)
                                               (wh 0 0 (arr star C1 C1) idC1 (arr star C1 (var 0)) r1)),
   checks datum D sζ (arr (arr star C1 (var 0))
     (wh 0 0 (arr star C1 (var 0)) (var 1) (obs 0 0) (wh 0 0 (arr star (var 0) C1) d1 (arr star C1 (var 0)) r1))
     (wh 0 0 (arr star C1 (var 0)) (var 1) (obs 0 0) idx)),
   jinv (judge datum D εr), jinv (judge datum D sζ)) = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
(* control: without the mark on ε, its whisker by r is not inv *)
Example lemma_R_needs_mark : jinv (judge [] D εr) = false.
Proof. vm_compute. reflexivity. Qed.
