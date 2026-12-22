From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax GrayMarks.
From CaTTExp.Design Require Import HeadKernel.
Import ListNotations.
Import GrayMarks (jinv).
Definition ctx := fold_left extend.
Definition ident x := coh (extend empty star) (obs 0 0) (subs [x] nil_sub).

(* ℕ with its zero out of a parameter A *)
Definition nat_sig := ctx [star; star; obs 0 1; obs 1 1] empty.
Definition N a := forall_at nat_sig [] 1 1 (subs [a] nil_sub).
Definition ga := ctx [star] empty.
Example nat_formed : checks [] ga (N (var 0)) star = true.
Proof. vm_compute. reflexivity. Qed.

Definition lam_ix P ns E ms v W c := ictx P ns (ictx E ms (isub v (itm W (itm c inil)))).
Definition cell_ix P ns E ms v W f g al :=
  ictx P ns (ictx E ms (isub v (itm W (itm f (itm g (itm al inil)))))).
Definition zero a := app (lam 1 1 1) (lam_ix ga [] nat_sig [] (id_sub 1) (var 0) (var 2)) (subs [a] nil_sub).
Example zero_typed : checks [] ga (zero (var 0)) (arr star (var 0) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition succ_body := (* rec ; s *)
  comp (N (var 0)) (var 1) (leg_at nat_sig [] 1 1 (id_sub 4)) (var 1) (var 3).
Definition succ a := app (lam 1 1 1)
  (lam_ix ga [] nat_sig [] (id_sub 1) (N (var 0)) succ_body) (subs [a] nil_sub).
Example succ_typed : checks [] ga (succ (var 0)) (arr star (N (var 0)) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example zero_is_not_succ : checks [] ga (zero (var 0)) (arr star (N (var 0)) (N (var 0))) = false.
Proof. vm_compute. reflexivity. Qed.
Example reversed_target_rejected :     (* an operation out of the sort into A *)
  checks [] ga (forall_at (ctx [star; star; obs 1 0] empty) [] 1 1 (id_sub 1)) star = false.
Proof. vm_compute. reflexivity. Qed.

(* The composite that the earlier closed system rejected
   (CaTTExp.Binder.LiftNestedExamples): β and an inverse β whose bodies
   mention the same nested ∀, one over (A, X), one over (A, W, X). *)
Definition u_sig := ctx [star; star; obs 0 1] empty.
Definition U x := forall_at u_sig [] 1 1 (subs [x] nil_sub).
Definition s_sig := u_sig.
Definition S0 a := U a.
Definition t_sig := ctx [star; star; star; obs 0 2] empty.
Definition into_u a x m :=             (* Λ(m ; y) : a -> U x *)
  app (lam 3 1 1) (lam_ix (ctx [star; star; obs 0 1] empty) [] u_sig []
    (subs [var 1] nil_sub) (var 0)
    (comp (var 0) (var 1) (var 2) (var 3) (var 4))) (subs [a; x; m] nil_sub).
Definition through_u a x m :=
  comp a (U x) (into_u a x m) x (leg_at u_sig [] 1 1 (subs [x; x; ident x] nil_sub)).
Definition c1 := through_u (var 0) (var 1) (var 2).
Definition c2 := through_u (var 0) (var 2) (var 3).
Definition lift1 a := app (lam 1 1 1) (lam_ix ga [] s_sig [] (id_sub 1) (var 0) c1) (subs [a] nil_sub).
Definition T0 a := forall_at t_sig [] 1 2 (subs [a] nil_sub).
Definition lift2 a := app (lam 1 1 2) (lam_ix ga [] t_sig [] (id_sub 1) (var 0) c2) (subs [a] nil_sub).
Definition a0 := var 0.
Definition model1 := subs [a0; S0 a0; lift1 a0] nil_sub.
Definition model2 := subs [a0; S0 a0; S0 a0; lift1 a0] nil_sub.
Definition beta1 := app (beta 1 1 1) (lam_ix ga [] s_sig [] (id_sub 1) (var 0) c1) model1.
Definition beta2 := app (beta 1 1 2) (lam_ix ga [] t_sig [] (id_sub 1) (var 0) c2) model2.
Definition from1 := comp a0 (S0 a0) (lift1 a0) (S0 a0) (leg_at s_sig [] 1 1 model1).
Definition from2 := comp a0 (T0 a0) (lift2 a0) (S0 a0) (leg_at t_sig [] 1 2 model2).
Definition middle := through_u a0 (S0 a0) (lift1 a0).
Example bodies_meet : tm_sub c1 model1 = tm_sub c2 model2.
Proof. vm_compute. reflexivity. Qed.
Definition inverse2 := app (des_left_inverse 1) inil
  (subs [a0; S0 a0; from2; middle; beta2] nil_sub).
Definition vert_ctx := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  obs 0 1; arr (obs 0 1) (var 3) (var 5)] empty.
Definition vert a b f g al h be := coh vert_ctx (arr (obs 0 1) (var 2) (var 5))
  (subs [a; b; f; g; al; h; be] nil_sub).
Definition composite := vert a0 (S0 a0) from1 middle beta1 from2 inverse2.
Example composite_accepted :
  checks [] ga composite (arr (arr star a0 (S0 a0)) from1 from2) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_inv : jinv (judge 60 [] composite) = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_end_rejected :
  checks [] ga composite (arr (arr star a0 (S0 a0)) from2 from1) = false.
Proof. vm_compute. reflexivity. Qed.

(* η is Λ on cells at β, and it is inv because β is *)
Definition pf := ctx [star; star; arr star (var 1) (U (var 0))] empty.
Definition gen := model pf 1 (id_sub 1) u_sig.
Definition restricted := comp (var 1) (U (var 0)) (var 2) (var 3) (leg_at u_sig [] 1 1 gen).
Definition recover_ix := lam_ix pf [] u_sig [] (id_sub 1) (var 1) restricted.
Definition recover := app (lam 3 1 1) recover_ix (id_sub 3).
Definition eta := app (lam_cell 3 1 1)
  (cell_ix pf [] u_sig [] (id_sub 1) (var 1) recover (var 2) (app (beta 3 1 1) recover_ix (id_sub 5))) (id_sub 3).
Example eta_typed : checks [] pf eta (arr (arr star (var 1) (U (var 0))) recover (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example eta_inv : jinv (judge 60 [] eta) = true.
Proof. vm_compute. reflexivity. Qed.

(* A lift takes its mark from the arguments of the occurrence: the index
   declares nothing, and the same term is inv exactly when its cell is. *)
Definition pc := ctx [star; star; arr star (var 1) (U (var 0)); arr star (var 1) (U (var 0));
  arr (arr star (var 1) (U (var 0))) (var 2) (var 3)] empty.
Definition gen5 := model pc 1 (id_sub 1) u_sig.
Definition lifted := app (lam_cell 5 1 1)
  (cell_ix pc [] u_sig [] (id_sub 1) (var 1) (var 2) (var 3)
    (whisker (var 1) (U (var 0)) (var 2) (var 3) (var 4) (var 5) (leg_at u_sig [] 1 1 gen5))) (id_sub 5).
Example lifted_typed :
  checks [] pc lifted (arr (arr star (var 1) (U (var 0))) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lifted_not_inv : jinv (judge 60 [] lifted) = false.
Proof. vm_compute. reflexivity. Qed.
Example lifted_inv : jinv (judge 60 [(4, inv)] lifted) = true.
Proof. vm_compute. reflexivity. Qed.

(* Substituting B := A in a declaration over (A, B) needs no comparison cell
   while both uses keep the declaration. A second declaration over (A) is a
   different object. *)
Definition two_sig := ctx [star; star; star; obs 0 2; obs 1 2] empty.
Definition one_sig := ctx [star; star; obs 0 1; obs 0 1] empty.
Definition two a b := forall_at two_sig [] 2 2 (subs [a; b] nil_sub).
Example same_declaration : tm_sub (two (var 0) (var 1)) (subs [a0; a0] nil_sub) = two a0 a0.
Proof. reflexivity. Qed.
Example other_declaration : tm_eqb (two a0 a0) (forall_at one_sig [] 1 1 (id_sub 1)) = false.
Proof. reflexivity. Qed.
