From Stdlib Require Import NArith List.
From CaTT Require Import Syntax Typing Check Dag.
Open Scope N_scope.
Definition obj k := match k with 0 => 0 | _ => 2 * k - 1 end.
Definition va i : tm := var i. Definition ho a b : ty := arr star (va a) (va b).
Definition P2 : ctx := ext (ext (ext (ext (ext emp star) star) (ho 0 1)) star) (ho 1 3).
Definition comp2 x y f z g : tm := coh P2 (ho 0 3) (scons (scons (scons (scons (scons snil x) y) f) z) g).
Fixpoint G (n : nat) : ctx := match n with O => ext emp star | S m =>
  let k := N.of_nat n in ext (ext (G m) star) (ho (obj (k-1)) (obj k)) end.
Fixpoint lft (n : nat) : tm := match n with O => va 0 | S O => va 2 | S m => let k := N.of_nat n in
  comp2 (va 0) (va (obj (k-1))) (lft m) (va (obj k)) (va (2*k)) end.
Fixpoint rgt (f : nat) (k n : N) : tm := match f with O => va (2*n) | S f =>
  comp2 (va (obj (k-1))) (va (obj k)) (va (2*k)) (va (obj n)) (rgt f (k+1) n) end.
Fixpoint ids (m : nat) : sub := match m with O => snil | S m => scons (ids m) (va (N.of_nat m)) end.
Definition assocT n : ty := arr (ho 0 (obj (N.of_nat n))) (lft n) (rgt (n-1) 1 (N.of_nat n)).
Definition ok n := check none cattSide (G n) (coh (G n) (assocT n) (ids (1+2*n))) (assocT n).
Lemma a32 : ok 32 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma a128 : ok 128 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma n128 : ok 128 = true. Proof. native_cast_no_check (eq_refl true). Time Qed.
Goal ok 8 = true. Proof. Time reflexivity. Qed.
