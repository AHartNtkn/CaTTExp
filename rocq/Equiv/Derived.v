(* Derived operations on ≡ in the kernel without marks, from (refl), (ind),
   comp and (path) alone (notes/kernel-without-marks.md §3), checked by the
   sound checker of Equiv/Rules.v in generic contexts. By Equiv/Subst.v every
   instance by substitution is derivable too.

   Each helper takes the ambient context Γ and uses (ind) with Θ := Γ and
   σ := the identity, so the motive may mention every variable of Γ. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules Equiv.Catt.
Import ListNotations.

Section Helpers.
Variable Gam : Ctx.
Let n := len Gam.
Let id := id_sub Gam.

(* f x ≡ f y from e : x ≡_H y, for a term f with one hole *)
Definition ap (H T : Ty) (f : Tm -> Tm) (x y e : Tm) : Tm :=
  ind Gam H x (eqv T (f x) (f (var n))) id (refl (f x)) y e.
(* q : b ≡ z, p : a ≡ b ⟹ a ≡ z, by ind on q *)
Definition trans (A : Ty) (a b z p q : Tm) : Tm :=
  ind Gam A b (eqv A a (var n)) id p z q.
(* p : a ≡ b ⟹ b ≡ a *)
Definition sym (A : Ty) (a b p : Tm) : Tm :=
  ind Gam A a (eqv A (var n) a) id (refl a) b p.
(* trans at refl is the identity: comp *)
Definition trans_refl (A : Ty) (a b p : Tm) : Tm := ind_comp Gam A b (eqv A a (var n)) id p.
End Helpers.

(* |refl a| ≡ 1_a: the computation cell of the ind that defines |·| *)
Definition bar_refl (A : Ty) (a : Tm) : Tm :=
  let '(Sp, G, s) := sphere A in
  let n := len Sp in
  ind_comp (extend Sp G) G (var n) (arr G (var n) (var (S n))) (sub_extend s a) (unit A a).

(* The unit law t ≡ t ; 1_b for t : a → b, by the witness coh: the
   coherence t → t ; 1_b over the disk is in the coherence case. *)
Definition runit_coh (A : Ty) (a b t : Tm) : Tm :=
  let '(Sp, G, s) := sphere A in
  let n := len Sp in
  let D := extend (extend (extend Sp G) G) (arr G (var n) (var (S n))) in
  let ty := arr (arr G (var n) (var (S n))) (var (S (S n)))
                (comp G (var n) (var (S n)) (var (S n)) (var (S (S n))) (unit G (var (S n)))) in
  coh D ty (sub_extend (sub_extend (sub_extend s a) b) t).
Definition runit (A : Ty) (a b t : Tm) : Tm := path (runit_coh A a b t) wcoh.

Section Comp.
(* Inv of a composite (OP-inv), from Inv(t) = (c, d) and Inv(w) = (c', d'):
   the cell is trans c c', and |trans c c'| ≡ t ; w is built in steps. *)
Variable Gam : Ctx.
Variable A : Ty.
Variables a b z t w c d c' d' : Tm.
Let n := len Gam.
Let arrAaz := arr A a z.
Let bc := bar A a b c.

(* Lemma L by ind on c'' : b ≡ z'' with motive |trans c c''| ≡ |c| ; |c''| *)
Definition L_motive : Ty :=
  eqv (arr A a (var n)) (bar A a (var n) (trans Gam A a b (var n) c (var (S n))))
      (comp A a b (var n) bc (bar A b (var n) (var (S n)))).
(* the base at refl: |trans c refl| ≡ |c| ≡ |c| ; 1_b ≡ |c| ; |refl b| *)
Definition L_base : Tm :=
  let ab := arr A a b in
  let s1 := ap Gam (eqv A a b) ab (fun p => bar A a b p) (trans Gam A a b b c (refl b)) c
                (trans_refl Gam A a b c) in
  let s2 := runit A a b bc in
  let s3 := ap Gam (arr A b b) ab (fun u => comp A a b b bc u) (unit A b) (bar A b b (refl b))
                (sym Gam (arr A b b) (bar A b b (refl b)) (unit A b) (bar_refl A b)) in
  trans Gam ab (bar A a b (trans Gam A a b b c (refl b))) (comp A a b b bc (unit A b))
        (comp A a b b bc (bar A b b (refl b)))
        (trans Gam ab (bar A a b (trans Gam A a b b c (refl b))) bc (comp A a b b bc (unit A b)) s1 s2)
        s3.
Definition L : Tm := ind Gam A b L_motive (id_sub Gam) L_base z c'.

(* |c| ; |c'| ≡ t ; |c'| ≡ t ; w *)
Definition R : Tm :=
  let r1 := ap Gam (arr A a b) arrAaz (fun u => comp A a b z u (bar A b z c')) bc t d in
  let r2 := ap Gam (arr A b z) arrAaz (fun u => comp A a b z t u) (bar A b z c') w d' in
  trans Gam arrAaz (comp A a b z bc (bar A b z c')) (comp A a b z t (bar A b z c')) (comp A a b z t w) r1 r2.

Definition Inv_comp_cell : Tm := trans Gam A a b z c c'.
Definition Inv_comp_data : Tm :=
  trans Gam arrAaz (bar A a z Inv_comp_cell) (comp A a b z bc (bar A b z c')) (comp A a b z t w) L R.
End Comp.
