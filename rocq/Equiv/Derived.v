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

(* A chain x0 ≡ x1 ≡ … ≡ xk at type T, given each step (x_{i+1}, e_{i+1}). *)
Fixpoint chain_from (Gam : Ctx) (T : Ty) (x0 xi acc : Tm) (steps : list (Tm * Tm)) : Tm :=
  match steps with
  | [] => acc
  | (y, e) :: rest => chain_from Gam T x0 y (trans Gam T x0 xi y acc e) rest
  end.
Definition chain Gam T x0 x1 e1 steps := chain_from Gam T x0 x1 e1 steps.

(* 1 ; 1 ≡ 1, by the witness coh *)
Definition unit_unit (A : Ty) (a : Tm) : Tm :=
  let '(Sp, G, s) := sphere A in
  let n := len Sp in
  path (coh (extend Sp G)
            (arr (arr G (var n) (var n)) (comp G (var n) (var n) (var n) (unit G (var n)) (unit G (var n)))
                 (unit G (var n)))
            (sub_extend s a)) wcoh.

Section Inverse.
(* Inverse data from Inv(t) = (c, d), with s = s' = |sym c| (data_of_Inv). *)
Variable Gam : Ctx.
Variable A : Ty.
Variables a b t c d : Tm.
Let n := len Gam.

(* |sym refl_a| ≡ 1_a *)
Definition sym_refl_bar (x : Tm) : Tm :=
  let sr := ind_comp Gam A x (eqv A (var n) x) (id_sub Gam) (refl x) in
  trans Gam (arr A x x) (bar A x x (sym Gam A x x (refl x))) (bar A x x (refl x)) (unit A x)
    (ap Gam (eqv A x x) (arr A x x) (fun p => bar A x x p) (sym Gam A x x (refl x)) (refl x) sr)
    (bar_refl A x).

(* |sym refl| ; |refl| ≡ 1 and |refl| ; |sym refl| ≡ 1, at a *)
Definition base_l : Tm :=
  let s0 := bar A a a (sym Gam A a a (refl a)) in
  let r0 := bar A a a (refl a) in
  let u := unit A a in
  chain Gam (arr A a a) (comp A a a a s0 r0) (comp A a a a u r0)
    (ap Gam (arr A a a) (arr A a a) (fun v => comp A a a a v r0) s0 u (sym_refl_bar a))
    [(comp A a a a u u, ap Gam (arr A a a) (arr A a a) (fun v => comp A a a a u v) r0 u (bar_refl A a));
     (u, unit_unit A a)].
Definition base_r : Tm :=
  let s0 := bar A a a (sym Gam A a a (refl a)) in
  let r0 := bar A a a (refl a) in
  let u := unit A a in
  chain Gam (arr A a a) (comp A a a a r0 s0) (comp A a a a u s0)
    (ap Gam (arr A a a) (arr A a a) (fun v => comp A a a a v s0) r0 u (bar_refl A a))
    [(comp A a a a u u, ap Gam (arr A a a) (arr A a a) (fun v => comp A a a a u v) s0 u (sym_refl_bar a));
     (u, unit_unit A a)].

(* By ind on c : a ≡ b'' *)
Definition Ll : Tm :=
  ind Gam A a (eqv (arr A (var n) (var n))
                   (comp A (var n) a (var n) (bar A (var n) a (sym Gam A a (var n) (var (S n)))) (bar A a (var n) (var (S n))))
                   (unit A (var n)))
      (id_sub Gam) base_l b c.
Definition Lr : Tm :=
  ind Gam A a (eqv (arr A a a)
                   (comp A a (var n) a (bar A a (var n) (var (S n))) (bar A (var n) a (sym Gam A a (var n) (var (S n)))))
                   (unit A a))
      (id_sub Gam) base_r b c.

Definition inverse : Tm := bar A b a (sym Gam A a b c).
Definition dt : Tm := sym Gam (arr A a b) (bar A a b c) t d.   (* t ≡ |c| *)
Definition inv_l : Tm :=      (* inverse ; t ≡ 1_b *)
  trans Gam (arr A b b) (comp A b a b inverse t) (comp A b a b inverse (bar A a b c)) (unit A b)
    (ap Gam (arr A a b) (arr A b b) (fun v => comp A b a b inverse v) t (bar A a b c) dt) Ll.
Definition inv_r : Tm :=      (* t ; inverse ≡ 1_a *)
  trans Gam (arr A a a) (comp A a b a t inverse) (comp A a b a (bar A a b c) inverse) (unit A a)
    (ap Gam (arr A a b) (arr A a a) (fun v => comp A a b a v inverse) t (bar A a b c) dt) Lr.
Definition data_of_Inv : Wit := wdata inverse inverse inv_l inv_r.
End Inverse.
