(* Factorisations through f (spec/kernel-summary.md §7; notes/fib-by-a-cocartesian-arrow.md §3).

   Let (α, o, ℓ, c) lie over φ : g ; p → f. In the last structure R(ℓ) of Core/FibData.v the
   factorisation k starts at α ; p. In
     Q : t : W → T,  e : W → E,  m : t ; g → e,  k : t ; f → e ; p,  r : m ▹ p ≡ (t ◃ φ) ; k
   it starts at f, which is what one has in practice. [move] : R(ℓ) → Q takes k to |t ◃ o|⁻¹ ; k
   and r along c, and [move_back] : Q → R(ℓ) takes k to |t ◃ o| ; k and r back along c.

   The earlier form of Fib(X) asked for an inverse of a map P : L → Q ([P_map]), with parts
     ((t ◃ ℓ) ; w,  |t ◃ o|⁻¹ ; (w ▹ p),  the cell from c).
   At a point w of L, the formulas of [move] take the parts k and r of χ(ℓ) to those of P, as
   terms ([move_chi_k], [move_chi_r]).

   Checked in the kernel's table: Q is a last structure, and [move], [move_back] and P have
   their types over the entries E, p, α, o, ℓ, c of the generic family. That the two
   composites of [move] and [move_back] are identities, and the cell χ(ℓ) ; move ≡ P between
   the maps themselves, are in Core/CocartesianEquiv.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.

Section Data.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K). Local Notation v := (@var K).
Local Notation under := (FibData.under cell). Local Notation Lo := (FibData.Lo st). Local Notation out_head := (FibData.out_head st).
Local Notation Ro := (FibData.Ro st). Local Notation cocart_head := (FibData.cocart_head st). Local Notation chi_r := (FibData.chi_r cell).
(* x ≡ y and y ≡ z give x ≡ z, for x, y, z : f → g *)
Definition trans_ (a b f g x y z q r : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (var 4) (var 5); cl 0 1 2 3; eqv (cl 0 1 2 3) (var 5) (var 7)]
    (cl 0 1 2 3) (var 4) (var 7) [a; b; f; g; x; y; q; z; r].
(* x ≡ x′ gives x ; y ≡ x′ ; y *)
Definition cong_l (a b f g h x x' q y : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (var 4) (var 5); ob 0 1; cl 0 1 3 7]
    (cl 0 1 2 7) (cc 0 1 2 3 4 7 8) (cc 0 1 2 3 5 7 8) [a; b; f; g; x; x'; q; h; y].
(* (x ; y) ; z ≡ x ; (y ; z) *)
Definition cassoc (a b f g x h y k z : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; ob 0 1; cl 0 1 5 7]
    (cl 0 1 2 7) (comp2 (var 0) (var 1) (var 2) (var 5) (cc 0 1 2 3 4 5 6) (var 7) (var 8)) (comp2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (cc 0 1 3 5 6 7 8))
    [a; b; f; g; x; h; y; k; z].
(* (t ; g) ; p → t ; (g ; p) → t ; f, and then k : t ; f → h *)
Definition path_first (W T t E g X p f phi : Tm) : Tm :=
  let n0 := comp W E (comp W T t E g) X p in let n1 := comp W T t X (comp T E g X p) in let n2 := comp W T t X f in
  let as_ := coh (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5])
    (arr (ob 0 5) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6)) (comp (var 0) (var 1) (var 2) (var 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6))))
    (subs [W; T; t; E; g; X; p]) in
  comp2 W X n0 n1 as_ n2 (lwhisker W T t X (comp T E g X p) f phi).
Definition path_to (W T t E g X p f phi h k : Tm) : Tm :=
  comp2 W X (comp W E (comp W T t E g) X p) (comp W T t X f) (path_first W T t E g X p f phi) h k.
(* Q over E, X, p, T, g, f, φ *)
Definition below_sig : Ctx := ctx_of
  [star; star; ob 0 1; star; ob 3 0; ob 3 1; arr (ob 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5);
   star; ob 7 3; ob 7 0;
   arr (ob 7 0) (comp (var 7) (var 3) (var 8) (var 0) (var 4)) (var 9);
   arr (ob 7 1) (comp (var 7) (var 3) (var 8) (var 1) (var 5)) (comp (var 7) (var 0) (var 9) (var 1) (var 2));
   eqv (arr (ob 7 1) (comp (var 7) (var 0) (comp (var 7) (var 3) (var 8) (var 0) (var 4)) (var 1) (var 2)) (comp (var 7) (var 0) (var 9) (var 1) (var 2)))
     (whisker (var 7) (var 0) (comp (var 7) (var 3) (var 8) (var 0) (var 4)) (var 9) (var 10) (var 1) (var 2))
     (path_to (var 7) (var 3) (var 8) (var 0) (var 4) (var 1) (var 2) (var 5) (var 6) (comp (var 7) (var 0) (var 9) (var 1) (var 2)) (var 11))].
Definition below_head k i (s : list Tm) : Tm := at_head st k false 7 i (sig_ix below_sig) (subs s).

(* f ≡ g gives g ≡ f *)
Definition sym_ (a b f g o : Tm) : Tm := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (var 2) (var 3)] (ob 0 1) (var 3) (var 2) [a; b; f; g; o].
(* For o : α ; p ≡ f: (t ; α) ; p ≡ t ; f, and its two arrows *)
Definition over_of (W T t E al X p f o : Tm) : Tm := under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6)) (var 7)]
  (ob 0 5) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6)) (comp (var 0) (var 1) (var 2) (var 5) (var 7)) [W; T; t; E; al; X; p; f; o].
Definition forth_of (W T t E al X p f o : Tm) : Tm :=
  arrow_of cell (hom W X) (comp W E (comp W T t E al) X p) (comp W T t X f) (over_of W T t E al X p f o).
Definition back_of (W T t E al X p f o : Tm) : Tm := let n1 := comp W E (comp W T t E al) X p in let nf := comp W T t X f in
  arrow_of cell (hom W X) nf n1 (sym_ W X n1 nf (over_of W T t E al X p f o)).
(* W, X, n₀, n₁, n, O : n₁ ≡ n, y : n₀ → n, x : n₀ → n₁ and x ≡ y ; |O|⁻¹ *)
Definition turn_ctx : list Ty := let V := @var K in [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (V 3) (V 4); cl 0 1 2 4; cl 0 1 2 3;
  eqv (cl 0 1 2 3) (V 7) (comp2 (V 0) (V 1) (V 2) (V 4) (V 6) (V 3) (arrow_of cell (ob 0 1) (V 4) (V 3) (sym_ (V 0) (V 1) (V 3) (V 4) (V 5))))].
(* It gives y ≡ x ; |O| *)
Definition turn (s : list Tm) : Tm := let V := @var K in
  under turn_ctx (cl 0 1 2 4) (V 6) (comp2 (V 0) (V 1) (V 2) (V 3) (V 7) (V 4) (arrow_of cell (ob 0 1) (V 3) (V 4) (V 5))) s.
Section Lift.
Context (E X p T g f phi al o l c : Tm).
Definition Qo : Tm := below_head s_form 7 [E; X; p; T; g; f; phi].
(* P at a point (W, t, e, v) *)
Section At.
Context (W t e v : Tm).
Let tg := comp W T t E g. Let ta := comp W T t E al. Let tl := lwhisker W T t E g al l.
Let n0 := comp W E tg X p. Let n1 := comp W E ta X p. Let n2 := comp W E e X p. Let nf := comp W T t X f.
Definition P_a : Tm := comp2 W E tg ta tl e v.
Definition o_back : Tm := back_of W T t E al X p f o.
Definition P_k : Tm := comp2 W X nf n1 o_back n2 (whisker W E ta e v X p).
(* (t ◃ ℓ) ▹ p ≡ (the path along φ, then o_back), from c *)
Definition lift_ctx : list Ty := let V n := @var K n in
  [star; star; ob 0 1; star; ob 1 3; ob 1 3; cl 1 3 4 5; star; ob 3 7; ob 1 7; eqv (ob 1 7) (comp (V 1) (V 3) (V 5) (V 7) (V 8)) (V 9);
   arr (ob 1 7) (comp (V 1) (V 3) (V 4) (V 7) (V 8)) (V 9);
   eqv (arr (ob 1 7) (comp (V 1) (V 3) (V 4) (V 7) (V 8)) (V 9))
     (comp2 (V 1) (V 7) (comp (V 1) (V 3) (V 4) (V 7) (V 8)) (comp (V 1) (V 3) (V 5) (V 7) (V 8)) (whisker (V 1) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8)) (V 9)
        (arrow_of cell (ob 1 7) (comp (V 1) (V 3) (V 5) (V 7) (V 8)) (V 9) (V 10))) (V 11)].
(* ((t ◃ ℓ) ; v) ▹ p ≡ ((t ◃ ℓ) ▹ p) ; (v ▹ p) ≡ (the path along φ, then o_back) ; (v ▹ p) ≡ the path along φ, then k *)
Definition P_r : Tm :=
  let lp := whisker W E tg ta tl X p in let vp := whisker W E ta e v X p in let y := path_to W T t E g X p f phi n1 o_back in
  let from_c := under lift_ctx (arr (ob 0 7) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 7) (var 8)) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) (var 7) (var 8)))
    (whisker (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) (lwhisker (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (var 7) (var 8))
    (path_to (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8) (var 9) (var 11) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) (var 7) (var 8))
       (back_of (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8) (var 9) (var 10)))
    [W; T; t; E; g; al; l; X; p; f; o; phi; c] in
  let one_ := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; star; ob 1 7]
    (arr (ob 0 7) (comp (var 0) (var 1) (var 2) (var 7) (var 8)) (comp (var 0) (var 1) (var 5) (var 7) (var 8)))
    (whisker (var 0) (var 1) (var 2) (var 5) (cc 0 1 2 3 4 5 6) (var 7) (var 8))
    (comp2 (var 0) (var 7) (comp (var 0) (var 1) (var 2) (var 7) (var 8)) (comp (var 0) (var 1) (var 3) (var 7) (var 8)) (whisker (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
       (comp (var 0) (var 1) (var 5) (var 7) (var 8)) (whisker (var 0) (var 1) (var 3) (var 5) (var 6) (var 7) (var 8)))
    [W; E; tg; ta; tl; e; v; X; p] in
  trans_ W X n0 n2 (whisker W E tg e P_a X p) (comp2 W X n0 n1 lp n2 vp) (path_to W T t E g X p f phi n2 P_k) one_
   (trans_ W X n0 n2 (comp2 W X n0 n1 lp n2 vp) (comp2 W X n0 n1 y n2 vp) (path_to W T t E g X p f phi n2 P_k)
     (cong_l W X n0 n1 n2 lp y from_c vp) (cassoc W X n0 nf (path_first W T t E g X p f phi) n1 o_back n2 vp)).
End At.
(* P : L → Q *)
Definition P_map : Tm :=
  let at_ i := out_head s_gen i T E al in
  below_head s_lift 7 [E; X; p; T; g; f; phi; Lo T E al; at_ 4; at_ 5; P_a (Lo T E al) (at_ 4) (at_ 5) (at_ 6); P_k (Lo T E al) (at_ 4) (at_ 5) (at_ 6); P_r (Lo T E al) (at_ 4) (at_ 5) (at_ 6)].
End Lift.
(* For a lift (α, o, ℓ, c) of φ : g ; p → f, the map R(ℓ) → Q over T and E: k moves to
   |t ◃ o|⁻¹ ; k, and r moves along c *)
Section Move.
Context (E X p T g f phi al o l c : Tm).
(* (t ◃ ℓ) ▹ p ≡ (the path along φ, then |t ◃ o|⁻¹), from c *)
Definition from_c (W t : Tm) : Tm := under lift_ctx (arr (ob 0 7) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7) (v 8)) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (v 7) (v 8)))
  (whisker (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (v 8))
  (path_to (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) (v 9) (v 11) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (v 7) (v 8))
     (back_of (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) (v 10)))
  [W; T; t; E; g; al; l; X; p; f; o; phi; c].
(* n2 stands for e ; p and M for m ▹ p, which is all that is used of e and m *)
Section At.
Context (W t n2 M k r : Tm).
Let tg := comp W T t E g. Let ta := comp W T t E al. Let tl := lwhisker W T t E g al l.
Let n0 := comp W E tg X p. Let n1 := comp W E ta X p.  Let nf := comp W T t X f.
Definition move_k : Tm := comp2 W X nf n1 (back_of W T t E al X p f o) n2 k.
Definition move_r : Tm :=
  let lp := whisker W E tg ta tl X p in let ob_ := back_of W T t E al X p f o in let y := path_to W T t E g X p f phi n1 ob_ in
  trans_ W X n0 n2 M (comp2 W X n0 n1 lp n2 k) (path_to W T t E g X p f phi n2 move_k) r
    (trans_ W X n0 n2 (comp2 W X n0 n1 lp n2 k) (comp2 W X n0 n1 y n2 k) (path_to W T t E g X p f phi n2 move_k)
      (cong_l W X n0 n1 n2 lp y (from_c W t) k) (cassoc W X n0 nf (path_first W T t E g X p f phi) n1 ob_ n2 k)).
End At.
Definition move : Tm :=
  let at_ i := cocart_head s_gen i [E; X; p; T; g; al; l] in let W := Ro E X p T g al l in
  let t := at_ 8 in let e := at_ 9 in let k := at_ 11 in
  let n2 := comp W E e X p in let M := whisker W E (comp W T t E g) e (at_ 10) X p in
  below_head s_lift 7 [E; X; p; T; g; f; phi; W; t; e; at_ 10; move_k W t n2 k; move_r W t n2 M k (at_ 12)].
(* The candidate inverse Q → R: k goes to |t ◃ o| ; k, and r back along c *)
Section Back.
Context (W t n2 M k r : Tm).
Let tg := comp W T t E g. Let ta := comp W T t E al. Let tl := lwhisker W T t E g al l.
Let n0 := comp W E tg X p. Let n1 := comp W E ta X p.  Let nf := comp W T t X f.
Definition back_k : Tm := comp2 W X n1 nf (forth_of W T t E al X p f o) n2 k.
Definition back_r : Tm :=
  let lp := whisker W E tg ta tl X p in let fo := forth_of W T t E al X p f o in let first := path_first W T t E g X p f phi in
  let to_c := turn [W; X; n0; n1; nf; over_of W T t E al X p f o; first; lp; from_c W t] in
  let mid := comp2 W X n0 nf (comp2 W X n0 n1 lp nf fo) n2 k in
  trans_ W X n0 n2 M (path_to W T t E g X p f phi n2 k) (comp2 W X n0 n1 lp n2 back_k) r
    (trans_ W X n0 n2 (path_to W T t E g X p f phi n2 k) mid (comp2 W X n0 n1 lp n2 back_k)
      (cong_l W X n0 nf n2 first (comp2 W X n0 n1 lp nf fo) to_c k) (cassoc W X n0 n1 lp nf fo n2 k)).
End Back.
Definition move_back : Tm :=
  let at_ i := below_head s_gen i [E; X; p; T; g; f; phi] in let W := Qo E X p T g f phi in
  let t := at_ 8 in let e := at_ 9 in let k := at_ 11 in
  let n2 := comp W E e X p in let M := whisker W E (comp W T t E g) e (at_ 10) X p in
  cocart_head s_lift 7 [E; X; p; T; g; al; l; W; t; e; at_ 10; back_k W t n2 k; back_r W t n2 M k (at_ 12)].
(* At a point w of L, move takes the parts of χ to the parts of P, as terms *)
Section Parts.
Context (W t e w : Tm).
Let tu := comp W T t E g. Let tv := comp W T t E al. Let tl := lwhisker W T t E g al l.
Theorem move_chi_k : move_k W t (comp W E e X p) (whisker W E tv e w X p) = P_k E X p T f al o W t e w.
Proof. reflexivity. Qed.
Theorem move_chi_r : move_r W t (comp W E e X p) (whisker W E tu e (comp2 W E tu tv tl e w) X p) (whisker W E tv e w X p) (chi_r W E tu tv tl e w X p) = P_r E X p T g f phi al o l c W t e w.
Proof. reflexivity. Qed.
End Parts.
End Move.
End Data.

Local Notation v := (@var name).
Example below_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 7 below_sig = true. Proof. reflexivity. Qed.
Section Generic.
Let X := v 0. Let E := v 1. Let p := v 2. Let C := comma n_st E X p. Let q := pr n_st E X p. Let d := cod n_st E X p. Let u := uni n_st E X p.
Let G : Ctx name := Brep.take 7 (fib n_st n_cell). Let R := Ro n_st E X p C q (v 3) (v 5). Let Q := Qo n_st E X p C q d u.
Theorem move_ok : ok_tm name T G (move n_st n_cell E X p C q d u (v 3) (v 4) (v 5) (v 6)) (hom R Q).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
Theorem move_back_ok : ok_tm name T G (move_back n_st n_cell E X p C q d u (v 3) (v 4) (v 5) (v 6)) (hom Q R).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
Theorem P_ok : ok_tm name T G (P_map n_st n_cell E X p C q d u (v 3) (v 4) (v 5) (v 6)) (hom (Lo n_st C E (v 3)) Q).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
End Generic.
Print Assumptions move_ok.
Print Assumptions move_back_ok.
Print Assumptions P_ok.
