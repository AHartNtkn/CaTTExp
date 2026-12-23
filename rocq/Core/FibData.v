(* Fibrations as data (notes/fibrations-by-lifts.md; spec/kernel-summary.md §7), step
   D1 and the maps of D2 of notes/rocq-desc-plan.md, in the kernel without marks. Nothing
   here is a rule: Fib(X) and a map of fibrations are closed contexts, and [instantiate]
   places them over given terms. That this commutes with substitution and with maps of
   tables is proved once, in Core/Telescope.v.

   A lift of a cell φ : g ; p → f, for g : T → E, f : T → X and p : E → X, is
     α : T → E,  o : α ; p ≡ f,  ℓ : g → α,  c : (ℓ ▹ p) ; |o| ≡ φ,  Inv(P),
   where P : L → Q is the map of last structures
     L : t : W → T,  e : W → E,  v : t ; α → e
     Q : t, e,  a : t ; g → e,  k : t ; f → e ; p,  r : a ▹ p ≡ (t ◃ φ) ; k
     P v = ((t ◃ ℓ) ; v,  t ; f ≡ t ; α ; p → e ; p,  from c)      ([P_a], [P_k], [P_r]).
   W is an entry of the signatures of L and Q ([out_sig], [below_sig]), so P is a map of
   whole objects and its inverse, L ≡ Q with |–| ≡ P, speaks about every W. Read at W = ⊤ only,
   it would accept the lift of Design/FibrationTests.v §8 whose naturality cell is not
   invertible. The entry r has type ≡.
   Fib(X) is E, p : E → X and a lift of the cell uni : pr ; p → cod of the lax comma T E.
   A map of fibrations over b : X → X′ is h : E → E′, s : h ; p′ ≡ p ; b and an inverse of
   the P of the data (α ; h, o′, ℓ ▹ h, c′) over the cell (pr ; h) ; p′ → cod ; b that uni and s
   give: h takes lifts to lifts ([im_o], [im_l], [im_c]).

   That these are properties of (E, p) and of (h, s) is argued in the note and not
   proved here. The entry r of Q is a cell of type ≡ between cells between maps,
   which Core/Structures.v does not have; the comma and L are signatures there.
   Core/FibDataExamples.v checks the contexts in a table that adds rows for Q: formation, the
   entries of the last structure, and its lift. No row for a lift cell is used. Design/FibrationTests.v has the
   tests of the definition in bicategories. Not here: cells of maps of fibrations and the
   map objects, which need multimap entries, and the descent rules. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.Maps Core.Brep Core.Telescope Core.StructureNames.
Import ListNotations.

Section FibData.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K).
Definition ctx_of (As : list Ty) : Ctx := fold_left (@extend K) As empty.
Definition hom (a b : Tm) : Ty := arr star a b.
Definition ob (x y : nat) : Ty := hom (var x) (var y).


(* The signature of the lax comma of p : E → X, over E, X, p *)
Definition comma_sig : Ctx := ctx_of
  [star; star; ob 0 1; star; ob 3 0; ob 3 1; arr (ob 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition comma_head k i (s : Sub K) : Tm := at_head st k false 3 i (sig_ix comma_sig) s.
Definition comma (E X p : Tm) : Tm := comma_head s_form 3 (subs [E; X; p]).
Definition pr (E X p : Tm) : Tm := comma_head s_gen 4 (subs [E; X; p]).
Definition cod (E X p : Tm) : Tm := comma_head s_gen 5 (subs [E; X; p]).
Definition uni (E X p : Tm) : Tm := comma_head s_gen 6 (subs [E; X; p]).
(* Cells of cells between maps a → b. *)
Definition cl (a b : nat) (f g : nat) : Ty := arr (ob a b) (var f) (var g).
Definition cc (a b f g x h y : nat) : Tm := comp2 (var a) (var b) (var f) (var g) (var x) (var h) (var y).
Definition under (D : list Ty) (B : Ty) (x y : Tm) (s : list Tm) : Tm := coh_ cell (ctx_of D) (eqv B x y) (subs s).
(* x ≡ y and y ≡ z give x ≡ z, for x, y, z : f → g *)
Definition trans_ (a b f g x y z q r : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (var 4) (var 5); cl 0 1 2 3; eqv (cl 0 1 2 3) (var 5) (var 7)]
    (cl 0 1 2 3) (var 4) (var 7) [a; b; f; g; x; y; q; z; r].
(* x ≡ x′ gives x ; y ≡ x′ ; y, and y ≡ y′ gives x ; y ≡ x ; y′ *)
Definition cong_l (a b f g h x x' q y : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (var 4) (var 5); ob 0 1; cl 0 1 3 7]
    (cl 0 1 2 7) (cc 0 1 2 3 4 7 8) (cc 0 1 2 3 5 7 8) [a; b; f; g; x; x'; q; h; y].
Definition cong_r (a b f g h x y y' q : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; cl 0 1 3 5; eqv (cl 0 1 3 5) (var 6) (var 7)]
    (cl 0 1 2 5) (cc 0 1 2 3 4 5 6) (cc 0 1 2 3 4 5 7) [a; b; f; g; x; h; y; y'; q].
(* (x ; y) ; z ≡ x ; (y ; z) *)
Definition cassoc (a b f g x h y k z : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; ob 0 1; cl 0 1 5 7]
    (cl 0 1 2 7) (comp2 (var 0) (var 1) (var 2) (var 5) (cc 0 1 2 3 4 5 6) (var 7) (var 8)) (comp2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (cc 0 1 3 5 6 7 8))
    [a; b; f; g; x; h; y; k; z].
(* x ; y ≡ x′ ; y′ gives x ; (y ; z) ≡ x′ ; (y′ ; z) *)
Definition slide (a b f g x h y g' x' y' q k z : Tm) : Tm :=
  let m := comp2 a b f g' x' h y' in
  trans_ a b f k (comp2 a b f g x k (comp2 a b g h y k z)) (comp2 a b f h m k z) (comp2 a b f g' x' k (comp2 a b g' h y' k z))
    (under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; cl 0 1 2 5; eqv (cl 0 1 2 5) (cc 0 1 2 3 4 5 6) (var 7); ob 0 1; cl 0 1 5 9]
      (cl 0 1 2 9) (comp2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 9) (cc 0 1 3 5 6 9 10)) (cc 0 1 2 5 7 9 10) [a; b; f; g; x; h; y; m; q; k; z])
    (cassoc a b f g' x' h y' k z).

(* Lifts. For φ : g ; p → f with g : T → E, f : T → X and p : E → X, a lift is α : T → E,
   o : α ; p ≡ f, ℓ : g → α and c : (ℓ ▹ p) ; |o| ≡ φ, with an inverse of P : L → Q. The points of
   L are (t, e, v : t ; α → e), those of Q are (t, e, a : t ; g → e, k : t ; f → e ; p,
   r : a ▹ p ≡ (t ◃ φ) ; k), and P v = ((t ◃ ℓ) ; v, (v ▹ p after o), from c). *)
(* L over T, E, α *)
Definition out_sig : Ctx := ctx_of [star; star; ob 0 1; star; ob 3 0; ob 3 1; arr (ob 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition out_head k i (T E al : Tm) : Tm := at_head st k false 3 i (sig_ix out_sig) (subs [T; E; al]).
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

(* t ; f → (t ; α) ; p, for o : α ; p ≡ f *)
Definition back_of (W T t E al X p f o : Tm) : Tm := coh_ cell (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6)) (var 7)])
  (arr (ob 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 7)) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6))) (subs [W; T; t; E; al; X; p; f; o]).

Section Lift.
Context (E X p T g f phi al o l : Tm).
(* The type of c *)
Definition lift_over : Ty :=
  eqv (arr (hom T X) (comp T E g X p) f)
    (comp2 T X (comp T E g X p) (comp T E al X p) (whisker T E g al l X p) f (arrow_of cell (hom T X) (comp T E al X p) f o)) phi.
Context (c : Tm).
Definition Lo : Tm := out_head s_form 3 T E al.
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
  below_head s_lift 7 [E; X; p; T; g; f; phi; Lo; at_ 4; at_ 5; P_a Lo (at_ 4) (at_ 5) (at_ 6); P_k Lo (at_ 4) (at_ 5) (at_ 6); P_r Lo (at_ 4) (at_ 5) (at_ 6)].
(* Its inverse, as two entries; the second is over the first *)
Definition lift_inv1 : Ty := eqv star Lo Qo.
Definition lift_inv2 (d : Tm) : Ty := eqv (hom Lo Qo) (arrow_of cell star Lo Qo d) P_map.
End Lift.

(* Fib(X): X; E, p, α, o, ℓ, c, and the inverse of P: the cell uni of the lax comma has a lift *)
Definition fib : Ctx := let T := comma (var 1) (var 0) (var 2) in let q := pr (var 1) (var 0) (var 2) in
  let d := cod (var 1) (var 0) (var 2) in let r := uni (var 1) (var 0) (var 2) in ctx_of
  [star; star; ob 1 0; hom T (var 1); eqv (hom T (var 0)) (comp T (var 1) (var 3) (var 0) (var 2)) d; arr (hom T (var 1)) q (var 3);
   lift_over (var 1) (var 0) (var 2) T q d r (var 3) (var 4) (var 5);
   lift_inv1 (var 1) (var 0) (var 2) T q d r (var 3);
   lift_inv2 (var 1) (var 0) (var 2) T q d r (var 3) (var 4) (var 5) (var 6) (var 7)].
Definition fib_ctx (P : Ctx) (X : Tm) : Ctx := instantiate P 1 (subs [X]) fib.

(* (q ; h) ; p′ → q ; (h ; p′) → (q ; p) ; b → c ; b, for m : q ; p → c and s : h ; p′ ≡ p ; b *)
Definition lax_square (T E X E' X' q p b h p' c m s : Tm) : Tm :=
  let first := coh (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5])
    (arr (ob 0 5) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6))
                  (comp (var 0) (var 1) (var 2) (var 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6))))
    (subs [T; E; q; E'; h; X'; p']) in
  let second := coh_ cell (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (var 7) (comp (var 1) (var 3) (var 4) (var 5) (var 6))])
    (arr (ob 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 7)) (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6)))
    (subs [T; E; q; X; p; X'; b; comp E E' h X' p'; s]) in
  let source := comp T E' (comp T E q E' h) X' p' in
  let middle := comp T X (comp T E q X p) X' b in let target := comp T X c X' b in
  comp2 T X' source middle (comp2 T X' source (comp T E q X' (comp E E' h X' p')) first middle second) target (whisker T X (comp T E q X p) c m X' b).
(* For h : E → E′ and s : h ; p′ ≡ p ; b over b : X → X′, and ℓ a lift of φ, the data that make
   ℓ ▹ h a lift of the cell above: α ; h, then o′, ℓ ▹ h and c′ *)
Section Image.
Context (T E X g p f phi al o l c E' X' p' b h s : Tm).
Let hp := comp E E' h X' p'. Let pb := comp E X p X' b.
Let F0 := comp T E' (comp T E g E' h) X' p'. Let F1 := comp T E g X' hp. Let F2 := comp T E g X' pb. Let F3 := comp T X (comp T E g X p) X' b.
Let G0 := comp T E' (comp T E al E' h) X' p'. Let G1 := comp T E al X' hp. Let G2 := comp T E al X' pb. Let G4 := comp T X f X' b.
Let assoc_ctx : list Ty := [star; star; ob 0 1; star; ob 1 3; star; ob 3 5].
Let left_ : Tm := comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6).
Let right_ : Tm := comp (var 0) (var 1) (var 2) (var 5) (comp (var 1) (var 3) (var 4) (var 5) (var 6)).
(* the cells G0 ≡ G1 ≡ G2 ≡ G4 *)
Definition im_u0 : Tm := under assoc_ctx (ob 0 5) left_ right_ [T; E; al; E'; h; X'; p'].
Let s_ctx : list Ty := [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (var 4) (var 5)].
Definition im_u1 : Tm := under s_ctx (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) [T; E; al; X'; hp; pb; s].
Let o_ctx : list Ty := [star; star; ob 0 1; star; ob 1 3; ob 0 3; eqv (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5); star; ob 3 7].
Definition im_u2 : Tm := under o_ctx (ob 0 7) (comp (var 0) (var 1) (var 2) (var 7) (comp (var 1) (var 3) (var 4) (var 7) (var 8))) (comp (var 0) (var 3) (var 5) (var 7) (var 8)) [T; E; al; X; p; f; o; X'; b].
Definition im_o : Tm := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (var 2) (var 3); ob 0 1; eqv (ob 0 1) (var 3) (var 5); ob 0 1; eqv (ob 0 1) (var 5) (var 7)]
  (ob 0 1) (var 2) (var 7) [T; X'; G0; G1; im_u0; G2; im_u1; G4; im_u2].
Definition im_l : Tm := whisker T E g al l E' h.
Let V := @var K.
(* (ℓ ▹ h ▹ p′) ; |G0 ≡ G1| ≡ assoc ; (ℓ ▹ (h ; p′)) *)
Definition im_sq0 : Tm := let Vl := comp (V 0) (V 5) (comp (V 0) (V 1) (V 3) (V 5) (V 6)) (V 7) (V 8) in let Vr := comp (V 0) (V 1) (V 3) (V 7) (comp (V 1) (V 5) (V 6) (V 7) (V 8)) in
  let Ul := comp (V 0) (V 5) (comp (V 0) (V 1) (V 2) (V 5) (V 6)) (V 7) (V 8) in let Ur := comp (V 0) (V 1) (V 2) (V 7) (comp (V 1) (V 5) (V 6) (V 7) (V 8)) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; star; ob 5 7] (arr (ob 0 7) Ul Vr)
   (comp2 (V 0) (V 7) Ul Vl (whisker (V 0) (V 5) (comp (V 0) (V 1) (V 2) (V 5) (V 6)) (comp (V 0) (V 1) (V 3) (V 5) (V 6)) (whisker (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6)) (V 7) (V 8)) Vr
      (arrow_of cell (ob 0 7) Vl Vr (under assoc_ctx (ob 0 5) left_ right_ [V 0; V 1; V 3; V 5; V 6; V 7; V 8])))
   (comp2 (V 0) (V 7) Ul Ur (coh (ctx_of assoc_ctx) (arr (ob 0 5) left_ right_) (subs [V 0; V 1; V 2; V 5; V 6; V 7; V 8])) Vr (whisker (V 0) (V 1) (V 2) (V 3) (V 4) (V 7) (comp (V 1) (V 5) (V 6) (V 7) (V 8))))
   [T; E; g; al; l; E'; h; X'; p'].
Definition im_sq1 : Tm := let C i j := comp (V 0) (V 1) (V i) (V 5) (V j) in
  let u i := under s_ctx (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) [V 0; V 1; V i; V 5; V 6; V 7; V 8] in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 1 5; eqv (ob 1 5) (var 6) (var 7)] (arr (ob 0 5) (C 2 6) (C 3 7))
   (comp2 (V 0) (V 5) (C 2 6) (C 3 6) (whisker (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6)) (C 3 7) (arrow_of cell (ob 0 5) (C 3 6) (C 3 7) (u 3)))
   (comp2 (V 0) (V 5) (C 2 6) (C 2 7) (coh_ cell (ctx_of s_ctx) (arr (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5))) (subs [V 0; V 1; V 2; V 5; V 6; V 7; V 8])) (C 3 7) (whisker (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 7)))
   [T; E; g; al; l; X'; hp; pb; s].
(* (ℓ ▹ (p ; b)) ; |G2 ≡ G4| ≡ assoc ; (φ ▹ b), from c. Entries: T E g α ℓ X p f o φ c X′ b *)
Definition im_sq2 : Tm :=
  let D : list Ty := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 0 5; eqv (ob 0 5) (comp (V 0) (V 1) (V 3) (V 5) (V 6)) (V 7); arr (ob 0 5) (comp (V 0) (V 1) (V 2) (V 5) (V 6)) (V 7);
    lift_over (V 1) (V 5) (V 6) (V 0) (V 2) (V 7) (V 9) (V 3) (V 8) (V 4); star; ob 5 11] in
  let pb' := comp (V 1) (V 5) (V 6) (V 11) (V 12) in let f2 := comp (V 0) (V 1) (V 2) (V 11) pb' in let g2 := comp (V 0) (V 1) (V 3) (V 11) pb' in
  let f3 := comp (V 0) (V 5) (comp (V 0) (V 1) (V 2) (V 5) (V 6)) (V 11) (V 12) in let g4 := comp (V 0) (V 5) (V 7) (V 11) (V 12) in
  under D (arr (ob 0 11) f2 g4)
   (comp2 (V 0) (V 11) f2 g2 (whisker (V 0) (V 1) (V 2) (V 3) (V 4) (V 11) pb') g4
      (arrow_of cell (ob 0 11) g2 g4 (under o_ctx (ob 0 7) (comp (var 0) (var 1) (var 2) (var 7) (comp (var 1) (var 3) (var 4) (var 7) (var 8))) (comp (var 0) (var 3) (var 5) (var 7) (var 8)) [V 0; V 1; V 3; V 5; V 6; V 7; V 8; V 11; V 12])))
   (comp2 (V 0) (V 11) f2 f3 (coh (ctx_of assoc_ctx) (arr (ob 0 5) right_ left_) (subs [V 0; V 1; V 2; V 5; V 6; V 11; V 12])) g4 (whisker (V 0) (V 5) (comp (V 0) (V 1) (V 2) (V 5) (V 6)) (V 7) (V 9) (V 11) (V 12)))
   [T; E; g; al; l; X; p; f; o; phi; c; X'; b].
(* a0 ; |the three cells joined| ≡ a0 ; (|first| ; (|second| ; |third|)) *)
Definition im_split (a0 : Tm) : Tm :=
  let D : list Ty := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (V 3) (V 5); ob 0 1; eqv (ob 0 1) (V 5) (V 7); ob 0 1; eqv (ob 0 1) (V 7) (V 9)] in
  let c' := comp2 (V 0) (V 1) in let a' := fun i j k => arrow_of cell (ob 0 1) (V i) (V j) (V k) in
  under D (cl 0 1 2 9)
   (c' (V 2) (V 3) (V 4) (V 9) (arrow_of cell (ob 0 1) (V 3) (V 9) (under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (var 2) (var 3); ob 0 1; eqv (ob 0 1) (var 3) (var 5); ob 0 1; eqv (ob 0 1) (var 5) (var 7)]
       (ob 0 1) (var 2) (var 7) [V 0; V 1; V 3; V 5; V 6; V 7; V 8; V 9; V 10])))
   (c' (V 2) (V 3) (V 4) (V 9) (c' (V 3) (V 5) (a' 3 5 6) (V 9) (c' (V 5) (V 7) (a' 5 7 8) (V 9) (a' 7 9 10))))
   [T; X'; F0; G0; a0; G1; im_u0; G2; im_u1; G4; im_u2].
(* first ; (ms ; (as2 ; a3)) ≡ (first ; second) ; a3 *)
Definition im_join (as1 ms as2 a3 second : Tm) : Tm :=
  let D7 : list Ty := [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (V 7) (comp (V 1) (V 3) (V 4) (V 5) (V 6))] in
  let pb' := comp (V 1) (V 3) (V 4) (V 5) (V 6) in let n1 := comp (V 0) (V 1) (V 2) (V 5) (V 7) in let n2 := comp (V 0) (V 1) (V 2) (V 5) pb' in
  let q := under D7 (arr (ob 0 5) n1 left_)
     (comp2 (V 0) (V 5) n1 n2 (coh_ cell (ctx_of s_ctx) (arr (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5))) (subs [V 0; V 1; V 2; V 5; V 7; pb'; V 8])) left_
        (coh (ctx_of assoc_ctx) (arr (ob 0 5) right_ left_) (subs [V 0; V 1; V 2; V 3; V 4; V 5; V 6])))
     (coh_ cell (ctx_of D7) (arr (ob 0 5) n1 left_) (ids 9)) [T; E; g; X; p; X'; b; hp; s] in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; ob 0 1; cl 0 1 5 7; cl 0 1 3 7; eqv (cl 0 1 3 7) (cc 0 1 3 5 6 7 8) (V 9); ob 0 1; cl 0 1 7 11]
    (cl 0 1 2 11) (comp2 (V 0) (V 1) (V 2) (V 3) (V 4) (V 11) (comp2 (V 0) (V 1) (V 3) (V 5) (V 6) (V 11) (cc 0 1 5 7 8 11 12))) (comp2 (V 0) (V 1) (V 2) (V 7) (cc 0 1 2 3 4 7 9) (V 11) (V 12))
    [T; X'; F0; F1; as1; F2; ms; F3; as2; second; q; G4; a3].
(* c′ : (ℓ ▹ h ▹ p′) ; |o′| ≡ the cell above *)
Let a_ := fun x y z => arrow_of cell (hom T X') x y z.
Let c2 := comp2 T X'.
Definition im_c : Tm :=
  let w0 := a_ G0 G1 im_u0 in let w1 := a_ G1 G2 im_u1 in let w2 := a_ G2 G4 im_u2 in
  let a0 := whisker T E' (comp T E g E' h) (comp T E al E' h) im_l X' p' in let a1 := whisker T E g al l X' hp in let a2 := whisker T E g al l X' pb in
  let a3 := whisker T X (comp T E g X p) f phi X' b in
  let as1 := coh (ctx_of assoc_ctx) (arr (ob 0 5) left_ right_) (subs [T; E; g; E'; h; X'; p']) in
  let ms := coh_ cell (ctx_of s_ctx) (arr (ob 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5))) (subs [T; E; g; X'; hp; pb; s]) in
  let as2 := coh (ctx_of assoc_ctx) (arr (ob 0 5) right_ left_) (subs [T; E; g; X; p; X'; b]) in
  let second := coh_ cell (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (var 7) (comp (var 1) (var 3) (var 4) (var 5) (var 6))])
    (arr (ob 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 7)) left_) (subs [T; E; g; X; p; X'; b; hp; s]) in
  (* a0 ; w0 ≡ as1 ; a1, a1 ; w1 ≡ ms ; a2 and a2 ; w2 ≡ as2 ; a3 *)
  let sq0 := im_sq0 in let sq1 := im_sq1 in let sq2 := im_sq2 in
  let w12 := c2 G1 G2 w1 G4 w2 in
  let t0 := c2 F0 G0 a0 G4 (a_ G0 G4 im_o) in let t1 := c2 F0 G0 a0 G4 (c2 G0 G1 w0 G4 w12) in
  let y2 := c2 F1 G1 a1 G4 w12 in let t2 := c2 F0 F1 as1 G4 y2 in
  let y3 := c2 F1 F2 ms G4 (c2 F2 G2 a2 G4 w2) in let t3 := c2 F0 F1 as1 G4 y3 in
  let y4 := c2 F1 F2 ms G4 (c2 F2 F3 as2 G4 a3) in let t4 := c2 F0 F1 as1 G4 y4 in
  let t5 := lax_square T E X E' X' g p b h p' f phi s in
  let tr := trans_ T X' F0 G4 in
  tr t0 t1 t5 (im_split a0) (tr t1 t2 t5 (slide T X' F0 G0 a0 G1 w0 F1 as1 a1 sq0 G4 w12)
   (tr t2 t3 t5 (cong_r T X' F0 F1 G4 as1 y2 y3 (slide T X' F1 G1 a1 G2 w1 F2 ms a2 sq1 G4 w2))
    (tr t3 t4 t5 (cong_r T X' F0 F1 G4 as1 y3 y4 (cong_r T X' F1 F2 G4 ms (c2 F2 G2 a2 G4 w2) (c2 F2 F3 as2 G4 a3) sq2)) (im_join as1 ms as2 a3 second)))).
End Image.

(* Two fibrations F over X and F′ over X′, and b : X → X′ *)
Definition fib_pair : Ctx := let F := fib in
  extend (instantiate (extend F star) 1 (subs [var 9]) fib) (ob 0 9).
(* … and a map of fibrations over b: h, s, and ℓ ▹ h is a lift *)
Definition fib_map : Ctx :=
  let X := var 0 in let E := var 1 in let p := var 2 in let al := var 3 in let X' := var 9 in let E' := var 10 in let p' := var 11 in let b := var 18 in let h := var 19 in let s := var 20 in
  let T := comma E X p in let q := pr E X p in let f := cod E X p in let phi := uni E X p in
  let g' := comp T E q E' h in let f' := comp T X f X' b in let phi' := lax_square T E X E' X' q p b h p' f phi s in let al' := comp T E al E' h in
  extend (extend (extend (extend fib_pair (ob 1 10))
    (eqv (ob 1 9) (comp E E' h X' p') (comp E X p X' b)))
    (lift_inv1 E' X' p' T g' f' phi' al'))
    (lift_inv2 E' X' p' T g' f' phi' al' (im_o T E X p f al (var 4) E' X' p' b h s) (im_l T E q al (var 5) E' h) (im_c T E X q p f phi al (var 4) (var 5) (var 6) E' X' p' b h s) (var 21)).
(* f : P → fib_pair gives F, F′ and b *)
Definition fib_map_ctx (P : Ctx) (f : Sub K) : Ctx := instantiate P 19 f fib_map.

(* Both commute with substitution, in every table. *)
Theorem fib_ctx_subst P Q s X : sub_len s = len P -> tm_in (len P) X = true ->
  instantiate Q (len P) s (fib_ctx P X) = fib_ctx Q (subst_tm X s).
Proof. intros l h. unfold fib_ctx. apply (instantiate_subst P Q 1 (subs [X]) s fib); auto. Qed.
Theorem fib_map_ctx_subst P Q s f : sub_len s = len P -> sub_in (len P) f = true -> sub_len f = 19 ->
  instantiate Q (len P) s (fib_map_ctx P f) = fib_map_ctx Q (compose f s).
Proof. intros. unfold fib_map_ctx. now apply instantiate_subst. Qed.
(* They are well formed over any arguments as soon as the closed contexts are, with the generic fibration and the generic map. *)
Section Typed.
Context (T : table K).
Theorem fib_ctx_ok P X : ok_ctx K T fib -> ok_ctx K T P -> ok_tm K T P X star -> ok_ctx K T (fib_ctx P X) * ok_sub K T (fib_ctx P X) (model P 1 (subs [X]) fib) fib.
Proof. intros wF wP d. apply instantiate_ok; [exact wP|exact wF|cbn; lia|]. apply (ok_snoc K T P sub_empty empty X star); [constructor|exact d]. Qed.
Theorem fib_map_ctx_ok P f : ok_ctx K T fib_map -> ok_ctx K T P -> ok_sub K T P f fib_pair -> ok_ctx K T (fib_map_ctx P f) * ok_sub K T (fib_map_ctx P f) (model P 19 f fib_map) fib_map.
Proof. intros wF wP d. apply instantiate_ok; auto; cbn; lia. Qed.
End Typed.
End FibData.
