(* Fibrations as data (spec/kernel-summary.md §7; notes/fib-by-a-cocartesian-arrow.md,
   notes/fibrations-by-lifts.md), in the kernel without marks. Nothing here is a rule: Fib(X) and
   a map of fibrations are closed contexts, and [instantiate] places them over given terms. That
   this commutes with substitution and with maps of tables is proved once, in Core/Telescope.v.

   For p : E → X, a cell a : u → v between maps T → E is cocartesian when the map
   χ(a) : L(v) → R(a) of last structures has an inverse, where
     L : t : W → T,  e : W → E,  w : t ; v → e
     R : t, e,  m : t ; u → e,  k : (t ; v) ; p → e ; p,  r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k
     χ w = ((t ◃ a) ; w,  w ▹ p,  a coherence)       ([chi], [cocart1], [cocart2]).
   W is an entry of the signatures of L and R ([out_sig], [cocart_sig]), so χ(a) is a map of
   whole objects and its inverse speaks about every W. Read at W = ⊤ only, it would accept the
   lift of Design/FibrationTests.v §8 whose naturality cell is not invertible.

   A lift of a cell φ : g ; p → f, for g : T → E and f : T → X, is
     α : T → E,  o : α ; p ≡ f,  ℓ : g → α,  c : (ℓ ▹ p) ; |o| ≡ φ,  and ℓ is cocartesian.
   Fib(X) is E, p : E → X and a lift of the cell uni : pr ; p → cod of the lax comma T E.
   A map of fibrations over b : X → X′ is h : E → E′, s : h ; p′ ≡ p ; b and an inverse of
   χ′(ℓ ▹ h): h takes the chosen arrows to cocartesian ones.

   That these are properties of (E, p) and of (h, s) is argued in the notes and not proved here.
   Core/CocartesianForm.v has the comparison with factorisations through f in place of ℓ ▹ p,
   Core/FibDataExamples.v checks the contexts, and Design/FibrationTests.v has the tests of the
   definition in bicategories. Not here: cells of maps of fibrations and the map objects, which
   need multimap entries, and the descent rules. *)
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
(* L over T, E and the end v of the arrow *)
Definition out_sig : Ctx := ctx_of [star; star; ob 0 1; star; ob 3 0; ob 3 1; arr (ob 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition out_head k i (T E al : Tm) : Tm := at_head st k false 3 i (sig_ix out_sig) (subs [T; E; al]).
Definition Lo (T E al : Tm) : Tm := out_head s_form 3 T E al.
Local Notation v := (@var K).
(* E, X, p, T, u, v, a; then W, t, e, m, k, r *)
Definition cocart_sig : Ctx := ctx_of
  [star; star; ob 0 1; star; ob 3 0; ob 3 0; arr (ob 3 0) (v 4) (v 5);
   star; ob 7 3; ob 7 0;
   arr (ob 7 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 9);
   arr (ob 7 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (v 1) (v 2)) (comp (v 7) (v 0) (v 9) (v 1) (v 2));
   eqv (arr (ob 7 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 1) (v 2)) (comp (v 7) (v 0) (v 9) (v 1) (v 2)))
     (whisker (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 9) (v 10) (v 1) (v 2))
     (comp2 (v 7) (v 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 1) (v 2)) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (v 1) (v 2))
        (whisker (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (lwhisker (v 7) (v 3) (v 8) (v 0) (v 4) (v 5) (v 6)) (v 1) (v 2))
        (comp (v 7) (v 0) (v 9) (v 1) (v 2)) (v 11))].
Definition cocart_head k i (s : list Tm) : Tm := at_head st k false 7 i (sig_ix cocart_sig) (subs s).
(* (x ; y) ▹ p ≡ (x ▹ p) ; (y ▹ p), for x : g₀ → g₁ and y : g₁ → g₂ between maps a → b *)
Definition chi_r (a b g0 g1 x g2 y X p : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; star; ob 1 7]
    (arr (ob 0 7) (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 1) (v 5) (v 7) (v 8)))
    (whisker (v 0) (v 1) (v 2) (v 5) (cc 0 1 2 3 4 5 6) (v 7) (v 8))
    (comp2 (v 0) (v 7) (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 1) (v 3) (v 7) (v 8)) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8))
       (comp (v 0) (v 1) (v 5) (v 7) (v 8)) (whisker (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8))) [a; b; g0; g1; x; g2; y; X; p].
Section Chi.
Context (E X p T u v_ a : Tm).
Definition Ro : Tm := cocart_head s_form 7 [E; X; p; T; u; v_; a].
Definition chi : Tm :=
  let at_ i := out_head s_gen i T E v_ in let W := Lo T E v_ in let t := at_ 4 in let e := at_ 5 in let w := at_ 6 in
  let tu := comp W T t E u in let tv := comp W T t E v_ in let ta := lwhisker W T t E u v_ a in
  cocart_head s_lift 7 [E; X; p; T; u; v_; a; W; t; e; comp2 W E tu tv ta e w; whisker W E tv e w X p;
    chi_r W E tu tv ta e w X p].
Definition cocart1 : Ty := eqv star (Lo T E v_) Ro.
Definition cocart2 (d : Tm) : Ty := eqv (hom (Lo T E v_) Ro) (arrow_of cell star (Lo T E v_) Ro d) chi.
End Chi.
Section Lift.
Context (E X p T g f phi al o l : Tm).
(* The type of c *)
Definition lift_over : Ty :=
  eqv (arr (hom T X) (comp T E g X p) f)
    (comp2 T X (comp T E g X p) (comp T E al X p) (whisker T E g al l X p) f (arrow_of cell (hom T X) (comp T E al X p) f o)) phi.
End Lift.

(* Fib(X): X; E, p, α, o, ℓ, c, and an inverse of χ(ℓ): the cell uni of the lax comma has a lift *)
Definition fib : Ctx := let T := comma (var 1) (var 0) (var 2) in let q := pr (var 1) (var 0) (var 2) in
  let d := cod (var 1) (var 0) (var 2) in let r := uni (var 1) (var 0) (var 2) in ctx_of
  [star; star; ob 1 0; hom T (var 1); eqv (hom T (var 0)) (comp T (var 1) (var 3) (var 0) (var 2)) d; arr (hom T (var 1)) q (var 3);
   lift_over (var 1) (var 0) (var 2) T q d r (var 3) (var 4) (var 5);
   cocart1 (var 1) (var 0) (var 2) T q (var 3) (var 5);
   cocart2 (var 1) (var 0) (var 2) T q (var 3) (var 5) (var 7)].
Definition fib_ctx (P : Ctx) (X : Tm) : Ctx := instantiate P 1 (subs [X]) fib.


(* Two fibrations F over X and F′ over X′, and b : X → X′ *)
Definition fib_pair : Ctx := let F := fib in
  extend (instantiate (extend F star) 1 (subs [var 9]) fib) (ob 0 9).
(* … and a map of fibrations over b: h, s, and ℓ ▹ h is cocartesian *)
Definition fib_map : Ctx :=
  let X := var 0 in let E := var 1 in let p := var 2 in let al := var 3 in let X' := var 9 in let E' := var 10 in let p' := var 11 in let b := var 18 in let h := var 19 in
  let T := comma E X p in let q := pr E X p in
  let g' := comp T E q E' h in let al' := comp T E al E' h in let l' := whisker T E q al (var 5) E' h in
  extend (extend (extend (extend fib_pair (ob 1 10))
    (eqv (ob 1 9) (comp E E' h X' p') (comp E X p X' b)))
    (cocart1 E' X' p' T g' al' l'))
    (cocart2 E' X' p' T g' al' l' (var 21)).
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
