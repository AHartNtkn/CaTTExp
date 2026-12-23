(* Fibrations as data (spec/kernel-summary.md §7), step D1 and the maps of D2
   of notes/rocq-desc-plan.md, in the kernel without marks. Nothing here is a
   rule: Fib(X) and a map of fibrations are closed contexts, and [over] places
   them over given terms. That this commutes with substitution and with maps
   of tables is proved once, in Core/Telescope.v.

   For p : E → X, the lax comma T E is the last structure (W, a : W → E,
   b : W → X, r : a ; p → b), with pr, cod and the universal cell uni, and
   η : E → T E is the lift of (1, p, the unitor 1 ; p → p).

   Fib(X) is the telescope of the sheet, §7: α is a left adjoint of η over X,
   given by its unit u and two inverses. The counit and the triangles follow.
   No connection on the interval is used (notes/fib-as-adjunction.md).

     E : ⋆,  p : E → X,  α : T E → E,  o : α ; p ≡ cod,
     u : 1 → α ; η,  v : u ▹ cod is the canonical cell 1 ; cod ≡ (α ; η) ; cod,
     Inv(η ◃ u),  Inv(u ▹ α).

   A map of fibrations over b : X → X′ is h : E → E′, s : h ; p′ ≡ p ; b and
   Inv(u ▹ (T h ; α′)). The canonical comparison T h ; α′ → α ; h is this cell
   followed by cells of type ≡, so its inverse is not asked for separately.

   That these are properties of (E, p) and of (h, s) is argued on paper and not
   proved here. The rows of the comma are those of the first-or-last rule at a
   signature with a cell entry, which Core/Structures.v does not have yet
   (stage 2 there). Core/FibDataExamples.v checks the contexts in a table that
   adds the rows used here. Not here: cells of maps of fibrations and the map
   objects, which need multimap entries, and the descent rules. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.Maps Core.Brep Core.Structures Core.Telescope.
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
Definition comma_head k i (s : Sub K) : Tm := at_head st k false 3 i comma_sig s.
Definition comma (E X p : Tm) : Tm := comma_head s_form 3 (subs [E; X; p]).
Definition pr (E X p : Tm) : Tm := comma_head s_gen 4 (subs [E; X; p]).
Definition cod (E X p : Tm) : Tm := comma_head s_gen 5 (subs [E; X; p]).
Definition uni (E X p : Tm) : Tm := comma_head s_gen 6 (subs [E; X; p]).
(* The map W → T E with components a, b, r, and the cell b ≡ into ; cod *)
Definition into (E X p W a b r : Tm) : Tm := comma_head s_lift 3 (subs [E; X; p; W; a; b; r]).
Definition into_cod (E X p W a b r : Tm) : Tm := comma_head s_lift_cell 5 (subs [E; X; p; W; a; b; r]).

(* 1 ; p → p *)
Definition unitor (E X p : Tm) : Tm :=
  coh (ctx_of [star; star; ob 0 1]) (arr (ob 0 1) (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2)) (var 2)) (subs [E; X; p]).
Definition eta (E X p : Tm) : Tm := into E X p E (one E) p (unitor E X p).
Definition eta_cod (E X p : Tm) : Tm := into_cod E X p E (one E) p (unitor E X p).

(* The two entries of Inv(t), for t : a → b over the type B; the second is over the first, c *)
Definition inv_cell (B : Ty) (a b : Tm) : Ty := eqv B a b.
Definition inv_arrow (B : Ty) (a b t c : Tm) : Ty := eqv (arr B a b) (arrow_of cell B a b c) t.

(* 1 ; c ≡ (α ; h) ; c′, for α : T → E, h : E → T′, c′ : T′ → X, p ≡ h ; c′ and α ; p ≡ c *)
Definition over_ctx : Ctx := ctx_of
  [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5;
   eqv (ob 1 5) (var 7) (comp (var 1) (var 3) (var 4) (var 5) (var 6)); ob 0 5;
   eqv (ob 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 7)) (var 9)].
Definition over_ty : Ty := eqv (ob 0 5) (comp (var 0) (var 0) (one (var 0)) (var 5) (var 9))
  (comp (var 0) (var 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6)).
Definition over_cell (s : Sub K) : Tm := coh_ cell over_ctx over_ty s.

(* The entries of Fib(X) over X, as types over the earlier terms *)
Section Entries.
Context (X E p al o u : Tm).
Let T := comma E X p.
Let c := cod E X p.
Let e := eta E X p.
Let M := comp T E al T e.
Definition fib_o : Ty := eqv (hom T X) (comp T E al X p) c.
Definition fib_u : Ty := arr (hom T T) (one T) M.
Definition fib_v : Ty :=
  let S := comp T T (one T) X c in let R := comp T T M X c in
  eqv (arr (hom T X) S R) (whisker T T (one T) M u X c)
    (arrow_of cell (hom T X) S R (over_cell (subs [T; E; al; T; e; X; c; p; eta_cod E X p; c; o]))).
(* η ◃ u and u ▹ α, with their ends *)
Definition at_eta := (hom E T, comp E T e T (one T), comp E T e T M, lwhisker E T e T (one T) M u).
Definition at_al := (hom T E, comp T T (one T) E al, comp T T M E al, whisker T T (one T) M u E al).
End Entries.
Definition inv1 (d : Ty * Tm * Tm * Tm) : Ty := let '(B, a, b, _) := d in inv_cell B a b.
Definition inv2 (d : Ty * Tm * Tm * Tm) (c : Tm) : Ty := let '(B, a, b, t) := d in inv_arrow B a b t c.

(* X; E, p, α, o, u, v, Inv(η ◃ u), Inv(u ▹ α) *)
Definition fib : Ctx := ctx_of
  [star; star; ob 1 0; hom (comma (var 1) (var 0) (var 2)) (var 1);
   fib_o (var 0) (var 1) (var 2) (var 3);
   fib_u (var 0) (var 1) (var 2) (var 3);
   fib_v (var 0) (var 1) (var 2) (var 3) (var 4) (var 5);
   inv1 (at_eta (var 0) (var 1) (var 2) (var 3) (var 5));
   inv2 (at_eta (var 0) (var 1) (var 2) (var 3) (var 5)) (var 7);
   inv1 (at_al (var 0) (var 1) (var 2) (var 3) (var 5));
   inv2 (at_al (var 0) (var 1) (var 2) (var 3) (var 5)) (var 9)].
Definition fib_ctx (P : Ctx) (X : Tm) : Ctx := instantiate P 1 (subs [X]) fib.

(* (q ; h) ; p′ → q ; (h ; p′) → (q ; p) ; b → c ; b, for m : q ; p → c and s : h ; p′ ≡ p ; b *)
(* T h : T E → T E′ over b : X → X′, for s : h ; p′ ≡ p ; b *)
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
Definition comma_map (X E p X' E' p' b h s : Tm) : Tm :=
  let T := comma E X p in
  into E' X' p' T (comp T E (pr E X p) E' h) (comp T X (cod E X p) X' b)
    (lax_square T E X E' X' (pr E X p) p b h p' (cod E X p) (uni E X p) s).
(* u ▹ (T h ; α′) *)
Definition at_map (X E p al u X' E' p' al' b h s : Tm) :=
  let T := comma E X p in let T' := comma E' X' p' in
  let M := comp T E al T (eta E X p) in let k := comp T T' (comma_map X E p X' E' p' b h s) E' al' in
  (hom T E', comp T T (one T) E' k, comp T T M E' k, whisker T T (one T) M u E' k).

(* Two fibrations F over X and F′ over X′, and b : X → X′ *)
Definition fib_pair : Ctx := let F := fib in
  extend (instantiate (extend F star) 1 (subs [var 11]) fib) (ob 0 11).
(* … and a map of fibrations over b: h, s, Inv(u ▹ (T h ; α′)) *)
Definition fib_map : Ctx :=
  let j := at_map (var 0) (var 1) (var 2) (var 3) (var 5) (var 11) (var 12) (var 13) (var 14) (var 22) (var 23) (var 24) in
  extend (extend (extend (extend fib_pair (ob 1 12))
    (eqv (ob 1 11) (comp (var 1) (var 12) (var 23) (var 11) (var 13)) (comp (var 1) (var 0) (var 2) (var 11) (var 22))))
    (inv1 j)) (inv2 j (var 25)).
(* f : P → fib_pair gives F, F′ and b *)
Definition fib_map_ctx (P : Ctx) (f : Sub K) : Ctx := instantiate P 23 f fib_map.

(* Both commute with substitution, in every table. *)
Theorem fib_ctx_subst P Q s X : sub_len s = len P -> tm_in (len P) X = true ->
  instantiate Q (len P) s (fib_ctx P X) = fib_ctx Q (subst_tm X s).
Proof. intros l h. unfold fib_ctx. apply (instantiate_subst P Q 1 (subs [X]) s fib); auto. Qed.
Theorem fib_map_ctx_subst P Q s f : sub_len s = len P -> sub_in (len P) f = true -> sub_len f = 23 ->
  instantiate Q (len P) s (fib_map_ctx P f) = fib_map_ctx Q (compose f s).
Proof. intros. unfold fib_map_ctx. now apply instantiate_subst. Qed.
(* They are well formed over any arguments as soon as the closed contexts are, with the generic fibration and the generic map. *)
Section Typed.
Context (T : table K).
Theorem fib_ctx_ok P X : ok_ctx K T fib -> ok_ctx K T P -> ok_tm K T P X star -> ok_ctx K T (fib_ctx P X) * ok_sub K T (fib_ctx P X) (model P 1 (subs [X]) fib) fib.
Proof. intros wF wP d. apply instantiate_ok; [exact wP|exact wF|cbn; lia|]. apply (ok_snoc K T P sub_empty empty X star); [constructor|exact d]. Qed.
Theorem fib_map_ctx_ok P f : ok_ctx K T fib_map -> ok_ctx K T P -> ok_sub K T P f fib_pair -> ok_ctx K T (fib_map_ctx P f) * ok_sub K T (fib_map_ctx P f) (model P 23 f fib_map) fib_map.
Proof. intros wF wP d. apply instantiate_ok; auto; cbn; lia. Qed.
End Typed.
End FibData.
