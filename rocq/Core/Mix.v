(* The square □^{P|Q}_t of a multimap and the label mix(P|Q) = Inv(□)
   (spec/kernel-summary.md §6, "Gap"; ch. 8 §8.1), for blocks P = A and
   Q = B of one object each:

     t : (L⃗, A, B, R⃗ ▸ Z),   □^{A|B}_t := the square of t ∘ ⟪L⃗, ev_A, ev_B, R⃗⟫
     at the universal arrows, over A/⟦D¹⟧ and ⟦D¹⟧\B, with L⃗ and R⃗ curried
     into Z.

   The square of m : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z′) is the Gray cell α ⊗ λ of the
   arrow α : X → C that m curries to, C := (Z′/Y)/⟦D¹⟧, and the universal arrow
   λ of C. Every piece is a term of the rows already in Core:
     - the cotensors A/⟦D¹⟧ := ∀(e : (W, ⟦D¹⟧ ▸ A)) and ⟦D¹⟧\B, the residuals
       Z/R⃗ and L⃗\Z, and currying, are cones of operations on a list
       (Core/ConeLists.v), with ⟦D¹⟧ the free object (Core/ShapeInputs.v);
     - t ∘ ⟪L⃗, ev_A, ev_B, R⃗⟫ is a coherence over a planar tree;
     - an arrow from a multimap with a shape input ⟦D¹⟧ is its restriction at
       the cell of ⟦D¹⟧, the tree coherence with that cell at the vertex below
       (PlanarTree.v's input word), and so is λ, at the evaluation of C;
     - α ⊗ λ is the directed interchange coherence (ContractExamples.v,
       `interchange_directed`), from (f ◃ λ) ; (α ▹ g′) to (α ▹ g) ; (f′ ◃ λ).
   mix(A|B) for t is given here as the inverse data of (eqv) for □: s, s′ in
   the other direction, l : s ; □ ≡ 1 and r : □ ; s′ ≡ 1 ([mix_entries]).
   The sheet's label stands for the two entries of Inv(□), c : P ≡ Q and
   |c| ≡ □. The four entries give them by (eqv), as eqv(□; s, s′; l, r) and
   eqv°. MixedSquareMark.v derives the converse and compares the markings
   in the ordinary kernel for the binary square without side inputs.

   Not here yet: blocks of several objects (which need ⊗P), mix as an entry
   of a signature such as P(A, B) := μ(X; m : (A, B ▸ X); mix) (Structures.v
   does not take cell entries of dimension 3 and 4 with these ends), and
   (MIX-intro), (source), (cut); mix for a cell at a shape input (the sheet
   reads it on the cell itself); and any check beyond typing: the examples
   check that □ and the mix entries are well typed, and that □ is directed.
   That □ is the sheet's square rests on the construction above. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.StructureNames Core.ShapeInputs Core.ConeLists.
Import ListNotations.

Section Mix.
Context {K : Type} (st : st_name -> K) (mm : mm_name -> K) (view : K -> option mm_name) (cell : coh_name -> K) (cl : cl_name -> K).

Local Notation sl := (ConeLists.sl).
Local Notation lst := (ConeLists.lst mm).
Definition o (x y : Tm K) : Ty K := arr star x y.
Definition cx (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition D1 : Tm K := disk st mm 1.
Definition pt_s : Tm K := dgen st mm 1 1.
Definition pt_t : Tm K := dgen st mm 1 2.
Definition pt_g : Tm K := dgen st mm 1 3.

(* A cone ∀(e : (L⃗, W, R⃗ ▸ T)) over parameters ps, given by its signature
   over variables: the parameters, W, and the one operation *)
Definition cone_sig (np : nat) (src : list (Tm K)) (tgt : Tm K) : Ctx K :=
  cx (repeat star (S np) ++ [o (lst src) tgt]).
Definition cone (E : Ctx K) (ps : list (Tm K)) : Tm K := at_ cl (cl_form (length ps)) E (sl ps).
Definition cone_ev (E : Ctx K) (ps : list (Tm K)) : Tm K := at_ cl (cl_gen (length ps) 0) E (sl ps).
Definition cone_lift (E : Ctx K) (ps ws : list (Tm K)) (sigma : Tm K) : Tm K :=
  at_ cl (cl_lift (length ps) (length ws)) E (sl (ps ++ ws ++ [sigma])).
(* Y/⟦D¹⟧ and ⟦D¹⟧\Y, over Y (0), W (1) *)
Definition E_cot_r := cone_sig 1 [var 1; D1] (var 0).
Definition E_cot_l := cone_sig 1 [D1; var 1] (var 0).
(* Z/R⃗ over Z, R⃗, W; and L⃗\Z over L⃗, Z, W *)
Definition E_res_r (nr : nat) := cone_sig (S nr) ([var (S nr)] ++ map var (seq 1 nr)) (var 0).
Definition E_res_l (nl : nat) := cone_sig (S nl) (map var (seq 0 nl) ++ [var (S nl)]) (var nl).

(* The restriction of f : (X⃗, ⟦D¹⟧, Y⃗ ▸ A) at a point p of ⟦D¹⟧, and at its cell *)
Definition at_point (Xs Ys : list (Tm K)) (A f p : Tm K) : Tm K :=
  coh_ cell (ShapeInputs.tree_ctx mm (length Xs) (length Ys) 0) (ShapeInputs.tree_ty mm cell (length Xs) (length Ys) 0) (sl (Xs ++ [D1] ++ Ys ++ [A; f; p])).
Definition at_cell (Xs Ys : list (Tm K)) (A f : Tm K) : Tm K :=
  coh_ cell (ShapeInputs.tree_ctx mm (length Xs) (length Ys) 1) (ShapeInputs.tree_ty mm cell (length Xs) (length Ys) 1) (sl (Xs ++ [D1] ++ Ys ++ [A; f; pt_s; pt_t; pt_g])).

(* The planar composite t ∘ ⟪L⃗, a, b, R⃗⟫ for a : (A′, ⟦D¹⟧ ▸ A), b : (⟦D¹⟧, B′ ▸ B): the tree
   L⃗ (0 … l−1), A′ D A B′ D′ B (l … l+5), R⃗, Z, t, a, b *)
Definition sq_tree (nl nr : nat) : Ctx K :=
  let n := nl + 6 + nr in
  cx (repeat star (S n) ++
      [arr star (objlist mm (seq 0 nl ++ [nl + 2; nl + 5] ++ seq (nl + 6) nr)) (var n);
       arr star (objlist mm [nl; nl + 1]) (var (nl + 2)); arr star (objlist mm [nl + 4; nl + 3]) (var (nl + 5))]).
Definition sq_ty (nl nr : nat) : Ty K :=
  let n := nl + 6 + nr in arr star (objlist mm (seq 0 nl ++ [nl; nl + 1; nl + 4; nl + 3] ++ seq (nl + 6) nr)) (var n).

(* The Gray cell of α : f ⇒ f′ (x → y) and λ : g ⇒ g′ (y → z) *)
Definition H : Ty K := o (var 0) (var 1).
Definition comp2 x y z f g := then_ (K := K) star x y z f g.
Definition Wl := cx [star; star; H; H; arr H (var 2) (var 3); star; o (var 1) (var 5)].
Definition Wr := cx [star; star; H; star; o (var 1) (var 3); o (var 1) (var 3); arr (o (var 1) (var 3)) (var 4) (var 5)].
Definition left_of x y f f' a z g := coh Wl (arr (o (var 0) (var 5)) (comp2 (var 0) (var 1) (var 5) (var 2) (var 6)) (comp2 (var 0) (var 1) (var 5) (var 3) (var 6))) (sl [x; y; f; f'; a; z; g]).
Definition right_of x y f z g g' b := coh Wr (arr (o (var 0) (var 3)) (comp2 (var 0) (var 1) (var 3) (var 2) (var 4)) (comp2 (var 0) (var 1) (var 3) (var 2) (var 5))) (sl [x; y; f; z; g; g'; b]).
Definition Ich := cx [star; star; H; H; arr H (var 2) (var 3); star; o (var 1) (var 5); o (var 1) (var 5); arr (o (var 1) (var 5)) (var 6) (var 7)].
Definition fg i j := comp2 (var 0) (var 1) (var 5) (var i) (var j).
Definition way_1 := then_ (o (var 0) (var 5)) (fg 2 6) (fg 3 6) (fg 3 7) (left_of (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (right_of (var 0) (var 1) (var 3) (var 5) (var 6) (var 7) (var 8)).
Definition way_2 := then_ (o (var 0) (var 5)) (fg 2 6) (fg 2 7) (fg 3 7) (right_of (var 0) (var 1) (var 2) (var 5) (var 6) (var 7) (var 8)) (left_of (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7)).
Definition gray_ty : Ty K := arr (arr (o (var 0) (var 5)) (fg 2 6) (fg 3 7)) way_2 way_1.
Definition gray (x y f f' a z g g' b : Tm K) : Tm K := coh_ cell Ich gray_ty (sl [x; y; f; f'; a; z; g; g'; b]).

(* □^{A|B}_t, in a context where Ls, A, B, Rs, Z are objects and t : ⟪L⃗, A, B, R⃗⟫ → Z *)
Record square := { sq : Tm K; sq_type : Ty K; sq_src : Tm K; sq_tgt : Tm K; sq_cell_ty : Ty K }.
Definition box (Ls Rs : list (Tm K)) (A B Z t : Tm K) : square :=
  let nl := length Ls in let nr := length Rs in
  let AD := cone E_cot_r [A] in let evA := cone_ev E_cot_r [A] in
  let DB := cone E_cot_l [B] in let evB := cone_ev E_cot_l [B] in
  (* t ∘ ⟪L⃗, ev_A, ev_B, R⃗⟫ : (L⃗, A/D, D, D, D\B, R⃗ ▸ Z) *)
  let m0 := coh_ cell (sq_tree nl nr) (sq_ty nl nr) (sl (Ls ++ [AD; D1; A; DB; D1; B] ++ Rs ++ [Z; t; evA; evB])) in
  (* curry R⃗, then L⃗: m : (A/D, D, D, D\B ▸ Z′), Z′ := L⃗\(Z/R⃗) *)
  let ZR := cone (E_res_r nr) ([Z] ++ Rs) in
  let m1 := cone_lift (E_res_r nr) ([Z] ++ Rs) (Ls ++ [AD; D1; D1; DB]) m0 in
  let Z' := cone (E_res_l nl) (Ls ++ [ZR]) in
  let m2 := cone_lift (E_res_l nl) (Ls ++ [ZR]) [AD; D1; D1; DB] m1 in
  (* curry Y = D\B, then the second D: α' : (A/D, D ▸ C), C := (Z′/Y)/D *)
  let ZY := cone (E_res_r 1) [Z'; DB] in
  let m3 := cone_lift (E_res_r 1) [Z'; DB] [AD; D1; D1] m2 in
  let C := cone E_cot_r [ZY] in let evC := cone_ev E_cot_r [ZY] in
  let a' := cone_lift E_cot_r [ZY] [AD; D1] m3 in
  (* α : f ⇒ f′ between maps A/D → C, λ : g ⇒ g′ between maps C → Z′/Y *)
  let f := at_point [AD] [] C a' pt_s in let f' := at_point [AD] [] C a' pt_t in
  let al := at_cell [AD] [] C a' in
  let g := at_point [C] [] ZY evC pt_s in let g' := at_point [C] [] ZY evC pt_t in
  let la := at_cell [C] [] ZY evC in
  let s := sl [AD; C; f; f'; al; ZY; g; g'; la] in
  {| sq := gray AD C f f' al ZY g g' la; sq_type := subst_ty gray_ty s;
     sq_src := subst_tm way_2 s; sq_tgt := subst_tm way_1 s; sq_cell_ty := subst_ty (arr (o (var 0) (var 5)) (fg 2 6) (fg 3 7)) s |}.

(* mix(A|B) = Inv(□): with s, s′ at the positions ps, ps′ of a context,
   s, s′ : Q ⇛ P, l : s ; □ ≡ 1_Q, r : □ ; s′ ≡ 1_P *)
Definition mix_entries (b : square) (ps : nat) : list (Ty K) :=
  let B2 := sq_cell_ty b in let P := sq_src b in let Q := sq_tgt b in
  [arr B2 Q P; arr B2 Q P;
   eqv (arr B2 Q Q) (then_ B2 Q P Q (var ps) (sq b)) (unit_ B2 Q);
   eqv (arr B2 P P) (then_ B2 P Q P (sq b) (var (S ps))) (unit_ B2 P)].
End Mix.
