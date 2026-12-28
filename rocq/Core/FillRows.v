(* The rule (fill), assumption 10 (spec/kernel-summary.md §8; S137), and the closed terms that it is
   about, over any heads (Core/Kernel.v takes it in as the family `filling`):

     (fill)  X, Y : ⋆,  f : X → Y,  i : Inv(Im(gap(Cube(f))) → Lifts(Cube(f)))   ⟹   Inv(f)

   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, so (fill) is two operation symbols, fill_c and
   fill_d, with one arity, and the type of fill_d mentions fill_c. A row has no premises other than its
   arity and its result, which Typing.v checks wherever it is used.

     ⟦D¹⟧, X × Y, X ⊗ Y, can : X ⊗ ⟦D¹⟧ → X × ⟦D¹⟧ and Core(Y) (Core/CoreCan.v)
     ℕ         := μ(X; z : ⊤ → X; s : X → X)
     S         := μ(X over ℕ; n, s : ℕ → X over suc; c : p ; n ≡ p ; s)                    all spheres
     Lifts(g)  := ∀(y : W → H; j : W → ℕ; l : S ↓ W → G; h : l ; g ≡ pr ; y), for g : G → H
     Q         := μ(X over ℕ; a : ⊤ → X over 0; m : (X, ⟦D¹⟧ ▸ X) over suc after its first input)   all cubes
     [Q, X]    := ∀(q : W → ℕ; e : Q ↓ W → X),   Cube(X) := Core([Q, X]),   and Cube(f)
     gap(g)    : G × ℕ → Lifts(g)
     Im(a)     := μ(M over H; η : G → M over a; t : pr₁ ≡ pr₂ : M ×_H M → M over H), for a : G → H
   Each is a former of Structures.v, or a lift. S ↓ W is the comma source of a last entry (`ext_head`);
   on the sheet it is written as the pullback S ×_ℕ W, which is the same since ℕ is a groupoid (that fact
   is not used or proved here). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.ShapeInputs Core.Products Core.EquationCells.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Inductive fill_name := fill_c | fill_d.
Definition fill_eqb (a b : fill_name) : bool := match a, b with fill_c, fill_c | fill_d, fill_d => true | _, _ => false end.
Lemma fill_eqb_sound a b : fill_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Lemma fill_eqb_refl a : fill_eqb a a = true.
Proof. now destruct a. Qed.

Section Terms.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (mm : mm_name -> K) (sh : sh_name -> K) (pr : prod_name -> K) (cl : ConeLists.cl_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K).
Local Notation v := (@var K). Local Notation hom := (@FibData.hom K). Local Notation ctx_of := (@ctx_of K).
Local Notation path := (path cell). Local Notation turn := (turn cell). Local Notation pre_ := (pre_ cell). Local Notation assoc := (assoc cell).
Definition first_at k q i (E : Ctx) (s : list Tm) : Tm := at_head st k true q i (sig_ix E) (subs s).
Definition last_at k q i (E : Ctx) (s : list Tm) : Tm := at_head st k false q i (sig_ix E) (subs s).
Definition id1 (a : Tm) : Tm := unit_ star a.
Definition src (ts : list Tm) : Tm := ConeLists.lst mm ts.

(* ⟦D¹⟧, X × Y and X ⊗ Y *)
Definition ED1 := ctx_of [star; hom (src []) (v 0); hom (src []) (v 0); arr (hom (src []) (v 0)) (v 1) (v 2)].
Definition D1 := first_at s_form 0 0 ED1 [].
Definition Eprod := ctx_of [star; star; star; ob 2 0; ob 2 1].
Definition prodAt (a b : Tm) := last_at s_form 2 2 Eprod [a; b].
Definition Eten := ctx_of [star; star; star; hom (src [v 0; v 1]) (v 2)].
Definition tenAt (a b : Tm) := first_at s_form 2 2 Eten [a; b].
(* I/I at I := ⟦D¹⟧, its evaluation, and [1_I] : ( ▸ I/I) *)
Definition Eii := ctx_of [star; hom (src [v 0; D1]) D1].
Definition cl_at b (s : list Tm) : Tm := former (cl b) (d_ctx Eii [] d_nil) (subs s).
Definition II := cl_at (ConeLists.cl_form 0) [].
Definition ev := cl_at (ConeLists.cl_gen 0 0) [].
Definition oneI := cl_at (ConeLists.cl_lift 0 0) [coh_ cell (ctx_of [star]) (ob 0 0) (subs [D1])].
(* f : X → ⊤ → unit → I/I, over X = 0 *)
Definition Top := top_obj st.
Definition Un := unit_obj st mm.
Definition e0inv := coh_ cell (ctx_of [star; star; eqv star (v 0) (v 1)]) (eqv star (v 1) (v 0)) (subs [Un; Top; former (pr (pr_eqv 0)) d_nil sub_empty]).
Definition to_II := comp (v 0) Top (last_at s_lift 0 0 top_sig [v 0]) II (comp Top Un (arrow_of cell star Top Un e0inv) II (first_at s_lift 0 0 (unit_sig mm) [II; oneI])).
(* the two multimaps (X, I ▸ X) and (X, I ▸ I), and can : X ⊗ I → X × I *)
Definition m1at (x : Tm) := subst_tm (former (sh (sh_lift 1 1 0)) d_nil (ids (len (alpha_ctx mm 1 1 0)))) (subs [x; x; id1 x; id1 x; unit_ (hom x x) (id1 x)]).
Definition m2 := ConeLists.after mm cell 1 [v 0] [] [D1] II D1 to_II ev.
Definition can := last_at s_lift 2 2 Eprod [v 0; D1; tenAt (v 0) D1; first_at s_lift 2 2 Eten [v 0; D1; v 0; m1at (v 0)]; first_at s_lift 2 2 Eten [v 0; D1; D1; m2]].
(* Core(Y) with both cells: Y = 0, X = 1, ι = 2, k = 3, k′ = 4, then k ; can ≡ 1 and η ; can ; k′ ≡ η *)
Definition Ecore : Ctx :=
  let XI := prodAt (v 1) D1 in let XtI := tenAt (v 1) D1 in let XIl := src [v 1; D1] in
  let c := subst_tm can (subs [v 1]) in let eta := first_at s_gen 2 3 Eten [v 1; D1] in
  ctx_of [star; star; ob 1 0; hom XI XtI; hom XI XtI;
    eqv (hom XI XI) (comp XI XtI (v 3) XI c) (id1 XI);
    eqv (hom XIl XtI) (comp XIl XtI eta XtI (comp XtI XI c XtI (v 4))) eta].
Definition core i (Y : Tm) := last_at (if Nat.eqb i 1 then s_form else s_gen) 1 i Ecore [Y].
Definition Core Y := core 1 Y.
Definition Coref A B h := last_at s_lift 1 1 Ecore [B; Core A; comp (Core A) A (core 2 A) B h; core 3 A; core 4 A; core 5 A; core 6 A].

(* ℕ *)
Definition Enat := ctx_of [star; star; ob 0 1; ob 1 1].
Definition NN := first_at s_form 1 1 Enat [Top].
Definition zero := first_at s_gen 1 2 Enat [Top].
Definition suc := first_at s_gen 1 3 Enat [Top].
(* S over (N, suc): c is over N since both its ends are suc there, c ▹ p ≡ base_c *)
Definition Esph0 : Ctx := ctx_of [star; ob 0 0; star; ob 2 0; ob 0 2; eqv (ob 0 0) (comp (v 0) (v 2) (v 4) (v 0) (v 3)) (v 1); ob 0 2;
  eqv (ob 0 0) (comp (v 0) (v 2) (v 6) (v 0) (v 3)) (v 1); eqv (ob 2 2) (comp (v 2) (v 0) (v 3) (v 2) (v 4)) (comp (v 2) (v 0) (v 3) (v 2) (v 6))].
Definition base_c : eq_ := let p := mp (v 2) (v 0) (v 3) in let n := mp (v 0) (v 2) (v 4) in let s := mp (v 0) (v 2) (v 6) in
  let e x o := pre_ p (eqn (v 0) (v 0) (tm (cmp x p)) (v 1) (v o)) in
  path (assoc p n p) [e n 5; turn (e s 7); turn (assoc p s p)].
Definition over_c : Tm := whisk_at cell false [false] [v 2; v 2; v 0; v 3] [(comp (v 2) (v 0) (v 3) (v 2) (v 4), comp (v 2) (v 0) (v 3) (v 2) (v 6))] (v 8).
Definition Esph := extend Esph0 (eqv (eq_ty base_c) over_c (pf base_c)).
Definition Sph := first_at s_form 2 2 Esph [NN; suc].
Definition pS := first_at s_gen 2 3 Esph [NN; suc].

(* Lifts(g) over S N p G H g *)
Definition ccd E S p W x := at_head st s_gen false 5 7 (sig_ix (ext_sig true)) (subs [E; S; p; W; x]).
Definition Vj w j := ext_head st true (v 0) (v 1) (v 2) (v w) (v j).
Definition Elift := ctx_of [star; star; ob 0 1; star; star; ob 3 4; star; ob 6 4; ob 6 1; hom (Vj 6 8) (v 3);
  eqv (hom (Vj 6 8) (v 4)) (comp (Vj 6 8) (v 3) (v 9) (v 4) (v 5)) (comp (Vj 6 8) (v 6) (ccd (v 0) (v 1) (v 2) (v 6) (v 8)) (v 4) (v 7))].
Definition Lifts G H g := last_at s_form 6 6 Elift [Sph; NN; pS; G; H; g].
(* G × ℕ and gap(g), which sends (x, j) to the point g x with the constant sphere at x *)
Definition GN G := prodAt G NN.
Definition gap G H g : Tm :=
  let W := GN G in let x := mp W G (last_at s_gen 2 3 Eprod [G; NN]) in let j := last_at s_gen 2 4 Eprod [G; NN] in
  let gm := mp G H g in let c := mp (ext_head st true Sph NN pS W j) W (ccd Sph NN pS W j) in
  last_at s_lift 6 6 Elift [Sph; NN; pS; G; H; g; W; tm (cmp x gm); j; tm (cmp c x); pf (assoc c x gm)].

(* Q *)
Definition fst_at (x N p : Tm) := comp (src [x; D1]) x (m1at x) N p.
Definition Eq := ctx_of [star; star; ob 0 1; ob 1 1; star; ob 4 1; ob 0 4; eqv (ob 0 1) (comp (v 0) (v 4) (v 6) (v 1) (v 5)) (v 2);
  hom (src [v 4; D1]) (v 4); eqv (hom (src [v 4; D1]) (v 1)) (comp (src [v 4; D1]) (v 4) (v 8) (v 1) (v 5)) (comp (src [v 4; D1]) (v 1) (fst_at (v 4) (v 1) (v 5)) (v 1) (v 3))].
Definition QQ := first_at s_form 4 4 Eq [Top; NN; zero; suc].
Definition pQ := first_at s_gen 4 5 Eq [Top; NN; zero; suc].
(* [Q, X] over Q N p X, and Cube *)
Definition Ecub := ctx_of [star; star; ob 0 1; star; star; ob 4 1; hom (Vj 4 5) (v 3)].
Definition cub i X := last_at (if Nat.eqb i 4 then s_form else s_gen) 4 i Ecub [QQ; NN; pQ; X].
Definition QX X := cub 4 X.
Definition Qf X Y f := last_at s_lift 4 4 Ecub [QQ; NN; pQ; Y; QX X; cub 5 X; comp (ext_head st true QQ NN pQ (QX X) (cub 5 X)) X (cub 6 X) Y f].
Definition Cube X := Core (QX X).
Definition Cubef X Y f := Coref (QX X) (QX Y) (Qf X Y f).

(* Im(a): 0 G, 1 H, 2 a : G → H, then 3 M, 4 p, 5 η, 6 o_η : η ; p ≡ a, 7 t, 8 o_t : t ▹ p ≡ the cell of the pullback *)
Definition Eimage := let P := pull st (v 3) (v 1) (v 4) (v 3) (v 4) in
  let up := p_up st (v 3) (v 1) (v 4) (v 3) (v 4) in let down := p_down st (v 3) (v 1) (v 4) (v 3) (v 4) in
  ctx_of [star; star; ob 0 1; star; ob 3 1; ob 0 3; eqv (ob 0 1) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (v 2);
    eqv (hom P (v 3)) up down;
    eqv (eqv (hom P (v 1)) (comp P (v 3) up (v 1) (v 4)) (comp P (v 3) down (v 1) (v 4)))
      (whisk_at cell false [false] [P; v 3; v 1; v 4] [(up, down)] (v 7)) (p_cell st (v 3) (v 1) (v 4) (v 3) (v 4))].
Definition im i (G H a : Tm) := first_at (if Nat.eqb i 3 then s_form else s_gen) 3 i Eimage [G; H; a].
Definition Im := im 3.

(* The rule *)
Definition ImG G H g := Im (GN G) (Lifts G H g) (gap G H g).
Definition toG G H g := im 4 (GN G) (Lifts G H g) (gap G H g).
Definition inv_premise (A B t : Tm) : Ctx := ctx_of [star; star; ob 0 1; eqv star A B; eqv (hom A B) (arrow_of cell star A B (v 3)) t].
Definition fill_arity : Ctx := let X := Cube (v 0) in let Y := Cube (v 1) in let f := Cubef (v 0) (v 1) (v 2) in
  inv_premise (ImG X Y f) (Lifts X Y f) (toG X Y f).
Context (self : fill_name -> K).
Definition fill_at (k : fill_name) (l : list Tm) : Tm := former (self k) d_nil (subs l).
Definition fill_type (k : fill_name) : Ty := match k with
  | fill_c => eqv star (v 0) (v 1)
  | fill_d => eqv (ob 0 1) (arrow_of cell star (v 0) (v 1) (fill_at fill_c (map v (seq 0 5)))) (v 2) end.
Definition fill_rows (k : fill_name) (ix : Data K) : option (row K) :=
  match ix with d_nil => Some {| premises := []; arity := fill_arity; result := fill_type k |} | _ => None end.
End Terms.
