(* Descent (spec/kernel-summary.md §7; notes/descent-is-effectivity.md, notes/descent-one-rule.md)
   as rows of operation symbols: one rule, (effective), with two cases, for the cocartesian
   fibrations of Core/FibData.v. It says that a family glued from families on the pieces of a
   base is a family, and that its restrictions to the pieces are the given ones.

     T   base S                    data                                  glued object G
     ≡   B ⊔_A C, for j : A → B    F_B : Fib(B), F_C : Fib(C),           E_B ⊔ E_C, along j*E_B → E_B
         and k : A → C             h : j*E_B → k*E_C over A, invertible  and h followed by k*E_C → E_C
     →   A ⊗ I                     F₀, F₁ : Fib(A),                      q*E₀ ⊔ E₁, along the end 1 of
                                   any h : E₀ → E₁ over A                q*E₀ and h; q : A ⊗ I → A

   Composites are in the order of the arrows, f ; g. All maps are written out:
   - [push], the pseudo pushout: the first structure with two legs and a cell of type ≡;
   - [cyl], the cylinder A ⊗ I: the first structure with ι₀, ι₁ and a cell ι₀ → ι₁;
   - [pull], base change i*E: the last structure (e, x, c : e ; p ≡ x ; i);
   - the map G → S and the maps from the given totals to the restrictions of G.
   The types ([glued_type]) are the same function of S, G, the map and the two pieces in both
   cases: the data of a fibration for G → S, and an inverse of each of the two maps. An inverse
   of a map m : U → V is two entries, d : U ≡ V and |d| ≡ m. A rule whose type is a telescope is
   a list of symbols, each of whose types may contain the ones before it. The case T is part of
   the name of a symbol, so one case can be replaced with no change to the other.

   Not here: (universal), which is derived (notes/descent-is-effectivity.md §§0–2); its map at ≡
   is [can]. That the arrows e → h(e) of G at → are lifts, so that the transport of G is h, and
   the rule for cartesian families, which are derived too. The cylinder is the first structure
   itself; that it is the universal multimap from (A, I) is not used here.
   The rows are assumptions: nothing in this file says that they are sound. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Maps Core.Definitions Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData.
Import ListNotations.

Inductive glue_type := t_eqv | t_arr.
Record desc_name := mk_desc { d_glue : glue_type; d_part : nat }.
Definition glue_eqb a b := match a, b with t_eqv, t_eqv | t_arr, t_arr => true | _, _ => false end.
Definition desc_eqb a b := glue_eqb (d_glue a) (d_glue b) && Nat.eqb (d_part a) (d_part b).
Lemma desc_eqb_sound a b : desc_eqb a b = true -> a = b.
Proof. destruct a as [g n], b as [g' n']. unfold desc_eqb. cbn. rewrite andb_true_iff, Nat.eqb_eq. intros [f ->]. destruct g, g'; try discriminate; reflexivity. Qed.

Section Desc.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (sym : desc_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K).
Local Notation v := (@var K).

(* ≡-cells between maps a → b, and composites with them *)
Definition ceq (a b : Tm) (f g : Tm) : Ty := eqv (hom a b) f g.
Definition then2 (a b f g h q r : Tm) : Tm :=
  under cell [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5)] (ob 0 1) (v 2) (v 5) [a; b; f; g; q; h; r].
Definition back2 (a b f g q : Tm) : Tm := under cell [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (ob 0 1) (v 3) (v 2) [a; b; f; g; q].
(* q : f ≡ g gives f ; h ≡ g ; h and h ; f ≡ h ; g *)
Definition after (a b f g q c h : Tm) : Tm :=
  under cell [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); star; ob 1 5] (ob 0 5) (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) [a; b; f; g; q; c; h].
Definition before (a b h c f g q : Tm) : Tm :=
  under cell [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) [a; b; h; c; f; g; q].
(* (f ; g) ; h ≡ f ; (g ; h) *)
Definition assoc3 (a b f c g d h : Tm) : Tm :=
  under cell [star; star; ob 0 1; star; ob 1 3; star; ob 3 5] (ob 0 5)
    (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6))) [a; b; f; c; g; d; h].
(* A chain f₀ ≡ f₁ ≡ … of cells between maps a → b, each step with its end *)
Fixpoint chain (a b f g : Tm) (q : Tm) (steps : list (Tm * Tm)) : Tm :=
  match steps with [] => q | (h, r) :: more => chain a b f h (then2 a b f g h q r) more end.
(* Two squares side by side: from x ; l ≡ y ; j and l′ : e ; p ≡ l ; i,
   (x ; e) ; p ≡ y ; (j ; i). Here x : W → U, e : U → E, p : E → S, l : U → B, i : B → S, y : W → A, j : A → B. *)
Definition beside (W U E S B A x e p l i y j sq1 sq2 : Tm) : Tm :=
  let f0 := comp W E (comp W U x E e) S p in let f1 := comp W U x S (comp U E e S p) in let f2 := comp W U x S (comp U B l S i) in
  let f3 := comp W B (comp W U x B l) S i in let f4 := comp W B (comp W A y B j) S i in let f5 := comp W A y S (comp A B j S i) in
  chain W S f0 f1 (assoc3 W U x E e S p)
    [(f2, before W U x S (comp U E e S p) (comp U B l S i) sq2); (f3, back2 W S f3 f2 (assoc3 W U x B l S i));
     (f4, after W B (comp W U x B l) (comp W A y B j) sq1 S i); (f5, assoc3 W A y B j S i)].

(* The pseudo pushout of j : A → B and k : A → C *)
Definition push_sig : Ctx := ctx_of
  [star; star; star; ob 0 1; ob 0 2; star; ob 1 5; ob 2 5; eqv (ob 0 5) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) (comp (v 0) (v 2) (v 4) (v 5) (v 7))].
Definition push_head k_ i (s : list Tm) : Tm := at_head st k_ true 5 i (sig_ix push_sig) (subs s).
Section Push.
Context (A B C j k : Tm).
Definition push : Tm := push_head s_form 5 [A; B; C; j; k].
Definition in_l : Tm := push_head s_gen 6 [A; B; C; j; k].
Definition in_r : Tm := push_head s_gen 7 [A; B; C; j; k].
Definition glue : Tm := push_head s_gen 8 [A; B; C; j; k].
Section Rec.
Context (X f g c : Tm).
Definition rec : Tm := push_head s_lift 5 [A; B; C; j; k; X; f; g; c].
(* ι_B ; rec ≡ f and ι_C ; rec ≡ g. The signatures here have no extended carrier, so the
   test for equal heads that Structures.v takes is not needed: `fun _ _ => false` gives the
   same terms as the kernel's. With it no head is a multimap head either, so the multimap
   heads that Structures.v takes are never compared and any function serves. *)
Definition rec_l : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) true 5 6 (sig_ix push_sig) (subs [A; B; C; j; k; X; f; g; c]).
Definition rec_r : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) true 5 7 (sig_ix push_sig) (subs [A; B; C; j; k; X; f; g; c]).
End Rec.
End Push.

(* Base change of p : E → S along i : A → S *)
Definition pull_sig : Ctx := ctx_of
  [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3; eqv (ob 5 1) (comp (v 5) (v 0) (v 6) (v 1) (v 2)) (comp (v 5) (v 3) (v 7) (v 1) (v 4))].
Definition pull_head k_ i (s : list Tm) : Tm := at_head st k_ false 5 i (sig_ix pull_sig) (subs s).
Section Pull.
Context (E S p A i : Tm).
Definition pull : Tm := pull_head s_form 5 [E; S; p; A; i].
Definition p_up : Tm := pull_head s_gen 6 [E; S; p; A; i].
Definition p_down : Tm := pull_head s_gen 7 [E; S; p; A; i].
Definition p_cell : Tm := pull_head s_gen 8 [E; S; p; A; i].
Section Pair.
Context (W e x c : Tm).
Definition pair_ : Tm := pull_head s_lift 5 [E; S; p; A; i; W; e; x; c].
(* e ≡ pair ; up and x ≡ pair ; down *)
Definition pair_up : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) false 5 6 (sig_ix pull_sig) (subs [E; S; p; A; i; W; e; x; c]).
Definition pair_down : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) false 5 7 (sig_ix pull_sig) (subs [E; S; p; A; i; W; e; x; c]).
End Pair.
End Pull.

(* An inverse of m : U → V, as two types; the second is over an element of the first *)
Definition inverse1 (U V_ : Tm) : Ty := eqv star U V_.
Definition inverse2 (U V_ m d : Tm) : Ty := eqv (hom U V_) (arrow_of cell star U V_ d) m.

Section Base.
Context (A B C j k : Tm).
Let S := push A B C j k. Let iB := in_l A B C j k. Let iC := in_r A B C j k. Let c := glue A B C j k.
(* The total L(h) of a map h between the restrictions to A *)
Section Total.
Context (EB pB EC pC h s : Tm).
Definition res_l : Tm := pull EB B pB A j.
Definition res_r : Tm := pull EC C pC A k.
Let U := res_l. Let V_ := res_r.
Let up_l := p_up EB B pB A j. Let dn_l := p_down EB B pB A j. Let up_r := p_up EC C pC A k. Let dn_r := p_down EC C pC A k.
(* h followed by k*E_C → E_C *)
Definition leg : Tm := comp U V_ h EC up_r.
Definition total : Tm := push U EB EC up_l leg.
(* leg lies over k: leg ; p_C ≡ dn_l ; k, for s : h ; dn_r ≡ dn_l *)
Definition leg_over : Tm :=
  let f0 := comp U EC leg C pC in let f1 := comp U V_ h C (comp V_ EC up_r C pC) in let f2 := comp U V_ h C (comp V_ A dn_r C k) in
  let f3 := comp U A (comp U V_ h A dn_r) C k in let f4 := comp U A dn_l C k in
  chain U C f0 f1 (assoc3 U V_ h EC up_r C pC)
    [(f2, before U V_ h C (comp V_ EC up_r C pC) (comp V_ A dn_r C k) (p_cell EC C pC A k)); (f3, back2 U C f3 f2 (assoc3 U V_ h A dn_r C k)); (f4, after U A (comp U V_ h A dn_r) dn_l s C k)].
(* up_l ; (p_B ; ι_B) ≡ leg ; (p_C ; ι_C) *)
Definition total_cell : Tm :=
  let side x E_ e X_ p i := comp x X_ (comp x E_ e X_ p) S i in
  let f0 := comp U EB up_l S (comp EB B pB S iB) in let f1 := side U EB up_l B pB iB in let f2 := comp U B (comp U A dn_l B j) S iB in
  let f3 := comp U A dn_l S (comp A B j S iB) in let f4 := comp U A dn_l S (comp A C k S iC) in let f5 := comp U C (comp U A dn_l C k) S iC in
  let f6 := side U EC leg C pC iC in let f7 := comp U EC leg S (comp EC C pC S iC) in
  chain U S f0 f1 (back2 U S f1 f0 (assoc3 U EB up_l B pB S iB))
    [(f2, after U B (comp U EB up_l B pB) (comp U A dn_l B j) (p_cell EB B pB A j) S iB); (f3, assoc3 U A dn_l B j S iB);
     (f4, before U A dn_l S (comp A B j S iB) (comp A C k S iC) c); (f5, back2 U S f5 f4 (assoc3 U A dn_l C k S iC));
     (f6, after U C (comp U A dn_l C k) (comp U EC leg C pC) (back2 U C (comp U EC leg C pC) (comp U A dn_l C k) leg_over) S iC); (f7, assoc3 U EC leg C pC S iC)].
Definition total_map : Tm := rec U EB EC up_l leg S (comp EB B pB S iB) (comp EC C pC S iC) total_cell.
(* E_B → ι_B*L(h) and E_C → ι_C*L(h) *)
Definition end_l : Tm := pair_ total S total_map B iB EB (in_l U EB EC up_l leg) pB (rec_l U EB EC up_l leg S (comp EB B pB S iB) (comp EC C pC S iC) total_cell).
Definition end_r : Tm := pair_ total S total_map C iC EC (in_r U EB EC up_l leg) pC (rec_r U EB EC up_l leg S (comp EB B pB S iB) (comp EC C pC S iC) total_cell).
End Total.

(* (universal): over p : E → S *)
Section Universal.
Context (E p : Tm).
Let EB := pull E S p B iB. Let pB := p_down E S p B iB. Let eB := p_up E S p B iB.
Let EC := pull E S p C iC. Let pC := p_down E S p C iC. Let eC := p_up E S p C iC.
Let U := res_l EB pB. Let V_ := res_r EC pC. Let up := p_up EB B pB A j. Let dn := p_down EB B pB A j.
Let pt := comp U EB up E eB.
(* The point of E, the point of A followed by k, and the cell between them *)
Definition to_EC_cell : Tm :=
  let g := comp U A dn C k in
  chain U S (comp U E pt S p) (comp U A dn S (comp A B j S iB)) (beside U EB E S B A up eB p pB iB dn j (p_cell EB B pB A j) (p_cell E S p B iB))
    [(comp U A dn S (comp A C k S iC), before U A dn S (comp A B j S iB) (comp A C k S iC) c);
     (comp U C g S iC, back2 U S (comp U C g S iC) (comp U A dn S (comp A C k S iC)) (assoc3 U A dn C k S iC))].
Definition to_EC : Tm := pair_ E S p C iC U pt (comp U A dn C k) to_EC_cell.
Definition same_point : Tm :=
  pair_ EC C pC A k U to_EC dn (back2 U C (comp U A dn C k) (comp U EC to_EC C pC) (pair_down E S p C iC U pt (comp U A dn C k) to_EC_cell)).
Definition can_cell : Tm :=
  let lg := comp U V_ same_point EC (p_up EC C pC A k) in
  then2 U E pt (comp U EC to_EC E eC) (comp U EC lg E eC) (pair_up E S p C iC U pt (comp U A dn C k) to_EC_cell)
    (after U EC to_EC lg (pair_up EC C pC A k U to_EC dn (back2 U C (comp U A dn C k) (comp U EC to_EC C pC) (pair_down E S p C iC U pt (comp U A dn C k) to_EC_cell))) E eC).
Definition can_from : Tm := total EB pB EC pC same_point.
Definition can : Tm := rec U EB EC up (leg EB pB EC pC same_point) E eB eC can_cell.
End Universal.
End Base.


(* The cylinder A ⊗ I *)
Definition cyl_sig : Ctx := ctx_of [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3)].
Definition cyl_head k_ i (s : list Tm) : Tm := at_head st k_ true 1 i (sig_ix cyl_sig) (subs s).
Definition one_ (a : Tm) : Tm := unit_ star a.
Section Cylinder.
Context (A : Tm).
Definition cyl : Tm := cyl_head s_form 1 [A].
Definition end0 : Tm := cyl_head s_gen 2 [A].
Definition end1 : Tm := cyl_head s_gen 3 [A].
(* q : A ⊗ I → A, with ι₀ ; q ≡ 1 and ι₁ ; q ≡ 1 *)
Let args : list Tm := [A; A; one_ A; one_ A; unit_ (hom A A) (one_ A)].
Definition flat : Tm := cyl_head s_lift 1 args.
Definition flat0 : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) true 1 2 (sig_ix cyl_sig) (subs args).
Definition flat1 : Tm := usual_lift_cell_at st cell (fun _ _ => false) (fun _ => st (mk_st s_form true 0 0)) true 1 3 (sig_ix cyl_sig) (subs args).
(* For p : E → A, the map E → q*E at an end: (1, p ; ι, 1 ; p ≡ (p ; ι) ; q) *)
Section End.
Context (E p : Tm) (i i_flat : Tm).
Let S := cyl.
Definition to_end_cell : Tm :=
  let f1 := comp E A p A (one_ A) in let f2 := comp E A p A (comp A S i A flat) in let f3 := comp E S (comp E A p S i) A flat in
  chain E A (comp E E (one_ E) A p) f1
    (under cell [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (one_ (v 0)) (v 1) (v 2)) (comp (v 0) (v 1) (v 2) (v 1) (one_ (v 1))) [E; A; p])
    [(f2, before E A p A (one_ A) (comp A S i A flat) (back2 A A (comp A S i A flat) (one_ A) i_flat)); (f3, back2 E A f3 f2 (assoc3 E A p S i A flat))].
Definition to_end : Tm := pair_ E A p S flat E (one_ E) (comp E A p S i) to_end_cell.
Definition to_end_down : Tm := pair_down E A p S flat E (one_ E) (comp E A p S i) to_end_cell.
End End.
Section Glue.
Context (E0 p0 E1 p1 h s : Tm).
Definition fam : Tm := pull E0 A p0 cyl flat.
Definition fam_down : Tm := p_down E0 A p0 cyl flat.
Definition e0 : Tm := to_end E0 p0 end0 flat0.
Definition e1 : Tm := to_end E0 p0 end1 flat1.
Definition glued : Tm := push E0 fam E1 e1 h.
(* e₁ ; down ≡ p₀ ; ι₁ ≡ (h ; p₁) ; ι₁ ≡ h ; (p₁ ; ι₁) *)
Definition glued_cell : Tm :=
  let f0 := comp E0 fam e1 cyl fam_down in let f1 := comp E0 A p0 cyl end1 in let hp := comp E0 E1 h A p1 in
  chain E0 cyl f0 f1 (back2 E0 cyl f1 f0 (to_end_down E0 p0 end1 flat1))
    [(comp E0 A hp cyl end1, after E0 A p0 hp (back2 E0 A hp p0 s) cyl end1); (comp E0 E1 h cyl (comp E1 A p1 cyl end1), assoc3 E0 E1 h A p1 cyl end1)].
Let rec_args (F : Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm) : Tm := F E0 fam E1 e1 h cyl fam_down (comp E1 A p1 cyl end1) glued_cell.
Definition glued_map : Tm := rec_args rec.
(* (e₀ ; leg) ; G → S ≡ e₀ ; down ≡ p₀ ; ι₀ *)
Definition at0_cell : Tm :=
  let leg0 := in_l E0 fam E1 e1 h in
  let f0 := comp E0 glued (comp E0 fam e0 glued leg0) cyl glued_map in let f1 := comp E0 fam e0 cyl (comp fam glued leg0 cyl glued_map) in let f2 := comp E0 fam e0 cyl fam_down in
  let f3 := comp E0 A p0 cyl end0 in
  chain E0 cyl f0 f1 (assoc3 E0 fam e0 glued leg0 cyl glued_map)
    [(f2, before E0 fam e0 cyl (comp fam glued leg0 cyl glued_map) fam_down (rec_args rec_l)); (f3, back2 E0 cyl f3 f2 (to_end_down E0 p0 end0 flat0))].
(* E₀ → ι₀*G and E₁ → ι₁*G *)
Definition at0 : Tm := pair_ glued cyl glued_map A end0 E0 (comp E0 fam e0 glued (in_l E0 fam E1 e1 h)) p0 at0_cell.
Definition at1 : Tm := pair_ glued cyl glued_map A end1 E1 (in_r E0 fam E1 e1 h) p1 (rec_args rec_r).
End Glue.
End Cylinder.

(* The arities. At ≡: A, B, C, j, k, F_B (5–12), F_C (13–20), h, s : h over A, and an inverse of h *)
Definition base : Ctx := ctx_of [star; star; star; ob 0 1; ob 0 2].
Definition eqv_ends : Ctx := fib_ctx st cell (fib_ctx st cell base (v 1)) (v 2).
Definition eqv_ctx : Ctx :=
  let U := res_l (v 0) (v 1) (v 3) (v 5) (v 6) in let V_ := res_r (v 0) (v 2) (v 4) (v 13) (v 14) in
  extend (extend (extend (extend eqv_ends (hom U V_)) (ceq U (v 0) (comp U V_ (v 21) (v 0) (p_down (v 13) (v 2) (v 14) (v 0) (v 4))) (p_down (v 5) (v 1) (v 6) (v 0) (v 3))))
    (inverse1 U V_)) (inverse2 U V_ (v 21) (v 23)).
(* At →: A, F₀ (1–8), F₁ (9–16), h, s : h over A *)
Definition arr_ends : Ctx := fib_ctx st cell (fib_ctx st cell (ctx_of [star]) (v 0)) (v 0).
Definition arr_ctx : Ctx := extend (extend arr_ends (ob 1 9)) (ceq (v 1) (v 0) (comp (v 1) (v 9) (v 17) (v 0) (v 10)) (v 2)).

(* What a case of the rule consists of: its arity, S, G, the map G → S, and for each of the two
   pieces the total E, the base B, i : B → S and the map E → i*G *)
Record piece := { pc_total : Tm; pc_base : Tm; pc_in : Tm; pc_map : Tm }.
Record gluing := { g_ctx : Ctx; g_base : Tm; g_total : Tm; g_map : Tm; g_left : piece; g_right : piece }.
Definition eqv_gluing : gluing :=
  let on (F : Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm) := F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 13) (v 14) (v 21) in
  let on' (F : Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm) := on (fun A B C j k EB pB EC pC h => F A B C j k EB pB EC pC h (v 22)) in
  {| g_ctx := eqv_ctx; g_base := push (v 0) (v 1) (v 2) (v 3) (v 4); g_total := on total; g_map := on' total_map;
     g_left := {| pc_total := v 5; pc_base := v 1; pc_in := in_l (v 0) (v 1) (v 2) (v 3) (v 4); pc_map := on' end_l |};
     g_right := {| pc_total := v 13; pc_base := v 2; pc_in := in_r (v 0) (v 1) (v 2) (v 3) (v 4); pc_map := on' end_r |} |}.
Definition arr_gluing : gluing :=
  let on (F : Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm -> Tm) := F (v 0) (v 1) (v 2) (v 9) (v 10) (v 17) (v 18) in
  {| g_ctx := arr_ctx; g_base := cyl (v 0); g_total := glued (v 0) (v 1) (v 2) (v 9) (v 17); g_map := on glued_map;
     g_left := {| pc_total := v 1; pc_base := v 0; pc_in := end0 (v 0); pc_map := on at0 |};
     g_right := {| pc_total := v 9; pc_base := v 0; pc_in := end1 (v 0); pc_map := on at1 |} |}.
Definition gluing_of (T : glue_type) : gluing := match T with t_eqv => eqv_gluing | t_arr => arr_gluing end.

(* The types: parts 0–5 are the entries of Fib(S) after E and p, at G and its map to S;
   6 and 7 an inverse of the map from the left piece, 8 and 9 one from the right piece *)
Definition symbol T i : Tm := former (sym (mk_desc T i)) d_nil (ids (len (g_ctx (gluing_of T)))).
Definition restrict (g : gluing) (c : piece) : Tm := pull (g_total g) (g_base g) (g_map g) (pc_base c) (pc_in c).
(* The entries of Fib(S) after E and p, at G, its map to S and the symbols before i *)
Fixpoint fib_args T (i : nat) : Sub K :=
  match i with 0 => let g := gluing_of T in subs [g_base g; g_total g; g_map g] | S i => sub_extend (fib_args T i) (symbol T i) end.
Definition glued_type T (i : nat) : option Ty :=
  let g := gluing_of T in let e := symbol T in let l := g_left g in let r := g_right g in
  if Nat.ltb i 6 then option_map (fun A => subst_ty A (fib_args T i)) (lookup (fib st cell) (3 + i))
  else match i with
  | 6 => Some (inverse1 (pc_total l) (restrict g l))
  | 7 => Some (inverse2 (pc_total l) (restrict g l) (pc_map l) (e 6))
  | 8 => Some (inverse1 (pc_total r) (restrict g r))
  | 9 => Some (inverse2 (pc_total r) (restrict g r) (pc_map r) (e 8))
  | _ => None end.
Definition desc_rows (b : desc_name) (ix : Data K) : option (row K) :=
  match ix with
  | d_nil => option_map (fun A => let G := g_ctx (gluing_of (d_glue b)) in {| premises := [is_ctx G]; arity := G; result := A |}) (glued_type (d_glue b) (d_part b))
  | _ => None end.

(* The rows are well formed, in a table in which the contexts of Core/FibData.v and the data of
   the two gluings are. For parts 0–5 this is by substitution into the context of a fibration. *)
Section Rows.
Context (T : table K).
Hypothesis rows : forall d, term_rows K T (sym d) d_nil = desc_rows d d_nil.
Hypothesis fib_typed : ok_ctx K T (fib st cell).
Definition gluing_typed (g : gluing) : Type :=
  ok_ctx K T (g_ctx g) * ok_tm K T (g_ctx g) (g_base g) star * ok_tm K T (g_ctx g) (g_total g) star * ok_tm K T (g_ctx g) (g_map g) (hom (g_total g) (g_base g)).
Lemma take_ok n (G : Ctx) : ok_ctx K T G -> ok_ctx K T (take n G).
Proof. intros w. induction w as [|G A w IH t]; cbn [take]; [constructor|]. destruct (Nat.leb (len (extend G A)) n); [now constructor|exact IH]. Qed.
Lemma take_next n (G : Ctx) A : lookup G n = Some A -> take (S n) G = extend (take n G) A.
Proof.
  induction G as [|G IH B]; [discriminate|]. cbn [lookup take len]. intros found. destruct (Nat.eqb_spec n (len G)) as [->|other].
  - injection found as ->. rewrite Nat.leb_refl. replace (Nat.leb (S (len G)) (len G)) with false by (symmetry; apply Nat.leb_gt; lia). now rewrite take_all by lia.
  - assert (n < len G) by exact (lookup_below G n A found). replace (Nat.leb (S (len G)) (S n)) with false by (symmetry; apply Nat.leb_gt; lia). replace (Nat.leb (S (len G)) n) with false by (symmetry; apply Nat.leb_gt; lia). auto.
Qed.
Lemma fib_len : len (fib st cell) = 9. Proof. reflexivity. Qed.
(* A symbol has its type over its arity, once the type is well formed *)
Lemma symbol_ok t i A : ok_ctx K T (g_ctx (gluing_of t)) -> glued_type t i = Some A -> ok_ty K T (g_ctx (gluing_of t)) A -> ok_tm K T (g_ctx (gluing_of t)) (symbol t i) A.
Proof.
  intros w found dA. unfold symbol. eapply (by_row T); [rewrite rows; unfold desc_rows; cbn [d_glue d_part]; rewrite found; reflexivity|..]; cbn [arity result premises].
  - exact dA.
  - exact w.
  - repeat constructor. exact w.
  - now apply ids_into.
  - apply (proj1 (subst_ids _)).
Qed.
Lemma fib_type_ok t i A : gluing_typed (gluing_of t) -> i < 6 -> lookup (fib st cell) (3 + i) = Some A ->
  ok_sub K T (g_ctx (gluing_of t)) (fib_args t i) (take (3 + i) (fib st cell)) -> ok_ty K T (g_ctx (gluing_of t)) (subst_ty A (fib_args t i)).
Proof.
  intros [[[w _] _] _] lt found args. pose proof (take_ok (S (3 + i)) _ fib_typed) as w1. rewrite (take_next _ _ _ found) in w1. inversion w1 as [|? ? w2 t2]; subst.
  exact (ty_subst K T _ _ _ args (ctx_scope K T _ w2) _ t2).
Qed.
Theorem fib_args_ok t : gluing_typed (gluing_of t) -> forall i, i <= 6 -> ok_sub K T (g_ctx (gluing_of t)) (fib_args t i) (take (3 + i) (fib st cell)).
Proof.
  intros g. induction i as [|i IH]; intros le.
  - destruct g as [[[w b] e] m]. cbn [fib_args]. change (take (3 + 0) (fib st cell)) with (extend (extend (extend (@empty K) star) star) (ob 1 0)). constructor; [constructor; [constructor; [constructor|exact b]|exact e]|exact m].
  - specialize (IH ltac:(lia)). destruct (lookup (fib st cell) (3 + i)) as [A|] eqn:found.
    + change (3 + S i) with (S (3 + i)). rewrite (take_next _ _ _ found). cbn [fib_args]. constructor; [exact IH|]. pose proof (fib_type_ok t i A g ltac:(lia) found IH) as dA.
      apply symbol_ok; [exact (fst (fst (fst g)))| |exact dA]. unfold glued_type. replace (Nat.ltb i 6) with true by (symmetry; apply Nat.ltb_lt; lia). now rewrite found.
    + exfalso. do 6 (destruct i as [|i]; [discriminate found|]). lia.
Qed.
(* So a part i < 6 has a type, and it is well formed *)
Theorem fib_part_ok t i : gluing_typed (gluing_of t) -> i < 6 -> { A & (glued_type t i = Some A) * ok_ty K T (g_ctx (gluing_of t)) A }%type.
Proof.
  intros g lt. destruct (lookup (fib st cell) (3 + i)) as [A|] eqn:found.
  - exists (subst_ty A (fib_args t i)). split; [unfold glued_type; replace (Nat.ltb i 6) with true by (symmetry; apply Nat.ltb_lt; lia); now rewrite found|].
    apply fib_type_ok; auto. apply fib_args_ok; auto. lia.
  - exfalso. do 6 (destruct i as [|i]; [discriminate found|]). lia.
Qed.
End Rows.
End Desc.

(* Unfolding definitions does not change a row of descent. A row has no data, so its arity and
   its type are closed; in a table that has a row for every head in them, at every depth, the
   map fixes them (Core/Telescope.v, [rooted_fixed]). That condition is a computation, of
   [whole] below. Parts 0–5 are again by substitution into the context of a fibration. *)
Section Natural.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (sym : desc_name -> K) (T : table K).
Hypothesis rows : forall d, term_rows K T (sym d) d_nil = desc_rows st cell sym d d_nil.
Local Notation glued_type := (glued_type st cell sym). Local Notation gluing_of := (gluing_of st cell).
Lemma rooted_lookup G i A : rooted_ctx T G = true -> lookup G i = Some A -> rooted_ty T A = true.
Proof. induction G as [|G IH B]; [discriminate|]. cbn [rooted_ctx lookup]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb i (len G)); [now intros [= <-]|now apply IH]. Qed.
Lemma rooted_ids n : rooted_sub T (ids n) = true. Proof. induction n; cbn; [reflexivity|]. now rewrite IHn. Qed.
Definition whole t : bool := let g := gluing_of t in
  rooted_ctx T (g_ctx g) && (rooted_tm T (g_base g) && (rooted_tm T (g_total g) && (rooted_tm T (g_map g) &&
  forallb (fun i => match glued_type t i with Some A => rooted_ty T A | None => true end) [6; 7; 8; 9]))).
Lemma symbol_rooted t i A : glued_type t i = Some A -> rooted_tm T (symbol st cell sym t i) = true.
Proof. intros e. unfold symbol. cbn [rooted_tm]. rewrite rows. unfold desc_rows. cbn [d_glue d_part]. rewrite e. cbn [option_map arity rooted_data]. now rewrite ids_len, Nat.eqb_refl, rooted_ids. Qed.
Lemma fib_args_rooted t : whole t = true -> forall i, i <= 6 -> rooted_sub T (fib_args st cell sym t i) = true.
Proof.
  intros w. unfold whole in w. do 4 (apply andb_true_iff in w as [? w]). induction i as [|i IH]; intros le.
  - cbn. now repeat (apply andb_true_iff; split).
  - cbn [fib_args rooted_sub]. rewrite IH by lia. destruct (lookup (fib st cell) (3 + i)) as [A|] eqn:found.
    + eapply symbol_rooted. unfold Desc.glued_type. replace (Nat.ltb i 6) with true by (symmetry; apply Nat.ltb_lt; lia). now rewrite found.
    + exfalso. do 6 (destruct i as [|i]; [discriminate found|]). lia.
Qed.
Lemma type_rooted t i A : rooted_ctx T (fib st cell) = true -> whole t = true -> glued_type t i = Some A -> rooted_ty T A = true.
Proof.
  intros f w e. destruct (Nat.ltb_spec i 6) as [lt|le].
  - unfold Desc.glued_type in e. replace (Nat.ltb i 6) with true in e by (symmetry; apply Nat.ltb_lt; lia).
    destruct (lookup (fib st cell) (3 + i)) as [B|] eqn:found; [|discriminate]. injection e as <-. apply (proj1 (rooted_subst T)); [now apply (rooted_lookup (fib st cell) (3 + i))|apply fib_args_rooted; [exact w|lia]].
  - unfold whole in w. do 4 (apply andb_true_iff in w as [_ w]). rewrite forallb_forall in w. specialize (w i).
    destruct (Nat.leb_spec i 9) as [le'|gt]; [rewrite e in w; apply w; cbn; lia|]. do 10 (destruct i as [|i]; [lia|]). discriminate e.
Qed.
Theorem desc_natural defs d ix r : rooted_ctx T (fib st cell) = true -> whole (d_glue d) = true -> separate T defs ->
  desc_rows st cell sym d ix = Some r -> desc_rows st cell sym d (map_data (unfold T defs) ix) = Some (map_row (unfold T defs) r).
Proof.
  intros f w apart found. destruct ix; try discriminate. cbn [map_data]. rewrite found.
  unfold desc_rows in found. destruct (glued_type (d_glue d) (d_part d)) as [A|] eqn:e; [|discriminate]. cbn [option_map] in found. injection found as <-.
  destruct (rooted_fixed T defs apart) as [ty [_ [cx _]]]. unfold map_row. cbn [arity result premises map map_premise].
  unfold whole in w. pose proof w as w'. apply andb_true_iff in w' as [a _]. now rewrite (cx _ a), (ty _ (type_rooted _ _ _ f w e)).
Qed.
End Natural.
