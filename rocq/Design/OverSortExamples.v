(* Signatures over ⋆ that are accepted and refused, and the first rows, for Design/OverSort.v.
   All are checked by computation in its table, with the checker of Design/Remembering.v. The larger rows are in
   Design/OverSortRows.v and Design/OverSortMoreRows.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Core.TopGroupoid Design.OverSort Design.Remembering.
Import ListNotations.
Local Notation v := (@var name).
(* 1. Writing signatures *)
Definition top0 : Tm name := CarrierData.top n_st.
Definition over_star_ (E : Ctx name) := fib_ctx n_st n_cell (extend E star) (v (len E)).
Definition op_ (E : Ctx name) x (S_ W pw : Tm name) := let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ (v j) in
  fold_left extend [arr star S_ X; arr star W e; eqv (arr star W X) (comp W e (v (1 + j)) X p) (comp W S_ pw X (v j)); inverse1 W P;
    inverse2 n_cell W P (pair_ n_st e X p S_ (v j) W (v (1 + j)) pw (v (2 + j))) (v (3 + j))] E.
(* r : z → z (or z ≡ z) over the identity, for z : S → X. For z ≡ z the identity is given by the cell refl of objects. With around
   the cell over X goes once around r itself *)
Definition loop_ (d around : bool) (E : Ctx name) x (S_ z : Tm name) : Ctx name :=
  let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ z in let up := p_up n_st e X p S_ z in let dn := p_down n_st e X p S_ z in
  let t := transport x d S_ z z (v j) in let w := comp P S_ dn X z in
  let one_ := eqn P P (arrow_of n_cell star P P (refl_ n_cell star P)) (unit_ star P)
    (FibData.under n_cell [star] (hom (v 0) (v 0)) (arrow_of n_cell star (v 0) (v 0) (refl_ n_cell star (v 0))) (unit_ star (v 0)) [P]) in
  let om := if d then up else tm (glue_map x S_ z z (refl_ n_cell star P)) in
  let c := if d then eqn P X (comp P e up X p) w (p_cell n_st e X p S_ z)
    else glue_over x S_ z z (refl_ n_cell star P) (pf (path n_cell (post_ n_cell one_ (mp P S_ dn)) [one_l n_cell (mp P S_ dn)])) in
  let c := if around then thn n_cell c (pre_ n_cell (mp P S_ dn) (eqn S_ X z z (v j))) else c in
  fold_left extend [if d then arr (arr star S_ X) z z else eqv (arr star S_ X) z z; eqv (arr star P e) t om;
    eqv (eqv (arr star P X) (comp P e t X p) w) (transport_over x d S_ z z (v j)) (over_by x P t om (v (1 + j)) w (pf c))] E.
(* the row k at i for the signature (or index) ix, with its head, is well typed at the row's own arity *)
Definition row_premises k i q ix : list (premise name) := match star_rows (mk_st k true q i) ix with
  | Some r => [is_tm (arity r) (former (n_st (mk_st k true q i)) ix (ids (len (arity r)))) (result r)]
  | None => [is_ctx (extend empty (arr star (v 0) (v 0)))] end.   (* no row: a context that is ill typed *)
Definition ok_row k i q ix := remembers star_table (row_premises k i q ix).
Definition ok_ctx_ E := remembers star_table [is_ctx E].
Lemma row_sound k i q ix : ok_row k i q ix = true -> exists r, star_rows (mk_st k true q i) ix = Some r /\
  inhabited (ok_tm name star_table (arity r) (former (n_st (mk_st k true q i)) ix (ids (len (arity r)))) (result r)).
Proof.
  unfold ok_row, row_premises. intros h. apply remembers_sound in h. destruct (star_rows _ ix) as [r|].
  - exists r. split; [reflexivity|]. constructor. inversion h as [|? ? p]; subst. now inversion p.
  - exfalso. inversion h as [|? ? p _]; subst. inversion p as [? w| | |]; subst. inversion w as [|? ? _ t]; subst.
    inversion t; subst; match goal with d : ok_tm _ _ empty _ _ |- _ => apply ok_candidate in d; discriminate end.
Qed.

(* 2. The signatures *)
(* the first structure (X over ⋆;  z : ⊤ → X over N), for an object N over Γ *)
Definition G1 := ctx [star; arr star (v 0) top0].
Definition E1 := op_ (over_star_ G1) 2 top0 (v 0) (v 1).
(* (X over ⋆;  d : A → X over G), for a family G over A: the parameters are A and the 8 entries of G *)
Definition G2 := fib_ctx n_st n_cell (ctx [star]) (v 0).
Definition E2 := op_ (over_star_ G2) 9 (v 0) (v 1) (v 2).
(* (X over ⋆;  s : X → X over El), over one parameter that is not used *)
Definition E3 := op_ (over_star_ (ctx [star])) 1 (v 1) (v 2) (v 3).
(* E1 with r : z → z, or r : z ≡ z, over the identity of N *)
Definition E4 d := loop_ d false E1 2 top0 (v 11).

(* 3. Refused, though each is a well-typed context *)
Definition refused q E := ok_ctx_ E && negb (star_signature q E).
(* r : z ≡ z, or r : z → z, over an arbitrary map f : N → N. z → z is accepted. For z ≡ z it is refused: the transport along r is
   invertible, so a first structure would give an inverse of f (found when descent was written with these entries) *)
Definition over_map (d : bool) : Ctx name :=
  let E := op_ (over_star_ (ctx [star; arr star (v 0) (v 0)])) 2 top0 (v 0) (bang_ (v 0)) in
  let P := pull n_st (v 3) (v 2) (v 4) top0 (v 11) in let dn := p_down n_st (v 3) (v 2) (v 4) top0 (v 11) in
  let i_ := mp P (v 0) (arrow_of n_cell star P (v 0) (FibData.under n_cell [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) [v 0; P; v 14])) in
  let f := cmp i_ (mp (v 0) (v 0) (v 1)) in let k := mp (v 0) (v 3) (v 12) in let p := mp (v 3) (v 2) (v 4) in
  let b := mp (v 0) top0 (bang_ (v 0)) in let z := mp top0 (v 2) (v 11) in let w := tm (cmp (mp P top0 dn) z) in let om := tm (cmp f k) in
  let be := path n_cell (assoc n_cell f k p) [pre_ n_cell f (eqn (v 0) (v 2) (tm (cmp k p)) (tm (cmp b z)) (v 13));
     turn n_cell (assoc n_cell f b z); post_ n_cell (eqn P top0 (tm (cmp f b)) dn (top_cc P (tm (cmp f b)) dn)) z] in
  let t := transport 2 d top0 (v 11) (v 11) (v 16) in
  fold_left extend [(if d then arr (arr star top0 (v 2)) (v 11) (v 11) else eqv (arr star top0 (v 2)) (v 11) (v 11)); eqv (arr star P (v 3)) t om;
    eqv (eqv (arr star P (v 2)) (comp P (v 3) t (v 2) (v 4)) w) (transport_over 2 d top0 (v 11) (v 11) (v 16)) (over_by 2 P t om (v 17) w (pf be))] E.
(* r : u ≡ u for u : N → ⊤ → X, over an equivalence u ; El ≡ u ; El of objects that need not be over N (16). u ; El is N × N, and for
   the swap the transport at s would be the constant map s : N → N (found by the independent reading) *)
Definition over_swap : Ctx name :=
  let N := v 0 in let X := v 2 in let bN := mp N top0 (bang_ N) in let z := mp top0 X (v 11) in let u := tm (cmp bN z) in
  let P := pull n_st (v 3) X (v 4) N u in let up := mp P (v 3) (p_up n_st (v 3) X (v 4) N u) in let dn := mp P N (p_down n_st (v 3) X (v 4) N u) in
  let a := mp P P (arrow_of n_cell star P P (v 16)) in let om := tm (cmp a up) in let w := tm (cmp dn (mp N X u)) in let f := cmp dn bN in
  let be := path n_cell (assoc n_cell a up (mp (v 3) X (v 4))) [pre_ n_cell a (eqn P X (tm (cmp up (mp (v 3) X (v 4)))) w (p_cell n_st (v 3) X (v 4) N u));
    pre_ n_cell a (turn n_cell (assoc n_cell dn bN z)); turn n_cell (assoc n_cell a f z); post_ n_cell (eqn P top0 (tm (cmp a f)) (tm f) (top_cc P (tm (cmp a f)) (tm f))) z; assoc n_cell dn bN z] in
  let t := transport 2 false N u u (v 17) in
  fold_left extend [eqv star P P; eqv (arr star N X) u u; eqv (arr star P (v 3)) t om; eqv (eqv (arr star P X) (comp P (v 3) t X (v 4)) w) (transport_over 2 false N u u (v 17)) (over_by 2 P t om (v 18) w (pf be))] E1.

(* A^X := ∀(W; x : W → ⊤; f : X × W → A) over X and El, with A over Γ: X stands in a source, so this is not covariant. With
   it, (nat) would send every morphism h : X → Y to a map A^X → A^Y (found by the independent reading of this file) *)
Definition power_sig : Ctx name := fold_left extend [star; star; arr star (v 10) top0; arr star (ext_head n_st true (v 0) top0 (bang_ (v 0)) (v 10) (v 11)) (v 9)]
  (fib_ctx n_st n_cell (extend empty star) (v 0)).
Definition power_ (x a : nat) : Tm name := at_head n_st s_form false 10 10 (sig_ix power_sig) (subs (map v (seq x 9) ++ [v a])).



