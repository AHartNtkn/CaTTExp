(* First structures whose carrier lies over ⋆ (spec/kernel-summary.md §§6, 8; notes/structures-over-a-base.md; S139).

   NOT part of the kernel. Rows for signatures in which a carrier X may be declared over ⋆, beside the
   kernel's table ([star_table]), to check by computation that the rules of the sheet are well typed.

   There is no type of families: F : (S ▸ ⋆) is the data Fib(S) of Core/FibData.v, 8 entries. So
     - a carrier X over ⋆ is X followed by the 8 entries of El : Fib(X), that is E (the total object),
       p : E → X, and α, o, ℓ, c with two entries that say that ℓ is cocartesian;
     - a family over Γ is 8 such parameters;
     - d : S → X over w, for w with total object W and map p_w : W → S, is d followed by o_d : d ; El ≡ w,
       an equivalence over S. It is four entries, a map k : W → E, a cell k ; p ≡ p_w ; d, and an inverse
       (two entries) of the map W → S ×_X E that they give;
     - r : u → v (or u ≡ v) over ω, for u, v : S → X, is r followed by o_r. Here ω is a map of the total
       objects u ; El → v ; El over S. It is given by its map u ; El → E, and o_r says that the transport of
       El along r is that map: one cell between maps to E, and its cell over X. For r : u ≡ v this map has to be
       given by an equivalence u ; El ≡ v ; El over S ([by_cell]).

   So nearly every entry is an entry of Core/Structures.v, with E as a second carrier, and the component of a
   morphism at it is the one there. Three kinds of entry are different ([role]):
     lifting      α, o, ℓ, c. A morphism has no component: it preserves them because it preserves El
     cartesian1,2 the two entries on ℓ. A morphism h has here an inverse of E_σ → h*E_τ. This is El ≡ h ; El
     inverse      the inverse in o_d. No component: it is a property
   A morphism that has the components at E and p only does not preserve lifts, and (nat) would then prove
   false equations. So the inverse is part of a morphism, and the identity has one (Design/CartesianIdentity.v).

   "Full over ⋆" is one inverse of the map from the arrows of X to X ↓ X ([full_at]). The sheet has two entries instead,
   d : a → b over g and e : h ◃ d ≡ r over κ. They are the same data on paper (notes/structures-over-a-base.md §2). d is accepted as an
   entry like every other (Design/OverSortFull.v). e is a cell of dimension 2 ([cell2_over]). What h ◃ d lies over is computed, so no
   rule is needed for it (Design/OverSortPair.v, and Design/OverSortPairTest.v for the test).
   X ↓ X is a last structure with an entry out of ⊤ ↓ W, the total object of
   a ; G for a : W → B. That is X.N with P := ⋆ and N := ⊤, and the only case of X.N over ⋆ here ([last_signature]).

   Terms of ⋆: t ; G for G a family over Γ or El ([family_at]); over a core also the total object of a family over a family (sums)
   and a function object of two families ([fun_sig]). The sheet allows any first or last signature over Core(Z) here.
   (nat) is also allowed at C := w ≡ u ; w_τ, for w such a term over Core(Z) ([value_covariant]). It gives the map of a morphism at a
   function object, where El stands in a source ([value_hat], Design/OverSortFunction.v).
   Not here: cells of X of dimension 2 with a direction, r → r′, and cells of dimension 3 and higher; entries with a list source beside a carrier over ⋆; other
   terms of ⋆ over a core; X.N over ⋆ for N other than ⊤; (lift) into ⋆; frames of (nat) and (unit); other types ≡ between terms of ⋆ as C.
   That a morphism has no component at α, o, ℓ, c, and none at an inverse, relies on Fib(X) being a property of (E, p). This
   is argued in the notes and not proved in Rocq (Core/FibData.v).
   The rows are assumptions. That they are sound is a paper argument (notes/structures-over-the-sort-canonicity.md) and not
   proved here. What is checked: that the rows are well typed, on the examples of the files OverSort*.v; for every accepted signature, that
   the carriers and generators have their types (OverSortGenerators.v). Not checked: the types of (lift) at the entries of o_r,
   and (lift), (unit) and (nat) at sums, at function objects and at signatures with d or e, which are too large to be written out. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Core.CoreCan.
From CaTTExp Require Core.FullOver Core.PointMorphisms Core.TransportCells Design.CartesianIdentity Design.AlongIdentity.
Import ListNotations.
Local Abbreviation K := name.
Local Notation v := (@var K).
Local Notation same := Kernel.bare_same. Local Notation mm := Kernel.multimap.
Local Notation st_ k f q i := (n_st (mk_st k f q i)).
Local Notation eqT := (eqb_ty K same). Local Notation eqt := (eqb_tm K same).

(* 1. The entries *)
Definition args_of (t : Tm K) : list (Tm K) := match t with coh _ _ s | former _ _ s => sub_list s | _ => [] end.
(* the 8 entries from g on are those of Fib(B) after X := B: total g, map g + 1, … *)
Definition fam_at (E : Ctx K) g B : bool :=
  Nat.leb (g + 8) (len E) && eqb_ctx K same (Brep.take (g + 8) E) (fib_ctx n_st n_cell (Brep.take g E) B).
(* X is a carrier over ⋆ *)
Definition over_star q (E : Ctx K) x : bool := sort_at q E x && fam_at E (S x) (v x).
Inductive role := plain | lifting | cartesian1 (x : nat) | cartesian2 (x : nat) | inverse.   (* … or the inverse in "full" *)
(* The arrows of ⋆ between two points of X, X ↓ X := ∀(W;  a, b : W → X;  g : a ; El → b ; El), over X and El
   (entries 0 to 8): g is a map a ; El → El of total objects, with its cell over X *)
Definition hom_sig : Ctx K :=
  let P := pull n_st (v 1) (v 0) (v 2) (v 9) (v 10) in
  fold_left extend [star; arr star (v 9) (v 0); arr star (v 9) (v 0); arr star P (v 1);
    eqv (arr star P (v 0)) (comp P (v 1) (v 12) (v 0) (v 2)) (comp P (v 9) (p_down n_st (v 1) (v 0) (v 2) (v 9) (v 10)) (v 0) (v 11))] (fib_ctx n_st n_cell (extend empty star) (v 0)).
Definition hom_head k i (s : list (Tm K)) : Tm K := at_head n_st k false 9 i (sig_ix hom_sig) (subs s).
(* Last signatures of the kernel, in which an entry may also start from ⊤ ↓ W, the total object of a ; G, for the carrier W,
   an earlier a : W → B and a family G over B among the parameters (X.N of the sheet with P := ⋆ and N := ⊤). If B is
   Core(Z), G is any map into B: a map into a groupoid is a fibration *)
Definition core_of (Z : Tm K) : Tm K := at_head n_st s_form false 1 1 (sig_ix Ecore2) (subs [Z]).
Definition core_map (Z : Tm K) : Tm K := at_head n_st s_gen false 1 2 (sig_ix Ecore2) (subs [Z]).
Definition is_core (t : Tm K) : option (Tm K) := match args_of t with [Z] => if eqt t (core_of Z) then Some Z else None | _ => None end.
(* a is an earlier entry W → B, or one W → N followed by a map N → B over the parameters *)
Definition leg_to q (E : Ctx K) j k (B a : Tm K) : bool :=
  let entry i N := Nat.leb q i && Nat.ltb i j && match lookup E i with Some A => eqT A (arr star (v k) N) | None => false end in match a with
  | var i => entry i B
  | _ => match args_of a with
      | [_; N; var i; _; c] => entry i N && negb (uses_from q N || uses_from q c) && eqt a (comp (v k) N (v i) B c)
      | _ => false end end.
Definition from_total q (E : Ctx K) j (t : Tm K) : bool := match args_of t with
  | [var g; B; _; var k; a] => ((Nat.leb (g + 8) q && fam_at E g B) || (Nat.ltb (S g) q && negb (uses_from q B) &&
        match is_core B, lookup E (S g) with Some _, Some A => eqT A (arr star (v g) B) | _, _ => false end)) && sort_at q E k &&
      eqt t (pull n_st (v g) B (v (S g)) (v k) a) && leg_to q E j k B a
  | _ => false end.
Definition last_entry q (E : Ctx K) j (A : Ty K) : bool := entry_ok n_st same mm false q E A || match cshape_of A with
  | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => from_total q E j Sr && negb (uses_from q Tg)
  | _ => false end.
Definition last_signature q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => last_entry q E j A | None => false end) (seq q (len E - q)).
(* A last structure over X and El, in which X and El occur as targets, and in a source only in ⊤ ↓ W, so not
   in a fixed place as in ∀(W; x : W → ⊤; f : X × W → A): X ↓ X is one, and so is
   {a : X, c : El_a → X}. Its parameters after the first 9 are over Γ *)
Fixpoint over_block_f (n : nat) q (E : Ctx K) (t : Tm K) {struct n} : bool := match n with 0 => false | S n => match t with
  | former h (d_ctx E' [] d_nil) s => let q' := sub_len s in match sub_list s with
      | var x :: _ => over_star q E x && Nat.leb 9 q' && forallb (fun '(k, a) => if Nat.ltb k 9 then eqt a (v (x + k)) else negb (uses_from q a)) (combine (seq 0 q') (sub_list s)) &&
          eqb_ctx K same (Brep.take 9 E') (fib_ctx n_st n_cell (extend empty star) (v 0)) && last_signature q' E' &&
          existsb (fun i => sort_at q' E' i && same h (st_ s_form false q' i)) (seq q' (len E' - q')) &&
          forallb (fun j => match lookup E' j with
            | Some A => match cshape_of A with
              | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => let fixed t := negb (existsb (fun k => mentions k t) (seq 0 9)) in
                  (fixed Sr || from_total q' E' j Sr) && (eqt Tg (v 0) || eqt Tg (v 1) || fixed Tg || over_block_f n 0 E' Tg)
              | Some c_sort => true | None => false end
            | None => false end) (seq q' (len E' - q'))
      | _ => false end
  | _ => false end end.
Definition over_block := over_block_f 3.
(* A source or target: [classify] of Core/Structures.v, and beside it, for X over ⋆,
     u ; El over S, for any map u : S → X, given by its total object;    a structure as above;    Core(Z).
   All are covariant along a map that preserves El *)
Fixpoint classify_f (n : nat) q (E : Ctx K) (t : Tm K) : option part :=
  match Structures.classify n_st same mm q E t with
  | Some c => Some c
  | None => match n with 0 => None | S n =>
      let ok S_ := match classify_f n q E S_ with Some _ => true | None => false end in
      if over_block q E t || match args_of t with
        | [var g; _; _; S_; u] => let x := g - 1 in over_star q E x && eqt t (pull n_st (v g) (v x) (v (S g)) S_ u) && ok S_
        | [Z] => match is_core t with Some _ => ok Z | None => false end
        | _ => false end
      then Some p_open else None end end.
Definition classify := classify_f 8.
Definition is_sort_ (c : option part) : option nat := match c with Some (p_sort k) => Some k | _ => None end.
(* the ends of an entry can be read, and in a first signature it ends in a carrier *)
Definition ends_read q (E : Ctx K) (to_carrier : bool) (A : Ty K) : bool := match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => match classify q E Sr, classify q E Tg with Some _, Some c => negb to_carrier || is_sort c | _, _ => false end
  | None => false end.
(* Function objects over a core: for families F over B := Core(Z) and G over F, by total objects and maps, the sections
     ∀(W; c : W → B; r : c*F → G; r′ : r ; p_G ≡ up),    whose fibre at a point z of Z is ∏(F_z; G) *)
Definition fun_sig : Ctx K := let B := core_of (v 0) in let P := pull n_st (v 1) B (v 2) (v 5) (v 6) in
  fold_left extend [star; star; arr star (v 1) B; star; arr star (v 3) (v 1); star; arr star (v 5) B; arr star P (v 3);
    eqv (arr star P (v 1)) (comp P (v 3) (v 7) (v 1) (v 4)) (p_up n_st (v 1) B (v 2) (v 5) (v 6))] empty.
Definition fun_head k i (l : list (Tm K)) : Tm K := at_head n_st k false 5 i (sig_ix fun_sig) (subs l).
(* w, given by its total W and its map pw, is a term t ; G of ⋆ over S, from entries before j. G is a family over Γ or the El of a
   carrier over ⋆: a morphism is an equivalence on the fibres of no other *)
Fixpoint family_f (n : nat) q (E : Ctx K) j (S_ W pw : Tm K) {struct n} : bool :=
  let base g := match lookup E (S g) with Some (arr star _ B) => if Nat.leb (g + 8) j && fam_at E g B &&
    (Nat.leb (g + 8) q || Nat.leb 1 g && over_star q E (g - 1)) then Some B else None | _ => None end in
  match W, pw with
  | var g, var g' => Nat.eqb g' (S g) && match base g with Some B => eqt B S_ | None => false end      (* G itself *)
  | _, _ => match args_of W with
      | [var g; B; p; S'; t] => match base g with
          | Some B' => eqt W (pull n_st (v g) B' (v (S g)) S_ t) && eqt pw (p_down n_st (v g) B' (v (S g)) S_ t)
          | None => false end
      | _ => false end end ||
  (* over ⊤ an object over Γ *)
  (eqt S_ (CarrierData.top n_st) && negb (uses_from q W || uses_from q pw)) ||
  (* the total ∫_F G over Core(Z): G over the total object F of a family over Core(Z) *)
  match n, is_core S_, args_of pw with
  | S n, Some _, [_; F; a; _; b] => eqt pw (comp W F a S_ b) && family_f n q E j S_ F b && family_f n q E j F W a
  | _, _, _ => false end ||
  (* a function object over Core(Z) *)
  match n, is_core S_, args_of W with
  | S n, Some Z, [Z'; F; b; G; a] => eqt Z Z' && eqt W (fun_head s_form 5 [Z; F; b; G; a]) && eqt pw (fun_head s_gen 6 [Z; F; b; G; a]) &&
      family_f n q E j S_ F b && family_f n q E j F G a
  | _, _, _ => false end.
Definition family_at := family_f 4.
(* t is a function object over Core(Z): Core(Z) and the map *)
Definition fun_value q (E : Ctx K) (t : Tm K) : option (Tm K * Tm K) := match args_of t with
  | [Z; F; b; G; a] => let S_ := core_of Z in let pw := fun_head s_gen 6 [Z; F; b; G; a] in
      if eqt t (fun_head s_form 5 [Z; F; b; G; a]) && family_at q E (len E) S_ t pw && match classify q E S_ with Some _ => true | None => false end
      then Some (S_, pw) else None
  | _ => None end.
(* o_d at the entries j + 1, …, j + 4, for j : S → X *)
Definition op_over q (E : Ctx K) j : bool :=
  match lookup E j with
  | Some (arr star S_ (var x)) => over_star q E x && match lookup E (1 + j), lookup E (2 + j) with
      | Some (arr star W _), Some (eqv _ _ r) =>
          let e := v (S x) in let p := v (2 + x) in let X := v x in let pw := nth 2 (args_of r) (v 0) in
          let sq := eqv (arr star W X) (comp W e (v (1 + j)) X p) (comp W S_ pw X (v j)) in
          let P := pull n_st e X p S_ (v j) in
          let is_ i A := match lookup E i with Some B => eqT A B | None => false end in
          is_ (1 + j) (arr star W e) && is_ (2 + j) sq && is_ (3 + j) (inverse1 W P) &&
          is_ (4 + j) (inverse2 n_cell W P (pair_ n_st e X p S_ (v j) W (v (1 + j)) pw (v (2 + j))) (v (3 + j))) &&
          negb (mentions j W || mentions j pw) && family_at q E j S_ W pw
      | _, _ => false end
  | _ => false end.
(* the transport of El along r : u → v, as a map u ; El → E; an arrow, or a cell ≡ by its arrow *)
Definition transport (x : nat) (d : bool) (S_ u w r : Tm K) : Tm K :=
  let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ u in let up := p_up n_st e X p S_ u in let dn := p_down n_st e X p S_ u in
  let c f := comp P S_ dn X f in let r' := if d then r else arrow_of n_cell (hom S_ X) u w r in
  let a := comp2 P X (comp P e up X p) (c u) (arrow_of n_cell (hom P X) (comp P e up X p) (c u) (p_cell n_st e X p S_ u)) (c w) (lwhisker P S_ dn X u w r') in
  comp P (comma n_st e X p) (comma_head n_st s_lift 3 (subs [e; X; p; P; up; c w; a])) e (v (3 + x)).
(* for a cell r as in [transport], transport ; p ≡ down ; w *)
Definition transport_over (x : nat) (d : bool) (S_ u w r : Tm K) : Tm K :=
  let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ u in let T := comma n_st e X p in
  let lf := nth 2 (args_of (transport x d S_ u w r)) (v 0) in let args := match lf with former _ _ s => sub_list s | _ => [] end in
  let al := mp T e (v (3 + x)) in let cd := mp T X (cod n_st e X p) in let l := mp P T lf in
  pf (path n_cell (assoc n_cell l al (mp e X p)) [pre_ n_cell l (eqn T X (comp T e (v (3 + x)) X p) (cod n_st e X p) (v (4 + x)));
    turn n_cell (PointMorphisms.lk 3 comma_sig (firstn 3 args) (skipn 3 args) 5 X)]).
(* the cell t ; p ≡ down ; w over X, from o : t ≡ om and be : om ; p ≡ down ; w *)
Definition over_by (x : nat) (P t om o w be : Tm K) : Tm K := let e := v (S x) in let X := v x in let p := v (2 + x) in
  pf (path n_cell (post_ n_cell (eqn P e t om o) (mp e X p)) [eqn P X (comp P e om X p) w be]).
(* o_r at the entries j + 1, j + 2, for j : u → w or u ≡ w between maps S → X: t ≡ om, and the cell of t over X is the one of om.
   om and its cell be : om ; p ≡ down ; w are given before r: with r in it, o_r could compare the ends after going around r, and
   a first structure need not exist.
   For r : u ≡ w the transport is an equivalence over S. So om and be have to come from one: a cell ω : u ; El ≡ w ; El of objects and
   th : ω ; down ≡ down ([by_cell]). With any map in place of ω, or with ω alone, a first structure would invert maps that have no
   inverse *)
Definition glue_map (x : nat) (S_ u w om : Tm K) : map_ := let e := v (S x) in let X := v x in let p := v (2 + x) in
  let P := pull n_st e X p S_ u in let Q := pull n_st e X p S_ w in mp P e (comp P Q (arrow_of n_cell star P Q om) e (p_up n_st e X p S_ w)).
Definition glue_over (x : nat) (S_ u w om th : Tm K) : eq_ := let e := v (S x) in let X := v x in let p := v (2 + x) in
  let P := pull n_st e X p S_ u in let Q := pull n_st e X p S_ w in let o := mp P Q (arrow_of n_cell star P Q om) in
  let up := mp Q e (p_up n_st e X p S_ w) in let dn := mp Q S_ (p_down n_st e X p S_ w) in let mw := mp S_ X w in let pr := mp e X p in
  path n_cell (assoc n_cell o up pr) [pre_ n_cell o (eqn Q X (tm (cmp up pr)) (tm (cmp dn mw)) (p_cell n_st e X p S_ w)); turn n_cell (assoc n_cell o dn mw);
    post_ n_cell (eqn P S_ (tm (cmp o dn)) (p_down n_st e X p S_ u) th) mw].
Definition by_cell (x : nat) (S_ u w om be : Tm K) : bool :=
  let c := last (args_of (nth 2 (args_of om) (v 0))) (v 0) in let th := nth 4 (args_of (last (args_of be) (v 0))) (v 0) in
  eqt om (tm (glue_map x S_ u w c)) && eqt be (pf (glue_over x S_ u w c th)).
Definition cell_over q (E : Ctx K) j : bool :=
  match lookup E j with
  | Some A => match cshape_of A with
    | Some (c_cells [(d, u, w)] S_ (var x)) => over_star q E x && match lookup E (1 + j), lookup E (2 + j) with
      | Some (eqv (arr star P e) t om), Some (eqv _ l b) => let be := last (args_of b) (v 0) in
          eqt P (pull n_st (v (S x)) (v x) (v (2 + x)) S_ u) && eqt e (v (S x)) && eqt t (transport x d S_ u w (v j)) && negb (mentions j om) && (d || by_cell x S_ u w om be) &&
          eqt l (transport_over x d S_ u w (v j)) && eqt b (over_by x P t om (v (1 + j)) (comp P S_ (p_down n_st (v (S x)) (v x) (v (2 + x)) S_ u) (v x) w) be) &&
          negb (mentions j be || mentions (1 + j) be)
      | _, _ => false end
    | _ => false end
  | None => false end.
(* Cells of dimension 2. For e : r ≡ r′ between cells u → w of maps S → X, o_e is T(e) ≡ κ for a cell κ : T(r) ≡ T(r′) with its
   equation la over X, and then the equation of T(e) over X (Core/TransportCells.v), moved along the first, is la. κ and la are given
   before e *)
Definition fib_args (x : nat) (l : list (Tm K)) : Sub K := subs (map v (seq x 9) ++ l).
Definition cell_transport x S_ u w r r' c : Tm K := subst_tm TransportCells.Tcg (fib_args x [S_; u; w; r; r'; c]).
Definition cell_over_X x S_ u w r r' c k o : Tm K := let e := v (S x) in let X := v x in let p := v (2 + x) in
  TransportCells.along_o [pull n_st e X p S_ u; e; X; p; transport x true S_ u w r; transport x true S_ u w r'; comp (pull n_st e X p S_ u) S_ (p_down n_st e X p S_ u) X w;
    transport_over x true S_ u w r'; cell_transport x S_ u w r r' c; transport_over x true S_ u w r; subst_tm TransportCells.Ocg (fib_args x [S_; u; w; r; r'; c]); k; o].
Definition cell2_over q (E : Ctx K) j : bool := match lookup E j with
  | Some (eqv (arr (arr star S_ (var x)) u w) r r') => over_star q E x && match lookup E (1 + j), lookup E (2 + j) with
      | Some (eqv A t k), Some (eqv B l la) => let e := v (S x) in let X := v x in let p := v (2 + x) in let P := pull n_st e X p S_ u in
          let t0 := transport x true S_ u w r in let t1 := transport x true S_ u w r' in let dw := comp P S_ (p_down n_st e X p S_ u) X w in
          eqT A (eqv (arr star P e) t0 t1) && eqt t (cell_transport x S_ u w r r' (v j)) && negb (mentions j k) &&
          eqT B (eqv (eqv (arr star P X) (comp P e t0 X p) dw) (transport_over x true S_ u w r) (over_by x P t0 t1 k dw (transport_over x true S_ u w r'))) &&
          eqt l (cell_over_X x S_ u w r r' (v j) k (v (1 + j))) && negb (mentions j la || mentions (1 + j) la)
      | _, _ => false end
  | _ => false end.
(* X is full over ⋆, by the entries 9 and 10 after X: the map c : [⟦D¹⟧, X] → X ↓ X that sends an arrow of X to its
   transport has an inverse (Core/FullOver.v). The sheet has two entries d and e here. They are the same data: d with o_d, and e with
   o_e, are a half adjoint inverse of c (notes/structures-over-a-base.md §2) *)
Definition to_hom (x : nat) : Tm K :=
  let X := v x in let A := FullOver.arrows n_st X in let s := FullOver.a_src n_st X in let t := FullOver.a_tgt n_st X in let r := FullOver.a_cell n_st X in
  hom_head s_lift 9 (map v (seq x 9) ++ [A; s; t; transport x true A s t r; transport_over x true A s t r]).
Definition full_types (x : nat) : list (Ty K) :=
  let A := FullOver.arrows n_st (v x) in let H := hom_head s_form 9 (map v (seq x 9)) in
  FullOver.full_inverse n_cell A H (to_hom x) (9 + x).
Definition full_at q (E : Ctx K) x : bool :=
  over_star q E x && match lookup E (9 + x), lookup E (10 + x) with
    | Some A, Some B => forallb (fun '(a, b) => eqT a b) (combine [A; B] (full_types x)) | _, _ => false end.
Definition role_at q (E : Ctx K) k : role :=
  let ov b := Nat.leb b k && over_star q E (k - b) in
  if ov 3 || ov 4 || ov 5 || ov 6 then lifting else if ov 7 then cartesian1 (k - 7) else if ov 8 then cartesian2 (k - 8) else
  if (Nat.leb 9 k && full_at q E (k - 9)) || (Nat.leb 10 k && full_at q E (k - 10)) then inverse else
  if (Nat.leb 3 k && op_over q E (k - 3)) || (Nat.leb 4 k && op_over q E (k - 4)) then inverse else plain.
Definition is_plain (r : role) := match r with plain => true | _ => false end.
(* a morphism has a component at the entry *)
Definition has q E k : bool := match role_at q E k with plain | cartesian1 _ | cartesian2 _ => true | _ => false end.
Definition comps q E e : list nat := filter (has q E) (seq q (e - q)).
Definition nth_comp q E k : nat := length (comps q E k).

(* 2. The signatures *)
(* where an entry ends: at a carrier over ⋆, at the total object of one, or elsewhere *)
Inductive end_ := at_base (x : nat) | at_total | elsewhere.
Definition ends_at q (E : Ctx K) (A : Ty K) : end_ := match match cshape_of A with Some (c_op _ Tg) | Some (c_cells _ _ Tg) => is_sort_ (classify q E Tg) | _ => None end with
  | Some k => if over_star q E k then at_base k else if Nat.leb 1 k && over_star q E (k - 1) then at_total else elsewhere
  | None => elsewhere end.
Definition after j b (f : nat -> bool) : bool := Nat.leb b j && f (j - b).
(* the same, where the source may be a function object W: at the entries k : W → E and k ; p ≡ p_W ; j of o_j only *)
Definition value_read q (E : Ctx K) (A : Ty K) : bool := match cshape_of A with
  | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => match fun_value q E Sr, classify q E Tg with Some _, Some _ => true | _, _ => false end
  | _ => false end.
Definition star_entry q (E : Ctx K) j (A : Ty K) : bool :=
  match role_at q E j with
  | plain => match ends_at q E A with
      | at_base x => ends_read q E true A &&
          (Nat.eqb j (2 + x) || op_over q E j || after j 2 (op_over q E) || cell_over q E j || after j 2 (cell_over q E) || cell2_over q E j || after j 2 (cell2_over q E)) ||
          value_read q E A && after j 2 (op_over q E)
      | at_total => ends_read q E true A && (after j 1 (op_over q E) || after j 1 (cell_over q E) || after j 1 (cell2_over q E)) || value_read q E A && after j 1 (op_over q E)
      | elsewhere => entry_at n_st n_cell same mm true q E j A end
  | _ => true end.
Definition star_signature q (E : Ctx K) : bool :=
  Nat.leb q (len E) && existsb (over_star q E) (seq q (len E - q)) &&
  forallb (fun j => match lookup E j with Some A => star_entry q E j A | None => false end) (seq q (len E - q)).
Definition any_direction (first : bool) q E := if first then star_signature q E else last_signature q E.
(* What (nat) reads. It need not have a carrier over ⋆: the type of a component is read over the entries before it, and those before the
   first family can have a source that only [classify] reads, such as Core(Z) (Examples/OverSortCoreFirst.v) *)
Definition star_any q (E : Ctx K) : bool :=
  Nat.leb q (len E) &&
  forallb (fun j => match lookup E j with Some A => negb (is_plain (role_at q E j)) || ends_read q E false A || value_read q E A | None => false end) (seq q (len E - q)).

(* 3. Morphisms. As in Core/Structures.v, with the components counted by [comps] *)
Definition hvx q E j k : Tm K := v (j + (j - q) + nth_comp q E k).
Definition prefix_x q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) (p : Tm K) : Sub K :=
  let at_ s k := subst_tm (v k) s in
  subs (map v (seq 0 q) ++ map (at_ src) (seq q (e - q)) ++ map (at_ tgt) (seq q (e - q)) ++
        map (fun k => match lookup E k with Some star => hm k | _ => hc k end) (comps q E e) ++ [p]).
(* S(h) and S(1) ≡ 1 where S is a carrier or an expression. (nat) is used over the shortest initial part of E that has the
   entries of S and, with a carrier over ⋆, all of its family *)
Definition top_x q (E : Ctx K) (t : Tm K) : nat := match Structures.classify n_st same mm q E t with
  | Some _ => open_top q t
  | None => fold_left (fun n x => if over_star q E x && Nat.ltb x n then Nat.max n (x + 9) else n) (seq q (len E - q)) (open_top q t) end.
Definition index_x q (E : Ctx K) (t : Tm K) : Data K :=
  let j := top_x q E t in d_ctx (Brep.take j E) [] (d_ty (arr star t (subst_tm t (tsub q j))) d_nil).
Definition shat_e q E (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with
  | Some (p_sort k) => Some (hm k)
  | Some p_open => Some (former (st_ s_nat true q 0) (index_x q E t) (prefix_x q E (top_x q E t) src tgt hm hc (one (subst_tm t src))))
  | _ => None end.
Definition one_cell_e q (E : Ctx K) (t : Tm K) : option (Tm K) := match classify q E t with
  | Some p_open => Some (former (st_ s_nat_beta true q 0) (index_x q E t) (sub_extend (ids (top_x q E t)) (one t))) | _ => None end.
Definition get (o : option (Tm K)) : Tm K := match o with Some t => t | None => v 0 end.
(* At a function object W over S := Core(Z), with map p_W, El stands in a source. A morphism preserves El, so W is the base
   change of its value at τ: (nat) at C := (W[σ] ≡ S(h)*W[τ]), which is a type ≡ between terms of ⋆, from W ≡ S(1)*W.
   Then W(h) is its arrow followed by the projection. on are the components of 1_σ *)
Section Value.
Context (q : nat) (E : Ctx K) (on : nat -> Tm K) (t S_ pw : Tm K).
Let n := top_x q E t. Let En := Brep.take n E. Let one_ k := one (v k).
Let base_change (src tgt : Sub K) (u : Tm K) := pull n_st (subst_tm t tgt) (subst_tm S_ tgt) (subst_tm pw tgt) (subst_tm S_ src) u.
Definition value_C : Ty K := eqv star t (base_change (ids n) (tsub q n) (get (shat_e q En (ids n) (tsub q n) (hvx q En n) (hvx q En n) S_))).
Let index := d_ctx En [] (d_ty value_C d_nil).
Let S1 := get (shat_e q En (ids n) (ids n) one_ on S_).
(* W, S, p_W, S(1), 1 ≡ S(1) *)
Let along_args := subs [t; S_; pw; S1; pf (turn n_cell (eqn S_ S_ S1 (one S_) (get (one_cell_e q En S_))))].
Definition value_base : Tm K := subst_tm CartesianIdentity.along along_args.
(* W(h) from the value p : C[1_σ] of the recursion *)
Definition value_eqv (p : Tm K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K := former (st_ s_nat true q 0) index (prefix_x q E n src tgt hm hc p).
Definition value_from (p : Tm K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  let W := subst_tm t src in let u := get (shat_e q E src tgt hm hc S_) in let P := base_change src tgt u in
  comp W P (arrow_of n_cell star W P (value_eqv p src tgt hm hc)) (subst_tm t tgt) (p_up n_st (subst_tm t tgt) (subst_tm S_ tgt) (subst_tm pw tgt) (subst_tm S_ src) u).
Definition value_hat (src tgt : Sub K) := value_from (subst_tm value_base src) src tgt.
(* W(1) ≡ 1: by (nat-β), and [along] followed by the projection is 1 *)
Definition value_one : Tm K :=
  let P := pull n_st t S_ pw S_ S1 in let up := p_up n_st t S_ pw S_ S1 in
  pf (thn n_cell (AlongIdentity.move_ t P (value_eqv value_base (ids n) (ids n) one_ on) value_base up (former (st_ s_nat_beta true q 0) index (sub_extend (ids n) value_base)))
                 (eqn t t (v 0) (one t) (subst_tm AlongIdentity.along_up along_args))).
End Value.
Definition shat_x q E on (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : option (Tm K) := match fun_value q E t with
  | Some (S_, pw) => Some (value_hat q E on t S_ pw src tgt hm hc) | None => shat_e q E src tgt hm hc t end.
Definition one_cell_x q (E : Ctx K) on (t : Tm K) : option (Tm K) := match fun_value q E t with
  | Some (S_, pw) => Some (value_one q E on t S_ pw) | None => one_cell_e q E t end.
Definition whisk_x q E on (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) (c : Tm K) : Tm K :=
  match cshape_of A with
  | Some (c_op Sr Tg) => pre (subst_tm Sr src) (subst_tm Sr tgt) (shat_x q E on src tgt hm hc Sr) (subst_tm Tg tgt) c
  | Some (c_cells ds Sr Tg) => match shat_x q E on src tgt hm hc Sr with
      | Some h => whiskN n_cell (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c
      | None => c end
  | _ => c end.
Definition ctype_x q E on (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) : Ty K :=
  match cshape_of A with
  | Some (c_op Sr Tg) => arr star (subst_tm Sr src) (subst_tm Tg tgt)
  | Some (c_cells ds Sr Tg) =>
      let Sa := subst_tm Sr src in let Sb := subst_tm Sr tgt in let hS := shat_x q E on src tgt hm hc Sr in let Tb := subst_tm Tg tgt in
      wtower n_cell Sa Sb hS Tb [] (at_tgt tgt ds) (arr star Sa Tb) (pre Sa Sb hS Tb)
  | _ => star end.
Definition nat_head_x q (E : Ctx K) on e (A : Ty K) : Data K :=
  let Ee := Brep.take e E in d_ctx Ee [] (d_ty (ctype_x q Ee on (ids e) (tsub q e) (hvx q Ee e) (hvx q Ee e) A) d_nil).
(* the cell of a morphism at an operation in its usual form, σ_e ; T(h) ≡ S(h) ; τ_e: [usual_cell], for one source.
   ones are the components of 1_σ at the entries before e *)
Definition usual_x q (E : Ctx K) e (A : Ty K) (ones : nat -> Tm K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  match A with
  | arr star Sr Tg =>
      let n := S e in let Ee := Brep.take n E in let one_ k := one (v k) in
      let beta := former (st_ s_nat_beta true q 0) (nat_head_x q Ee ones e A) (sub_extend (ids e) (whisk_x q Ee ones (ids n) (ids n) one_ ones A (v e))) in
      let one_e k := if Nat.eqb k e then beta else ones k in
      let p := whisk_x q Ee ones (ids n) (ids n) one_ ones A (v e) in
      let S1 := shat_x q Ee one_e (ids n) (ids n) one_ one_e Sr in let T1 := shat_x q Ee one_e (ids n) (ids n) one_ one_e Tg in
      let p1 := former (st_ s_nat true q 0) (nat_head_x q Ee ones e A) (prefix_x q Ee e (ids n) (ids n) one_ ones p) in
      let sw := unit_swap_at n_cell S1 T1 (one_cell_x q Ee one_e Sr) (one_cell_x q Ee one_e Tg) Sr Tg (v e) in
      let w := trans_eq n_cell Sr Tg p1 p (post Sr Tg (v e) Tg T1) beta sw in
      let h := hvx q Ee n in
      let ix := d_ctx Ee [] (d_ty (eqv (ctype_x q Ee one_e (ids n) (tsub q n) h h A)
        (former (st_ s_nat true q 0) (nat_head_x q Ee ones e A) (prefix_x q Ee e (ids n) (tsub q n) h h p))
        (post Sr Tg (v e) (subst_tm Tg (tsub q n)) (shat_x q Ee one_e (ids n) (tsub q n) h h Tg))) d_nil) in
      let F := former (st_ s_nat true q 0) ix (prefix_x q Ee n src tgt hm hc (subst_tm w src)) in
      let Sa := subst_tm Sr src in let Tb := subst_tm Tg tgt in
      back_eq n_cell Sa Tb (post Sa (subst_tm Tg src) (subst_tm (v e) src) Tb (shat_x q E ones src tgt hm hc Tg))
        (former (st_ s_nat true q 0) (nat_head_x q E ones e A) (prefix_x q E e src tgt hm hc
           (whisk_x q E ones src src (fun k => one (subst_tm (v k) src)) (fun k => subst_tm (ones k) src) A (subst_tm (v e) src))))
        (whisk_x q E ones src tgt hm hc A (subst_tm (v e) tgt)) F (hc e)
  | _ => hc e end.
(* h_E ; p_τ ≡ p_σ ; h_X, for the family of the carrier x *)
Definition square q (E : Ctx K) x (ones : nat -> Tm K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  let s k := subst_tm (v k) src in let t k := subst_tm (v k) tgt in
  match lookup E (2 + x) with
  | Some A => back2 n_cell (s (1 + x)) (t x) (comp (s (1 + x)) (s x) (s (2 + x)) (t x) (hm x)) (comp (s (1 + x)) (t (1 + x)) (hm (1 + x)) (t x) (t (2 + x)))
                (usual_x q E (2 + x) A ones src tgt hm hc)
  | None => v 0 end.
(* the components of 1_σ: 1 at a carrier, (nat-β) at an entry, and the inverse of E → 1*E *)
Fixpoint one_fx (fuel : nat) q (E : Ctx K) k : Tm K := match fuel with
  | 0 => v k
  | S f => let one_ k := one (v k) in let n := len E in
      let sq x := square q E x (one_fx f q E) (ids n) (ids n) one_ (one_fx f q E) in
      match role_at q E k, lookup E k with
      | cartesian1 x, _ => subst_tm CartesianIdentity.id_inv (subs [v (1 + x); v x; v (2 + x); sq x])
      | cartesian2 x, _ => subst_tm CartesianIdentity.id_arrow (subs [v (1 + x); v x; v (2 + x); sq x])
      | _, Some star => one (v k)
      | _, Some A => former (st_ s_nat_beta true q 0) (nat_head_x q E (one_fx f q E) k A)
                       (sub_extend (ids k) (whisk_x q E (one_fx f q E) (ids k) (ids k) one_ (one_fx f q E) A (v k)))
      | _, None => v k end end.
Definition one_x q (E : Ctx K) k : Tm K := one_fx (S k) q E k.
(* the type of the component at the entry e *)
Definition comp_x q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) : Ty K :=
  let s k := subst_tm (v k) src in let t k := subst_tm (v k) tgt in
  let P x := pull n_st (t (1 + x)) (t x) (t (2 + x)) (s x) (hm x) in
  match role_at q E e, lookup E e with
  | cartesian1 x, _ => inverse1 (s (1 + x)) (P x)
  | cartesian2 x, _ => inverse2 n_cell (s (1 + x)) (P x)
      (pair_ n_st (t (1 + x)) (t x) (t (2 + x)) (s x) (hm x) (s (1 + x)) (hm (1 + x)) (s (2 + x)) (square q E x (one_x q E) src tgt hm hc)) (hc (7 + x))
  | _, Some star => arr star (s e) (t e)
  | _, Some A =>
      let p := whisk_x q E (one_x q E) src src (fun k => one (s k)) (fun k => subst_tm (one_x q E k) src) A (s e) in
      eqv (ctype_x q E (one_x q E) src tgt hm hc A) (former (st_ s_nat true q 0) (nat_head_x q E (one_x q E) e A) (prefix_x q E e src tgt hm hc p)) (whisk_x q E (one_x q E) src tgt hm hc A (t e))
  | _, None => star end.
(* the context of (nat): Γ, σ, τ, h *)
(* C as in Core/Structures.v, or with a target F(X) for one of the expressions of [classify]: the target is read back
   as a term over E, by sending the entries of τ to those of E *)
Definition far : Tm K := v (10 * 10 * 10).
Definition from_tau q (E : Ctx K) (t : Tm K) : Tm K :=
  let n := len E in subst_tm t (subs (map v (seq 0 q) ++ map (fun _ => far) (seq q (n - q)) ++ map v (seq q (n - q)))).
(* C := (w ≡ w′) between terms of ⋆, for w′ := u ; w_τ with w a family over Core(Z): a morphism preserves w, so w′ goes to
   itself along it (§8 of the sheet, "which a morphism preserves"). w does not mention τ. u is any map into Core(Z[τ]) *)
Definition value_covariant q (E : Ctx K) (C : Ty K) : bool := let n := len E in match C with
  | eqv star w w' => negb (uses_from n w) && match args_of w' with
      | [W; B; pw; S_; u] => let back := from_tau q E in let there t := eqt t (subst_tm (back t) (tsub q n)) in
          eqt w' (pull n_st W B pw S_ u) && negb (uses_from n S_) && there W && there B && there pw &&
          match is_core (back B), classify q E (back B) with Some _, Some _ => family_at q E n (back B) (back W) (back pw) | _, _ => false end
      | _ => false end
  | _ => false end.
(* an equivalence S ≡ T, or a cell above one. A morphism h : X → Y carries no S ≡ X to S ≡ Y (S147), so the last test is
   only for types of maps and of cells between maps *)
Fixpoint over_objects (C : Ty K) : bool := match C with eqv star _ _ => true | arrg B _ _ _ | eqv B _ _ => over_objects B | star => false end.
Definition covariant_x q (E : Ctx K) (C : Ty K) : bool :=
  value_covariant q E C || negb (over_objects C) && (c_covariant n_st same mm q q q E C || match bottom_of C with
  | Some (s, t) => let t0 := from_tau q E t in negb (uses_from (len E) s) && eqt t (subst_tm t0 (tsub q (len E))) &&
      match classify q E t0 with Some _ => true | None => false end
  | None => false end).
Definition ncx_x q (E : Ctx K) : Ctx K :=
  let n := len E in fold_left (fun G k => extend G (comp_x q E k (ids n) (tsub q n) (hvx q E n) (hvx q E n))) (comps q E n) (instantiate E q (ids q) E).
Definition one_sub_x q (E : Ctx K) : Sub K := let n := len E in subs (map v (seq 0 n ++ seq q (n - q)) ++ map (one_x q E) (comps q E n)).

(* 4. The rows, for a signature with a carrier over ⋆, and for the last signatures above *)
Definition gens first q (E : Ctx K) : Sub K := gen_sub n_st first q (sig_ix E) E.
Definition uhx q E k : Tm K := v (len E + nth_comp q E k).
(* the component at k of a morphism between υ and the structure E: υ → E for first, E → υ for last *)
Definition comp_u (first : bool) q (E : Ctx K) k (h : nat -> Tm K) : Ty K :=
  if first then comp_x q E k (gens first q E) (ids (len E)) h h else comp_x q E k (ids (len E)) (gens first q E) h h.
Definition ucx_x first q (E : Ctx K) : Ctx K := fold_left (fun G k => extend G (comp_u first q E k (uhx q E))) (comps q E (len E)) E.
Definition lift_at first q (E : Ctx K) k : Tm K :=
  at_head n_st (match lookup E k with Some star => s_lift | _ => s_lift_cell end) first q k (sig_ix E) (ids (len E)).
Definition lift_sub_x first q (E : Ctx K) : Sub K := let n := len E in subs (map v (seq 0 n) ++ map (lift_at first q E) (comps q E n)).
Definition star_rows (b : st_name) (ix : Data K) : option (row K) :=
  let q := s_q b in let i := s_i b in let first := s_first b in
  match s_kind b, ix with
  | s_form, d_ctx E [] d_nil => if any_direction first q E && sort_at q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
  | s_gen, d_ctx E [] d_nil => match lookup E i with
      | Some A => if any_direction first q E && op_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gens first q E))) else None
      | None => None end
  | s_lift, d_ctx E [] d_nil => let U := at_head n_st s_form first q i ix (ids q) in
      if any_direction first q E && sort_at q E i then Some (mk_row [is_ctx E] E (if first then arr star U (v i) else arr star (v i) U)) else None
  | s_lift_cell, d_ctx E [] d_nil =>
      if any_direction first q E && op_entry q E i && has q E i then Some (mk_row [is_ctx E] E (comp_u first q E i (lift_at first q E))) else None
  | s_unit, d_ctx E [] (d_ty C d_nil) | s_unit_beta, d_ctx E [] (d_ty C d_nil) =>
      if any_direction first q E && Nat.eqb i 0 then
        let L := lift_sub_x first q E in let C1 := subst_ty C L in
        match s_kind b with
        | s_unit => Some (mk_row [is_ctx E] (extend (ucx_x first q E) C1) C)
        | _ => Some (mk_row [is_ctx E] (extend E C1) (eqv C1 (former (st_ s_unit first q 0) ix (sub_extend L (v (len E)))) (v (len E)))) end
      else None
  | s_nat, d_ctx E [] (d_ty C d_nil) | s_nat_beta, d_ctx E [] (d_ty C d_nil) =>
      if star_any q E && covariant_x q E C && first && Nat.eqb i 0 then
        let L := one_sub_x q E in let C1 := subst_ty C L in
        match s_kind b with
        | s_nat => Some (mk_row [is_ctx E] (extend (ncx_x q E) C1) C)
        | _ => Some (mk_row [is_ctx E] (extend E C1) (eqv C1 (former (st_ s_nat true q 0) ix (sub_extend L (v (len E)))) (v (len E)))) end
      else None
  | _, _ => None end.
(* The kernel's table, and these rows where it has none *)
Definition star_table : table K := {|
  term_rows := fun k ix => match term_rows K T k ix with Some r => Some r | None => match k with Kernel.structure b => star_rows b ix | _ => None end end;
  same_name := same_name K T; same_name_sound := same_name_sound K T; pasting := pasting K T; coherence_case := coherence_case K T;
  operation_case := operation_case K T; width := width K T; width_subst := width_subst K T; width_former := width_former K T |}.
