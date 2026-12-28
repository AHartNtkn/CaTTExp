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
       El along r is that map: one cell between maps to E, and its cell over X.

   So nearly every entry is an entry of Core/Structures.v, with E as a second carrier, and the component of a
   morphism at it is the one there. Three kinds of entry are different ([role]):
     lifting      α, o, ℓ, c. A morphism has no component: it preserves them because it preserves El
     cartesian1,2 the two entries on ℓ. A morphism h has here an inverse of E_σ → h*E_τ. This is El ≡ h ; El
     inverse      the inverse in o_d. No component: it is a property
   A morphism that has the components at E and p only does not preserve lifts, and (nat) would then prove
   false equations. So the inverse is part of a morphism, and the identity has one (Design/CartesianIdentity.v).

   Terms of ⋆: only the first form of the sheet, t ; G, for G a family over Γ or El ([family_at]).
   Not here: entries with a list source beside a carrier over ⋆, terms of ⋆ over a core, X.N over ⋆, "full"
   and (lift) into ⋆; frames of (nat) and (unit), and C a type ≡ between terms of ⋆.
   The rows are assumptions. Nothing in this file says that they are sound. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples.
From CaTTExp Require Design.CartesianIdentity.
Import ListNotations.
Local Abbreviation K := name.
Local Notation v := (@var K).
Local Notation same := Kernel.bare_same. Local Notation mm := Kernel.multimap.
Local Notation classify := (classify n_st same mm).
Local Notation st_ k f q i := (n_st (mk_st k f q i)).
Local Notation eqT := (eqb_ty K same). Local Notation eqt := (eqb_tm K same).

(* 1. The entries *)
(* the 8 entries from g on are those of Fib(B) after X := B: total g, map g + 1, … *)
Definition fam_at (E : Ctx K) g B : bool :=
  Nat.leb (g + 8) (len E) && eqb_ctx K same (Brep.take (g + 8) E) (fib_ctx n_st n_cell (Brep.take g E) B).
(* X is a carrier over ⋆ *)
Definition over_star q (E : Ctx K) x : bool := sort_at q E x && fam_at E (S x) (v x).
Inductive role := plain | lifting | cartesian1 (x : nat) | cartesian2 (x : nat) | inverse.
Definition args_of (t : Tm K) : list (Tm K) := match t with coh _ _ s | former _ _ s => sub_list s | _ => [] end.
(* w, given by its total W and its map pw, is a term t ; G of ⋆ over S, from entries before j *)
Definition family_at q (E : Ctx K) j (S_ W pw : Tm K) : bool :=
  let base g := match lookup E (S g) with Some (arr star _ B) => if Nat.leb (g + 8) j && fam_at E g B then Some B else None | _ => None end in
  match W, pw with
  | var g, var g' => Nat.eqb g' (S g) && match base g with Some B => eqt B S_ | None => false end      (* G itself *)
  | _, _ => match args_of W with
      | [var g; B; p; S'; t] => match base g with
          | Some B' => eqt W (pull n_st (v g) B' (v (S g)) S_ t) && eqt pw (p_down n_st (v g) B' (v (S g)) S_ t)
          | None => false end
      | _ => false end end ||
  (* over ⊤ an object over Γ *)
  (eqt S_ (CarrierData.top n_st) && negb (uses_from q W || uses_from q pw)).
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
(* o_r at the entries j + 1, j + 2, for j : u → w or u ≡ w between maps S → X *)
Definition cell_over q (E : Ctx K) j : bool :=
  match lookup E j with
  | Some A => match cshape_of A with
    | Some (c_cells [(d, u, w)] S_ (var x)) => over_star q E x && match lookup E (1 + j), lookup E (2 + j) with
      | Some (eqv (arr star P e) t om), Some (eqv _ l b) =>
          eqt P (pull n_st (v (S x)) (v x) (v (2 + x)) S_ u) && eqt e (v (S x)) && eqt t (transport x d S_ u w (v j)) && negb (mentions j om) &&
          eqt l (whisk_at n_cell false [false] [P; e; v x; v (2 + x)] [(t, om)] (v (1 + j))) && negb (mentions (1 + j) b)
      | _, _ => false end
    | _ => false end
  | None => false end.
Definition role_at q (E : Ctx K) k : role :=
  let ov b := Nat.leb b k && over_star q E (k - b) in
  if ov 3 || ov 4 || ov 5 || ov 6 then lifting else if ov 7 then cartesian1 (k - 7) else if ov 8 then cartesian2 (k - 8) else
  if (Nat.leb 3 k && op_over q E (k - 3)) || (Nat.leb 4 k && op_over q E (k - 4)) then inverse else plain.
Definition is_plain (r : role) := match r with plain => true | _ => false end.
(* a morphism has a component at the entry *)
Definition has q E k : bool := match role_at q E k with plain | cartesian1 _ | cartesian2 _ => true | _ => false end.
Definition comps q E e : list nat := filter (has q E) (seq q (e - q)).
Definition nth_comp q E k : nat := length (comps q E k).

(* 2. The signatures *)
(* where an entry ends: at a carrier over ⋆, at the total object of one, or elsewhere *)
Inductive end_ := at_base (x : nat) | at_total | elsewhere.
Definition ends_at q (E : Ctx K) (A : Ty K) : end_ := match carrier_end n_st same mm q E A with
  | Some k => if over_star q E k then at_base k else if Nat.leb 1 k && over_star q E (k - 1) then at_total else elsewhere
  | None => elsewhere end.
Definition after j b (f : nat -> bool) : bool := Nat.leb b j && f (j - b).
Definition star_entry q (E : Ctx K) j (A : Ty K) : bool :=
  match role_at q E j with
  | plain => match ends_at q E A with
      | at_base x => entry_ok n_st same mm true q E A &&
          (Nat.eqb j (2 + x) || op_over q E j || after j 2 (op_over q E) || cell_over q E j || after j 2 (cell_over q E))
      | at_total => entry_ok n_st same mm true q E A && (after j 1 (op_over q E) || after j 1 (cell_over q E))
      | elsewhere => entry_at n_st n_cell same mm true q E j A end
  | _ => true end.
Definition star_signature q (E : Ctx K) : bool :=
  Nat.leb q (len E) && existsb (over_star q E) (seq q (len E - q)) &&
  forallb (fun j => match lookup E j with Some A => star_entry q E j A | None => false end) (seq q (len E - q)).
(* what (nat) reads *)
Definition star_any q (E : Ctx K) : bool :=
  Nat.leb q (len E) && existsb (over_star q E) (seq q (len E - q)) &&
  forallb (fun j => match lookup E j with Some A => negb (is_plain (role_at q E j)) || covariant_entry n_st same mm q E A | None => false end) (seq q (len E - q)).

(* 3. Morphisms. As in Core/Structures.v, with the components counted by [comps] *)
Definition hvx q E j k : Tm K := v (j + (j - q) + nth_comp q E k).
Definition prefix_x q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) (p : Tm K) : Sub K :=
  let at_ s k := subst_tm (v k) s in
  subs (map v (seq 0 q) ++ map (at_ src) (seq q (e - q)) ++ map (at_ tgt) (seq q (e - q)) ++
        map (fun k => match lookup E k with Some star => hm k | _ => hc k end) (comps q E e) ++ [p]).
Definition shat_x q E (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with
  | Some (p_sort k) => Some (hm k)
  | Some p_open => Some (former (st_ s_nat true q 0) (open_index q E t) (prefix_x q E (open_top q t) src tgt hm hc (one (subst_tm t src))))
  | _ => None end.
Definition whisk_x q E (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) (c : Tm K) : Tm K :=
  match cshape_of A with
  | Some (c_op Sr Tg) => pre (subst_tm Sr src) (subst_tm Sr tgt) (shat_x q E src tgt hm hc Sr) (subst_tm Tg tgt) c
  | Some (c_cells ds Sr Tg) => match shat_x q E src tgt hm hc Sr with
      | Some h => whiskN n_cell (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c
      | None => c end
  | _ => c end.
Definition ctype_x q E (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) : Ty K :=
  match cshape_of A with
  | Some (c_op Sr Tg) => arr star (subst_tm Sr src) (subst_tm Tg tgt)
  | Some (c_cells ds Sr Tg) =>
      let Sa := subst_tm Sr src in let Sb := subst_tm Sr tgt in let hS := shat_x q E src tgt hm hc Sr in let Tb := subst_tm Tg tgt in
      wtower n_cell Sa Sb hS Tb [] (at_tgt tgt ds) (arr star Sa Tb) (pre Sa Sb hS Tb)
  | _ => star end.
Definition nat_head_x q (E : Ctx K) e (A : Ty K) : Data K :=
  let Ee := Brep.take e E in d_ctx Ee [] (d_ty (ctype_x q Ee (ids e) (tsub q e) (hvx q Ee e) (hvx q Ee e) A) d_nil).
(* the cell of a morphism at an operation in its usual form, σ_e ; T(h) ≡ S(h) ; τ_e: [usual_cell], for one source.
   ones are the components of 1_σ at the entries before e *)
Definition usual_x q (E : Ctx K) e (A : Ty K) (ones : nat -> Tm K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  match A with
  | arr star Sr Tg =>
      let n := S e in let Ee := Brep.take n E in let one_ k := one (v k) in
      let beta := former (st_ s_nat_beta true q 0) (nat_head_x q Ee e A) (sub_extend (ids e) (whisk_x q Ee (ids n) (ids n) one_ ones A (v e))) in
      let one_e k := if Nat.eqb k e then beta else ones k in
      let p := whisk_x q Ee (ids n) (ids n) one_ ones A (v e) in
      let S1 := shat_x q Ee (ids n) (ids n) one_ one_e Sr in let T1 := shat_x q Ee (ids n) (ids n) one_ one_e Tg in
      let p1 := former (st_ s_nat true q 0) (nat_head_x q Ee e A) (prefix_x q Ee e (ids n) (ids n) one_ ones p) in
      let sw := unit_swap_at n_cell S1 T1 (one_cell n_st same mm q Ee Sr) (one_cell n_st same mm q Ee Tg) Sr Tg (v e) in
      let w := trans_eq n_cell Sr Tg p1 p (post Sr Tg (v e) Tg T1) beta sw in
      let h := hvx q Ee n in
      let ix := d_ctx Ee [] (d_ty (eqv (ctype_x q Ee (ids n) (tsub q n) h h A)
        (former (st_ s_nat true q 0) (nat_head_x q Ee e A) (prefix_x q Ee e (ids n) (tsub q n) h h p))
        (post Sr Tg (v e) (subst_tm Tg (tsub q n)) (shat_x q Ee (ids n) (tsub q n) h h Tg))) d_nil) in
      let F := former (st_ s_nat true q 0) ix (prefix_x q Ee n src tgt hm hc (subst_tm w src)) in
      let Sa := subst_tm Sr src in let Tb := subst_tm Tg tgt in
      back_eq n_cell Sa Tb (post Sa (subst_tm Tg src) (subst_tm (v e) src) Tb (shat_x q E src tgt hm hc Tg))
        (former (st_ s_nat true q 0) (nat_head_x q E e A) (prefix_x q E e src tgt hm hc
           (whisk_x q E src src (fun k => one (subst_tm (v k) src)) (fun k => subst_tm (ones k) src) A (subst_tm (v e) src))))
        (whisk_x q E src tgt hm hc A (subst_tm (v e) tgt)) F (hc e)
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
      | _, Some A => former (st_ s_nat_beta true q 0) (nat_head_x q E k A)
                       (sub_extend (ids k) (whisk_x q E (ids k) (ids k) one_ (one_fx f q E) A (v k)))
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
      let p := whisk_x q E src src (fun k => one (s k)) (fun k => subst_tm (one_x q E k) src) A (s e) in
      eqv (ctype_x q E src tgt hm hc A) (former (st_ s_nat true q 0) (nat_head_x q E e A) (prefix_x q E e src tgt hm hc p)) (whisk_x q E src tgt hm hc A (t e))
  | _, None => star end.
(* the context of (nat): Γ, σ, τ, h *)
Definition ncx_x q (E : Ctx K) : Ctx K :=
  let n := len E in fold_left (fun G k => extend G (comp_x q E k (ids n) (tsub q n) (hvx q E n) (hvx q E n))) (comps q E n) (instantiate E q (ids q) E).
Definition one_sub_x q (E : Ctx K) : Sub K := let n := len E in subs (map v (seq 0 n ++ seq q (n - q)) ++ map (one_x q E) (comps q E n)).

(* 4. The rows, for a signature with a carrier over ⋆ *)
Definition gens q (E : Ctx K) : Sub K := gen_sub n_st true q (sig_ix E) E.
Definition uhx q E k : Tm K := v (len E + nth_comp q E k).
(* Γ, τ and a morphism h : υ → τ *)
Definition ucx_x q (E : Ctx K) : Ctx K :=
  let n := len E in fold_left (fun G k => extend G (comp_x q E k (gens q E) (ids n) (uhx q E) (uhx q E))) (comps q E n) E.
Definition lift_at q (E : Ctx K) k : Tm K :=
  at_head n_st (match lookup E k with Some star => s_lift | _ => s_lift_cell end) true q k (sig_ix E) (ids (len E)).
Definition lift_sub_x q (E : Ctx K) : Sub K := let n := len E in subs (map v (seq 0 n) ++ map (lift_at q E) (comps q E n)).
Definition star_rows (b : st_name) (ix : Data K) : option (row K) :=
  let q := s_q b in let i := s_i b in if negb (s_first b) then None else
  match s_kind b, ix with
  | s_form, d_ctx E [] d_nil => if star_signature q E && sort_at q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
  | s_gen, d_ctx E [] d_nil => match lookup E i with
      | Some A => if star_signature q E && op_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gens q E))) else None
      | None => None end
  | s_lift, d_ctx E [] d_nil =>
      if star_signature q E && sort_at q E i then Some (mk_row [is_ctx E] E (arr star (at_head n_st s_form true q i ix (ids q)) (v i))) else None
  | s_lift_cell, d_ctx E [] d_nil =>
      if star_signature q E && op_entry q E i && has q E i then Some (mk_row [is_ctx E] E (comp_x q E i (gens q E) (ids (len E)) (lift_at q E) (lift_at q E))) else None
  | s_unit, d_ctx E [] (d_ty C d_nil) | s_unit_beta, d_ctx E [] (d_ty C d_nil) =>
      if star_signature q E && Nat.eqb i 0 then
        let L := lift_sub_x q E in let C1 := subst_ty C L in
        match s_kind b with
        | s_unit => Some (mk_row [is_ctx E] (extend (ucx_x q E) C1) C)
        | _ => Some (mk_row [is_ctx E] (extend E C1) (eqv C1 (former (st_ s_unit true q 0) ix (sub_extend L (v (len E)))) (v (len E)))) end
      else None
  | s_nat, d_ctx E [] (d_ty C d_nil) | s_nat_beta, d_ctx E [] (d_ty C d_nil) =>
      if star_any q E && c_covariant n_st same mm q q q E C && Nat.eqb i 0 then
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
