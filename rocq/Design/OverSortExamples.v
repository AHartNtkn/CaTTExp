(* Signatures over ⋆ that are accepted and refused, and the first rows, for Design/OverSort.v.
   All are checked by computation in its table, with the checker of Design/Remembering.v. The larger rows are in
   Design/OverSortRows.v and Design/OverSortMoreRows.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Core.TopGroupoid Design.OverSort Design.Remembering.
Import ListNotations.
Local Notation v := (@var name).
(* 1. Writing signatures *)
Definition top0 : Tm name := CarrierData.top n_st.
Definition over_star_ (E : Ctx name) := fib_ctx n_st n_cell (extend E star) (v (len E)).
Definition op_ (E : Ctx name) x (S_ W pw : Tm name) := let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ (v j) in
  fold_left extend [arr star S_ X; arr star W e; eqv (arr star W X) (comp W e (v (1 + j)) X p) (comp W S_ pw X (v j)); inverse1 W P;
    inverse2 n_cell W P (pair_ n_st e X p S_ (v j) W (v (1 + j)) pw (v (2 + j))) (v (3 + j))] E.
(* z : ⊤ → X over N, and r : z → z (or ≡) over the identity *)
Definition loop_ (d : bool) (E : Ctx name) x (S_ z : Tm name) : Ctx name :=
  let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ z in let up := p_up n_st e X p S_ z in let dn := p_down n_st e X p S_ z in
  let r := v j in let t := transport x d S_ z z r in
  let mup := mp P e up in let mdn := mp P S_ dn in let mz := mp S_ X z in let mpx := mp e X p in
  let T := comma n_st e X p in let al := mp T e (v (3 + x)) in let cd := mp T X (cod n_st e X p) in
  let args := match args_of t with [_; _; l; _; _] => match l with former _ _ s => s | _ => sub_empty end | _ => sub_empty end in
  let lft := mp P T (match args_of t with [_; _; l; _; _] => l | _ => v 0 end) in
  let o := eqn T X (tm (cmp al mpx)) (tm cd) (v (4 + x)) in
  let lc := eqn P X (tm (cmp mdn mz)) (tm (cmp lft cd)) (usual_lift_cell_at n_st n_cell (fun _ _ => false) (fun _ => n_st (mk_st s_form true 0 0)) false 3 5 (sig_ix comma_sig) args) in
  let ccl := eqn P X (tm (cmp mup mpx)) (tm (cmp mdn mz)) (p_cell n_st e X p S_ z) in
  let b := path n_cell (assoc n_cell lft al mpx) [pre_ n_cell lft o; turn n_cell lc; turn n_cell ccl] in
  fold_left extend [(if d then arr (arr star S_ X) z z else eqv (arr star S_ X) z z); eqv (arr star P e) t up;
    eqv (eq_ty b) (whisk_at n_cell false [false] [P; e; X; p] [(t, up)] (v (1 + j))) (pf b)] E.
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
Definition E4 d := loop_ d E1 2 top0 (v 11).
Example contexts : forallb ok_ctx_ [E1; E2; E3; E4 true; E4 false] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example signatures : star_signature 2 E1 && star_signature 9 E2 && star_signature 1 E3 && star_signature 2 (E4 true) && star_signature 2 (E4 false) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example roles : map (role_at 2 E1) (seq 2 14) = [plain; plain; plain; lifting; lifting; lifting; lifting; cartesian1 2; cartesian2 2; plain; plain; plain; inverse; inverse].
Proof. vm_compute. reflexivity. Qed.
(* the kernel's own rows do not read them *)
Example not_in_kernel : signature n_st n_cell Kernel.bare_same Kernel.multimap true 2 E1 = false. Proof. vm_compute. reflexivity. Qed.

(* 3. Refused, though each is a well-typed context *)
Definition refused q E := ok_ctx_ E && negb (star_signature q E).
(* z : ⊤ → X with nothing over it, and r : z → z with nothing over it *)
Example refused_uncovered : refused 2 (extend (over_star_ G1) (arr star top0 (v 2))) && refused 2 (extend E1 (arr (arr star top0 (v 2)) (v 11) (v 11))) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* a point of the total object of El *)
Example refused_total : refused 2 (extend (over_star_ G1) (arr star top0 (v 3))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* a map out of X into an object over Γ *)
Example refused_out : refused 2 (extend (over_star_ G1) (arr star (v 2) (v 0))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* an entry with value X: "constantly X" is no term of ⋆ *)
Example refused_constant : refused 2 (op_ (over_star_ (ctx [star; star])) 2 top0 (v 2) (bang_ (v 2))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.

(* 4. Rows of E1: 2 X, 3 E, 4 p, 5–8 lifts, 9 10 ℓ is cocartesian, 11 z, 12–15 o_z *)
Example forms : forallb (fun i => ok_row s_form i 2 (sig E1)) [2; 3] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example generators : forallb (fun i => ok_row s_gen i 2 (sig E1)) (seq 4 12) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lifts : forallb (fun i => ok_row s_lift i 2 (sig E1)) [2; 3] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_p : ok_row s_lift_cell 4 2 (sig E1) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* the lift preserves El: its square at p is a pullback *)
Example lift_cartesian : forallb (fun i => ok_row s_lift_cell i 2 (sig E1)) [9; 10] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
