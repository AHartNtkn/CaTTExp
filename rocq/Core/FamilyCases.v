(* Maps out of a comma source N ↓ (O ⊔ O) by cases on O ⊔ O, over any context.

   The kernel has no rule for this: (−) ↓ is a last structure, so it has maps into it, and O ⊔ O is
   a first one. It is derived from the last structure Π = ∀(P ← W; e : N ↓ W → Z), written
   `Pi`: a map O ⊔ O → Π is a map of each copy of O, and those are maps N ↓ O → Z.
     [by_cases]     f : N ↓ (O ⊔ O) → Z from e_i : N ↓ O → Z for i = 0, 1
     [by_cases_at]  S(ι_i) ; f ≡ e_i, where S(ι_i) : N ↓ O → N ↓ (O ⊔ O)
     [agree]        f ≡ f′ if S(ι_i) ; f ≡ S(ι_i) ; f′ for i = 0, 1
   (N ↓ W is over P, for n : N → P. The three theorems are for P = ⊤, where all parallel cells
   agree, `top_same`; the lemmas before them are for any P.)
   The step used most is t ; [x, e] ≡ [t ; x, S(t) ; e] ([fuse]), which is (nat) at Π with a
   frame that contains the structure, by Core/ConstantTargets.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.ConstantTargets Core.Equations Core.TopGroupoid Core.CircleExamples.
Import ListNotations.

Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation cmp := (@cmp name). Local Notation mp := (@mp name).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation same := (EquationCells.same n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Definition Row a k : list (Tm name) := map v (seq a k).
Definition ok (D : list (Ty name)) (e : eq_ (K := name)) := ck (ctx_of D) (pf e) (eq_ty e).
Definition okm (D : list (Ty name)) (m : map_ (K := name)) := ck (ctx_of D) (tm m) (hom (dom m) (cod_ m)).
Definition one1 (A : Tm name) := unit_ star A.

(* 1. The last structure Π of (W, x : W → P, e : N ↓ W → Z) over N, P, n, Z *)
Definition Ep : Ctx name := ctx_of [star; star; ob 0 1; star; star; ob 4 1; hom (ext_head n_st true (v 0) (v 1) (v 2) (v 4) (v 5)) (v 3)].
Definition E1 := Brep.take 5 Ep. Definition E2 := Brep.take 6 Ep.
Record params := par { pN : Tm name; pP : Tm name; pn : Tm name; pZ : Tm name }.
Definition pl g := [pN g; pP g; pn g; pZ g].
Definition Cm g (W x : Tm name) := ext_head n_st true (pN g) (pP g) (pn g) W x.
Definition Bx : Ty name := ob 4 1. Definition Be : Ty name := hom (ext_head n_st true (v 0) (v 1) (v 2) (v 4) (v 5)) (v 3).
(* A map φ : V → V′ with its component at x: from x ≡ φ ; x′, and the way back *)
Definition const1 g V V' (h : Tm name) p := constant n_st 4 E1 Bx (pl g ++ [V]) [V'] [h] p.
Definition along1 g V V' h p := along n_st 4 E1 Bx (pl g ++ [V]) [V'] [h] p.
Definition p1 V (x : map_) := cmp (id_ V) x.
Definition mkx g (x : map_) (h : map_) (u : eq_) : Tm name :=
  let V := dom x in let p := tm (p1 V x) in
  pf (path (eqn V (pP g) (along1 g V (cod_ h) (tm h) p) p (const1 g V (cod_ h) (tm h) p)) [one_l x; u]).
Definition unx g (x : map_) (h x' : map_) (hx : Tm name) : eq_ :=
  let V := dom x in let p := tm (p1 V x) in let a := along1 g V (cod_ h) (tm h) p in
  path (turn (one_l x)) [turn (eqn V (pP g) a p (const1 g V (cod_ h) (tm h) p)); eqn V (pP g) a (tm (cmp h x')) hx].
(* S(φ) : N ↓ V → N ↓ V′ *)
Definition Sidx := open_index 4 Ep (ext_head n_st true (v 0) (v 1) (v 2) (v 4) (v 5)).
Definition Sl g (x h x' : map_) hx : list (Tm name) := pl g ++ [dom x; tm x] ++ [dom x'; tm x'] ++ [tm h; hx].
Definition Smap g (x h x' : map_) hx : map_ :=
  mp (Cm g (dom x) (tm x)) (Cm g (dom x') (tm x')) (former (n_st (mk_st s_nat true 4 0)) Sidx (list_sub (Sl g x h x' hx ++ [one1 (Cm g (dom x) (tm x))]))).
Definition onex g (x : map_) : Tm name := along_one n_st 4 E1 Bx (pl g ++ [dom x]) (tm (p1 (dom x) x)).
Definition Sone g (x : map_) : map_ := Smap g x (id_ (dom x)) x (onex g x).
Definition Sone_eq g (x : map_) : eq_ := let W := Cm g (dom x) (tm x) in
  eqn W W (tm (Sone g x)) (one1 W) (former (n_st (mk_st s_nat_beta true 4 0)) Sidx (list_sub (pl g ++ [dom x; tm x; one1 W]))).
Definition mke_ g (x h x' : map_) hx (e : map_) : eq_ * eq_ :=
  let p := cmp (Sone g x) e in
  (eqn (dom e) (pZ g) (along n_st 4 E2 Be (pl g ++ [dom x; tm x]) [dom x'; tm x'] [tm h; hx] (tm p)) (tm p) (constant n_st 4 E2 Be (pl g ++ [dom x; tm x]) [dom x'; tm x'] [tm h; hx] (tm p)),
   thn (post_ (Sone_eq g x) e) (one_l e)).
Definition mke g x h x' hx e (u : eq_) : Tm name := let '(c, o) := mke_ g x h x' hx e in pf (path c [o; u]).
Definition une g x h x' hx e e' (he : Tm name) : eq_ := let '(c, o) := mke_ g x h x' hx e in
  path (turn o) [turn c; eqn (dom e) (pZ g) (lhs c) (tm (cmp (Smap g x h x' hx) e')) he].

Definition D0 : list (Ty name) := [star; star; ob 0 1; star; star; ob 4 1; star; ob 6 1; ob 4 6; eqv (ob 4 1) (v 5) (comp (v 4) (v 6) (v 8) (v 1) (v 7));
  hom (Cm (par (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5)) (v 3)].
Definition gg := par (v 0) (v 1) (v 2) (v 3).
Definition x0 := mp (v 4) (v 1) (v 5). Definition x0' := mp (v 6) (v 1) (v 7). Definition h0 := mp (v 4) (v 6) (v 8).
Definition ux0 := eqn (v 4) (v 1) (v 5) (tm (cmp h0 x0')) (v 9).
Definition hx0 := mkx gg x0 h0 ux0.



Definition e0 := mp (Cm gg (v 4) (v 5)) (v 3) (v 10).


(* Π, its structure, the lift with its cells, their usual forms *)
Definition Pi g : Tm name := at_head n_st s_form false 4 4 (sig_ix Ep) (list_sub (pl g)).
Definition xu g : map_ := mp (Pi g) (pP g) (at_head n_st s_gen false 4 5 (sig_ix Ep) (list_sub (pl g))).
Definition eu g : map_ := mp (Cm g (Pi g) (tm (xu g))) (pZ g) (at_head n_st s_gen false 4 6 (sig_ix Ep) (list_sub (pl g))).
Definition cur_ (g V x e : _) : Tm name := last_lift n_st 4 Ep g [V; x; e].
Definition curry g (x e : map_) : map_ := mp (dom x) (Pi g) (cur_ (pl g) (dom x) (tm x) (tm e)).
Definition kx g (x e : map_) : Tm name := nth 1 (last_lifts n_st 4 Ep (pl g) [dom x; tm x; tm e]) (v 0).
Definition ke g (x e : map_) : Tm name := nth 2 (last_lifts n_st 4 Ep (pl g) [dom x; tm x; tm e]) (v 0).
Definition cur_x g x e : eq_ := unx g x (curry g x e) (xu g) (kx g x e).
Definition cur_e g x e : eq_ := une g x (curry g x e) (xu g) (kx g x e) e (eu g) (ke g x e).
(* φ : V → Π with x ≡ φ ; x_Π is the lift of what it restricts to *)
Definition unc g (x phi : map_) hx : map_ := cmp (Smap g x phi (xu g) hx) (eu g).
Definition eta_C : Ty name := let P := at_head n_st s_form false 4 4 (sig_ix Ep) (list_sub (Row 0 4)) in eqv (hom (v 4) P) (v 7) (cur_ (Row 0 4) (v 4) (v 5) (v 6)).
Definition eta g (x phi : map_) hx : eq_ :=
  let e := unc g x phi hx in let c := curry g x e in
  eqn (dom x) (Pi g) (tm phi) (tm c)
    (former (n_st (mk_st s_unit false 4 0)) (d_ctx Ep [] (d_ty eta_C d_nil))
      (list_sub (pl g ++ [dom x; tm x; tm e] ++ [tm phi; hx; mke g x phi (xu g) hx e (same e)] ++ [refl_ n_cell (hom (dom x) (Pi g)) (tm c)]))).
(* t ; [x, e] ≡ [t ; x, S(t) ; e] *)
Definition restrict_ g (t x : map_) hx (e : map_) := cmp (Smap g (cmp t x) t x hx) e.
Definition hxr g (t x : map_) : Tm name := mkx g (cmp t x) t (same (cmp t x)).
Definition fuse g (t x e : map_) : eq_ :=
  let y := cmp t x in let hx := hxr g t x in let e' := restrict_ g t x hx e in
  eqn (dom t) (Pi g) (tm (cmp t (curry g x e))) (tm (curry g y e'))
    (former (n_st (mk_st s_nat true 4 0)) (d_ctx Ep [] (d_ty (natural_C 4 Ep (Brep.take 4 Ep) (Pi (par (v 0) (v 1) (v 2) (v 3))) (fun l => cur_ (Row 0 4) (nth 0 l (v 0)) (nth 1 l (v 0)) (nth 2 l (v 0)))) d_nil))
      (list_sub (pl g ++ [dom t; tm y; tm e'] ++ [dom x; tm x; tm e] ++ [tm t; hx; mke g y t x hx e' (same e')] ++
         [unit_l n_cell (dom t) (Pi g) (tm (curry g y e'))]))).

Definition D1 : list (Ty name) := [star; star; ob 0 1; star; star; star; ob 4 5; ob 5 1; hom (Cm gg (v 5) (v 7)) (v 3); hom (v 5) (Pi gg);
   eqv (ob 5 1) (v 7) (tm (cmp (mp (v 5) (Pi gg) (v 9)) (xu gg)))].
Definition t1 := mp (v 4) (v 5) (v 6). Definition x1 := mp (v 5) (v 1) (v 7). Definition e1 := mp (Cm gg (v 5) (v 7)) (v 3) (v 8). Definition f1 := mp (v 5) (Pi gg) (v 9).
Definition ux1 := eqn (v 5) (v 1) (v 7) (tm (cmp f1 (xu gg))) (v 10).


(* 2. O ⊔ O, for any O *)
Definition Two (O : Tm name) : Tm name := at_head n_st s_form true 1 1 (sig_ix two_sig) (list_sub [O]).
Definition inj (O : Tm name) (i : nat) : map_ := mp O (Two O) (at_head n_st s_gen true 1 (2 + i) (sig_ix two_sig) (list_sub [O])).
Definition copair (f0 f1 : map_) : map_ := mp (Two (dom f0)) (cod_ f0) (at_head n_st s_lift true 1 1 (sig_ix two_sig) (list_sub [dom f0; cod_ f0; tm f0; tm f1])).
Definition copair_at (f0 f1 : map_) i : eq_ := let f := if Nat.eqb i 0 then f0 else f1 in
  eqn (dom f0) (cod_ f0) (tm (cmp (inj (dom f0) i) (copair f0 f1))) (tm f)
    (usual_lift_cell_at n_st n_cell Kernel.bare_same Kernel.multimap true 1 (2 + i) (sig_ix two_sig) (list_sub [dom f0; cod_ f0; tm f0; tm f1])).
(* The component at the point i of h : O ⊔ O → X, from ι_i ; h ≡ t_i *)
Definition mkp (h : map_) (O : Tm name) (i : nat) (t : list (Tm name)) (hs : list (Tm name)) (a : eq_) : Tm name :=
  let E0 := Brep.take (2 + i) two_sig in let X := Two O in let pts := firstn i [tm (inj O 0)] in
  let ones := one1 X :: firstn i [subst_tm (one_at n_st n_cell Kernel.bare_same Kernel.multimap 1 two_sig 2) (list_sub [O; X; tm (inj O 0)])] in
  let sg := [O; X] ++ pts in let ta := cod_ h :: firstn i t in
  let c := eqn O (cod_ h) (along n_st 1 E0 (into_tau 1 E0 (v 0) 1) sg ta (tm h :: hs) (tm (inj O i))) (tm (cmp (inj O i) h))
    (carried n_st n_cell 1 E0 (v 0) 1 sg ta (tm h :: hs) (tm (inj O i)) ones) in
  pf (thn c a).
(* Two maps out of O ⊔ O that agree at the two points *)
Definition uniq_C : Ty name := eqv (hom (Two (v 0)) (v 1)) (v 4) (tm (copair (mp (v 0) (v 1) (v 2)) (mp (v 0) (v 1) (v 3)))).
Definition from_points (h f0 f1 : map_) (a0 a1 : eq_) : eq_ :=
  let O := dom f0 in let c := copair f0 f1 in let k0 := mkp h O 0 [tm f0] [] a0 in let k1 := mkp h O 1 [tm f0] [k0] a1 in
  eqn (Two O) (cod_ h) (tm h) (tm c) (former (n_st (mk_st s_unit true 1 0)) (d_ctx two_sig [] (d_ty uniq_C d_nil))
    (list_sub ([O; cod_ h; tm f0; tm f1] ++ [tm h; k0; k1] ++ [refl_ n_cell (hom (Two O) (cod_ h)) (tm c)]))).
Definition by_points O (f g : map_) (a0 a1 : eq_) : eq_ :=
  let g0 := cmp (inj O 0) g in let g1 := cmp (inj O 1) g in thn (from_points f g0 g1 a0 a1) (turn (from_points g g0 g1 (same g0) (same g1))).
Definition D2 : list (Ty name) := [star; star; hom (Two (v 0)) (v 1); hom (Two (v 0)) (v 1);
  eqv (ob 0 1) (tm (cmp (inj (v 0) 0) (mp (Two (v 0)) (v 1) (v 2)))) (tm (cmp (inj (v 0) 0) (mp (Two (v 0)) (v 1) (v 3))));
  eqv (ob 0 1) (tm (cmp (inj (v 0) 1) (mp (Two (v 0)) (v 1) (v 2)))) (tm (cmp (inj (v 0) 1) (mp (Two (v 0)) (v 1) (v 3))))].
Definition f2 := mp (Two (v 0)) (v 1) (v 2). Definition g2 := mp (Two (v 0)) (v 1) (v 3).
Definition a2 i := let l := cmp (inj (v 0) i) f2 in let r := cmp (inj (v 0) i) g2 in eqn (v 0) (v 1) (tm l) (tm r) (v (4 + i)).



(* 3. Over ⊤: every two cells of type ≡ between maps V → ⊤ are joined, so the component of a map at
   x does not matter, and equal maps V → V′ give equal maps N ↓ V → Z *)
Definition top_same (V f g k k' : Tm name) : Tm name :=
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 6)]
    (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5) [V; top_; f; g; k; k'; top_cc V f g; top_prop V f g k; top_prop V f g k'].
Definition raw_x g (x h x' : map_) : eq_ := eqn (dom x) (pP g) (along1 g (dom x) (cod_ h) (tm h) (tm (p1 (dom x) x))) (tm (cmp h x')) (v 0).
Definition raw_ty g x h x' := eq_ty (raw_x g x h x').
Definition Sx g x h x' hx e := cmp (Smap g x h x' hx) e.
(* generic: N, n : N → ⊤, Z, V, x, V′, x′, e, φ, hx *)
Definition tg := par (v 0) top_ (v 1) (v 2).
Definition tx := mp (v 3) top_ (v 4). Definition tx' := mp (v 5) top_ (v 6). Definition te := mp (Cm tg (v 5) (v 6)) (v 2) (v 7). Definition tphi := mp (v 3) (v 5) (v 8).
Definition Ct : list (Ty name) := [star; hom (v 0) top_; star; star; hom (v 3) top_; star; hom (v 5) top_; hom (Cm tg (v 5) (v 6)) (v 2); ob 3 5; raw_ty tg tx tphi tx'].
Definition SC := Cm tg (v 3) (v 4).
(* hx ≡ hx′ gives S(φ, hx) ; e ≡ S(φ, hx′) ; e *)
Definition comp_free_g : Tm name := (* over Ct and a second hx at 10 *)
  let r := raw_x tg tx tphi tx' in let l y := tm (Sx tg tx tphi tx' y te) in
  ind n_cell (ctx_of Ct) (eq_ty r) (v 9) (eqv (hom SC (v 2)) (l (v 9)) (l (v 10))) false
    (list_sub (Row 0 11 ++ [top_same (from r) (lhs r) (rhs r) (v 9) (v 10); refl_ n_cell (hom SC (v 2)) (l (v 9))])).
Definition Ct' := Ct ++ [raw_ty tg tx tphi tx'].
Definition comp_free_e := eqn SC (v 2) (tm (Sx tg tx tphi tx' (v 9) te)) (tm (Sx tg tx tphi tx' (v 10) te)) comp_free_g.

Definition comp_free g x h x' e hx hx' : eq_ := eqn (Cm g (dom x) (tm x)) (pZ g) (tm (Sx g x h x' hx e)) (tm (Sx g x h x' hx' e))
  (subst_tm comp_free_g (list_sub [pN g; pn g; pZ g; dom x; tm x; dom x'; tm x'; tm e; tm h; hx; hx'])).
(* φ ≡ y gives S(φ, hx) ; e ≡ S(y, hy) ; e, for any hx and hy *)
Definition moved_x (y c : Tm name) : Tm name := let py := mp (v 3) (v 5) y in
  mkx tg tx py (path (unx tg tx tphi tx' (v 9)) [post_ (eqn (v 3) (v 5) (v 8) y c) tx']).
Definition moved_C : Ty name := eqv (hom SC (v 2)) (tm (Sx tg tx tphi tx' (v 9) te)) (tm (Sx tg tx (mp (v 3) (v 5) (v 10)) tx' (moved_x (v 10) (v 11)) te)).
Definition moved_g : Tm name := ind n_cell (ctx_of Ct) (ob 3 5) (v 8) moved_C false
  (list_sub (Row 0 12 ++ [pf (comp_free tg tx tphi tx' te (v 9) (moved_x (v 8) (refl_ n_cell (ob 3 5) (v 8))))])).
Definition Cm' := Ct ++ [ob 3 5; eqv (ob 3 5) (v 8) (v 10)].

Definition Smap_eq g x h h' x' e hx hx' (c : eq_) : eq_ :=
  let s := list_sub [pN g; pn g; pZ g; dom x; tm x; dom x'; tm x'; tm e; tm h; hx; tm h'; pf c] in
  let hm := subst_tm (moved_x (v 10) (v 11)) s in
  thn (eqn (Cm g (dom x) (tm x)) (pZ g) (tm (Sx g x h x' hx e)) (tm (Sx g x h' x' hm e)) (subst_tm moved_g s)) (comp_free g x h' x' e hm hx').
Definition Cs := Cm' ++ [raw_ty tg tx (mp (v 3) (v 5) (v 10)) tx'].


(* 4. Maps N ↓ V → Z are equal if their curries are; maps out of N ↓ (O ⊔ O), by cases *)
Definition uncurried g x (e e' : map_) (c : eq_) : eq_ :=
  let h := curry g x e in let h' := curry g x e' in
  path (cur_e g x e) [Smap_eq g x h h' (xu g) (eu g) (kx g x e) (kx g x e') c; turn (cur_e g x e')].
(* e ≡ e′ gives [x, e] ≡ [x, e′] *)
Definition Cc : list (Ty name) := [star; star; ob 0 1; star; star; ob 4 1; hom (Cm gg (v 4) (v 5)) (v 3)].
Definition cur_cong_g : Tm name := let c y := cur_ (Row 0 4) (v 4) (v 5) y in let H := hom (v 4) (Pi gg) in
  ind n_cell (ctx_of Cc) (hom (Cm gg (v 4) (v 5)) (v 3)) (v 6) (eqv H (c (v 6)) (c (v 7))) false (list_sub (Row 0 9 ++ [refl_ n_cell H (c (v 6))])).
Definition cur_cong g x (e : eq_) : eq_ := let c := curry g x (lhs_m e) in let c' := curry g x (rhs_m e) in
  eqn (dom c) (cod_ c) (tm c) (tm c') (subst_tm cur_cong_g (list_sub (pl g ++ [dom x; tm x; lhs e; rhs e; pf e]))).
Section Cases.
Context (g : params) (O : Tm name) (x : map_ (K := name)).
Definition at_ i := cmp (inj O i) x.
(* The restriction of f to the point i, a map out of N ↓ O *)
Definition Si i : map_ := Smap g (at_ i) (inj O i) x (hxr g (inj O i) x).
Definition restr_ i f := cmp (Si i) f.
Section Glue.
Context (e0 e1 : map_ (K := name)).
Let c0 := curry g (at_ 0) e0. Let c1 := curry g (at_ 1) e1.
Definition glue_ := copair c0 c1.
Definition glue_x : eq_ := let a i e := path (cur_x g (at_ i) e) [post_ (turn (copair_at c0 c1 i)) (xu g); assoc (inj O i) glue_ (xu g)] in
  by_points O x (cmp glue_ (xu g)) (a 0 e0) (a 1 e1).
Definition by_cases : map_ := unc g x glue_ (mkx g x glue_ glue_x).
Definition by_cases_at i : eq_ := let e := if Nat.eqb i 0 then e0 else e1 in let ii := inj O i in
  uncurried g (at_ i) (restr_ i by_cases) e
    (path (turn (fuse g ii x by_cases)) [pre_ ii (turn (eta g x glue_ (mkx g x glue_ glue_x))); copair_at c0 c1 i]).
End Glue.
(* Two maps out of N ↓ (O ⊔ O) that agree at the two points *)
Definition agree (f f' : map_) (a0 a1 : eq_) : eq_ :=
  let b i a := path (fuse g (inj O i) x f) [cur_cong g (at_ i) a; turn (fuse g (inj O i) x f')] in
  uncurried g x f f' (by_points O (curry g x f) (curry g x f') (b 0 a0) (b 1 a1)).
End Cases.
(* Instances *)
Section Instances.
Context (D : Ctx name) (wD : ok_ctx name T D).
Local Notation ok_ := (ok_tm name T D). Local Notation good := (good D). Local Notation goodm := (goodm D).
Lemma top_ok : ok_ top_ star.
Proof. apply (inst D [] top_ star []); [vm_compute; reflexivity|constructor|reflexivity|reflexivity]. Qed.
Definition goodg g := (ok_ (pN g) star * ok_ (pP g) star * ok_ (pn g) (hom (pN g) (pP g)) * ok_ (pZ g) star)%type.
Tactic Notation "leaf" uconstr(P) uconstr(e) uconstr(l) := unfold Equations.good; apply (inst D P (pf e) (eq_ty e) l); [vm_compute; reflexivity|args|vm_compute; reflexivity|vm_compute; reflexivity].
Tactic Notation "leafm" uconstr(P) uconstr(t) uconstr(A) uconstr(l) := apply (inst D P t A l); [vm_compute; reflexivity|args|vm_compute; reflexivity|vm_compute; reflexivity].
(* (V, x, e) over N, P, n, Z *)
Definition PC : list (Ty name) := [star; star; ob 0 1; star; star; ob 4 1; hom (Cm gg (v 4) (v 5)) (v 3)].
Definition xC := mp (v 4) (v 1) (v 5). Definition eC := mp (Cm gg (v 4) (v 5)) (v 3) (v 6).
Section Par.
Context (N P n Z : Tm name). Let g := par N P n Z.
Context (gN : ok_ N star) (gP : ok_ P star) (gn : ok_ n (hom N P)) (gZ : ok_ Z star).
Lemma Pi_ok : ok_ (Pi g) star * ok_ (tm (xu g)) (hom (Pi g) P) * ok_ (tm (eu g)) (hom (Cm g (Pi g) (tm (xu g))) Z).
Proof. repeat split; [leafm [star; star; ob 0 1; star] (Pi gg) (@star name) [N; P; n; Z]|leafm [star; star; ob 0 1; star] (tm (xu gg)) (hom (Pi gg) (v 1)) [N; P; n; Z]|
  leafm [star; star; ob 0 1; star] (tm (eu gg)) (hom (Cm gg (Pi gg) (tm (xu gg))) (v 3)) [N; P; n; Z]]. Qed.
Lemma Cm_ok V x : ok_ V star -> ok_ x (hom V P) -> ok_ (Cm g V x) star.
Proof. intros. leafm [star; star; ob 0 1; star; ob 3 1] (ext_head n_st true (v 0) (v 1) (v 2) (v 3) (v 4)) (@star name) [N; P; n; V; x]. Qed.
Section Structure.
Context (V x e : Tm name) (dV : ok_ V star) (dx : ok_ x (hom V P)) (de : ok_ e (hom (Cm g V x) Z)).
Let X := mp V P x. Let E_ := mp (Cm g V x) Z e.
Lemma curry_ok : goodm (curry g X E_).
Proof. pose proof Pi_ok as [[p1 _] _]. repeat split; [exact dV|exact p1|]. leafm PC (tm (curry gg xC eC)) (hom (v 4) (Pi gg)) [N; P; n; Z; V; x; e]. Qed.
Lemma cur_x_ok : good (cur_x g X E_). Proof. leaf PC (cur_x gg xC eC) [N; P; n; Z; V; x; e]. Qed.
Lemma cur_e_ok : good (cur_e g X E_). Proof. leaf PC (cur_e gg xC eC) [N; P; n; Z; V; x; e]. Qed.
Lemma kx_ok : ok_ (kx g X E_) (raw_ty g X (curry g X E_) (xu g)).
Proof. leafm PC (kx gg xC eC) (raw_ty gg xC (curry gg xC eC) (xu gg)) [N; P; n; Z; V; x; e]. Qed.
Lemma cur_cong_ok e' c : ok_ e' (hom (Cm g V x) Z) -> ok_ c (eqv (hom (Cm g V x) Z) e e') -> good (cur_cong g X (eqn (Cm g V x) Z e e' c)).
Proof. intros. leaf (PC ++ [hom (Cm gg (v 4) (v 5)) (v 3); eqv (hom (Cm gg (v 4) (v 5)) (v 3)) (v 6) (v 7)]) (cur_cong gg xC (eqn (Cm gg (v 4) (v 5)) (v 3) (v 6) (v 7) (v 8))) [N; P; n; Z; V; x; e; e'; c]. Qed.
End Structure.
(* t : A → V *)
Section Restrict.
Context (A V t x : Tm name) (dA : ok_ A star) (dV : ok_ V star) (dt : ok_ t (hom A V)) (dx : ok_ x (hom V P)).
Definition PR : list (Ty name) := [star; star; ob 0 1; star; star; star; ob 4 5; ob 5 1].
Let tt_ := mp A V t. Let X := mp V P x.
Definition tR := mp (v 4) (v 5) (v 6). Definition xR := mp (v 5) (v 1) (v 7).
Lemma SR_ok : goodm (Smap g (cmp tt_ X) tt_ X (hxr g tt_ X)).
Proof.
  repeat split; [leafm PR (dom (Smap gg (cmp tR xR) tR xR (hxr gg tR xR))) (@star name) [N; P; n; Z; A; V; t; x]
    |leafm PR (cod_ (Smap gg (cmp tR xR) tR xR (hxr gg tR xR))) (@star name) [N; P; n; Z; A; V; t; x]|].
  leafm PR (tm (Smap gg (cmp tR xR) tR xR (hxr gg tR xR))) (hom (dom (Smap gg (cmp tR xR) tR xR (hxr gg tR xR))) (cod_ (Smap gg (cmp tR xR) tR xR (hxr gg tR xR)))) [N; P; n; Z; A; V; t; x].
Qed.
Lemma fuse_ok e : ok_ e (hom (Cm g V x) Z) -> good (fuse g tt_ X (mp (Cm g V x) Z e)).
Proof. intros. leaf (PR ++ [hom (Cm gg (v 5) (v 7)) (v 3)]) (fuse gg tR xR (mp (Cm gg (v 5) (v 7)) (v 3) (v 8))) [N; P; n; Z; A; V; t; x; e]. Qed.
End Restrict.
(* φ : V → Π with u : x ≡ φ ; x_Π *)
Section Phi.
Context (V x phi u : Tm name) (dV : ok_ V star) (dx : ok_ x (hom V P)) (dp : ok_ phi (hom V (Pi g))).
Let X := mp V P x. Let F := mp V (Pi g) phi.
Context (du : ok_ u (eqv (hom V P) x (tm (cmp F (xu g))))).
Definition PF : list (Ty name) := [star; star; ob 0 1; star; star; ob 4 1; hom (v 4) (Pi gg); eqv (ob 4 1) (v 5) (tm (cmp (mp (v 4) (Pi gg) (v 6)) (xu gg)))].
Definition fF := mp (v 4) (Pi gg) (v 6). Definition uF := eqn (v 4) (v 1) (v 5) (tm (cmp fF (xu gg))) (v 7).
Let U := eqn V P x (tm (cmp F (xu g))) u.
Lemma unc_ok : goodm (unc g X F (mkx g X F U)).
Proof.
  repeat split; [now apply Cm_ok|exact gZ|].
  leafm PF (tm (unc gg xC fF (mkx gg xC fF uF))) (hom (Cm gg (v 4) (v 5)) (v 3)) [N; P; n; Z; V; x; phi; u].
Qed.
Lemma eta_ok : good (eta g X F (mkx g X F U)).
Proof. leaf PF (eta gg xC fF (mkx gg xC fF uF)) [N; P; n; Z; V; x; phi; u]. Qed.
End Phi.
End Par.
Section Points.
Context (O X : Tm name) (dO : ok_ O star) (dX : ok_ X star).
Lemma inj_ok i : i < 2 -> goodm (inj O i).
Proof.
  intros lt. destruct i as [|[|i]]; [| |exfalso; now do 2 apply PeanoNat.Nat.succ_lt_mono in lt].
  - repeat split; [exact dO|leafm [@star name] (Two (v 0)) (@star name) [O]|leafm [@star name] (tm (inj (v 0) 0)) (hom (v 0) (Two (v 0))) [O]].
  - repeat split; [exact dO|leafm [@star name] (Two (v 0)) (@star name) [O]|leafm [@star name] (tm (inj (v 0) 1)) (hom (v 0) (Two (v 0))) [O]].
Qed.
Lemma copair_ok a b : ok_ a (hom O X) -> ok_ b (hom O X) -> goodm (copair (mp O X a) (mp O X b)).
Proof.
  intros. repeat split; [leafm [@star name] (Two (v 0)) (@star name) [O]|exact dX|].
  leafm [star; star; ob 0 1; ob 0 1] (tm (copair (mp (v 0) (v 1) (v 2)) (mp (v 0) (v 1) (v 3)))) (hom (Two (v 0)) (v 1)) [O; X; a; b].
Qed.
Lemma copair_at_ok a b i : ok_ a (hom O X) -> ok_ b (hom O X) -> i < 2 -> good (copair_at (mp O X a) (mp O X b) i).
Proof.
  intros da db lt. destruct i as [|[|i]]; [| |exfalso; now do 2 apply PeanoNat.Nat.succ_lt_mono in lt].
  - leaf [star; star; ob 0 1; ob 0 1] (copair_at (mp (v 0) (v 1) (v 2)) (mp (v 0) (v 1) (v 3)) 0) [O; X; a; b].
  - leaf [star; star; ob 0 1; ob 0 1] (copair_at (mp (v 0) (v 1) (v 2)) (mp (v 0) (v 1) (v 3)) 1) [O; X; a; b].
Qed.
Lemma by_points_ok f h a0 a1 : ok_ f (hom (Two O) X) -> ok_ h (hom (Two O) X) ->
  let e i a := eqn O X (tm (cmp (inj O i) (mp (Two O) X f))) (tm (cmp (inj O i) (mp (Two O) X h))) a in
  good (e 0 a0) -> good (e 1 a1) -> good (by_points O (mp (Two O) X f) (mp (Two O) X h) (e 0 a0) (e 1 a1)).
Proof. cbv zeta. intros. parts. leaf D2 (by_points (v 0) f2 g2 (a2 0) (a2 1)) [O; X; f; h; a0; a1]. Qed.
End Points.
Section Top.
Context (N n Z : Tm name) (gN : ok_ N star) (gn : ok_ n (hom N top_)) (gZ : ok_ Z star).
Let g := par N top_ n Z.
Local Notation gT := top_ok.
Lemma Smap_eq_ok V x V' x' e h hx h' c hx' : ok_ V star -> ok_ x (hom V top_) -> ok_ V' star -> ok_ x' (hom V' top_) -> ok_ e (hom (Cm g V' x') Z) ->
  let X := mp V top_ x in let X' := mp V' top_ x' in ok_ h (hom V V') -> ok_ h' (hom V V') ->
  ok_ hx (raw_ty g X (mp V V' h) X') -> ok_ hx' (raw_ty g X (mp V V' h') X') -> ok_ c (eqv (hom V V') h h') ->
  good (Smap_eq g X (mp V V' h) (mp V V' h') X' (mp (Cm g V' x') Z e) hx hx' (eqn V V' h h' c)).
Proof. cbv zeta. intros. leaf Cs (Smap_eq tg tx tphi (mp (v 3) (v 5) (v 10)) tx' te (v 9) (v 12) (eqn (v 3) (v 5) (v 8) (v 10) (v 11))) [N; n; Z; V; x; V'; x'; e; h; hx; h'; c; hx']. Qed.
Ltac by_parts := repeat split; first [assumption | exact top_ok | apply Cm_ok; assumption].
Lemma uncurried_ok V x e e' c : ok_ V star -> ok_ x (hom V top_) -> ok_ e (hom (Cm g V x) Z) -> ok_ e' (hom (Cm g V x) Z) ->
  let X := mp V top_ x in let E_ y := mp (Cm g V x) Z y in good c -> from c = V -> to c = Pi g -> lhs c = tm (curry g X (E_ e)) -> rhs c = tm (curry g X (E_ e')) ->
  good (uncurried g X (E_ e) (E_ e') c).
Proof.
  intros dV dx de de' X E_ dc f1 f2 f3 f4. destruct c as [a b l r c]. cbn [from to lhs rhs] in *. subst a b l r. unfold uncurried, path.
  pose proof top_ok as gP. destruct (Pi_ok N top_ n Z gN gP gn gZ) as [[p1 p2] p3].
  destruct (curry_ok N top_ n Z gN gP gn gZ V x e dV dx de) as [_ c1]. destruct (curry_ok N top_ n Z gN gP gn gZ V x e' dV dx de') as [_ c2].
  assert (S_ : good (Smap_eq g X (curry g X (E_ e)) (curry g X (E_ e')) (xu g) (eu g) (kx g X (E_ e)) (kx g X (E_ e')) (eqn V (Pi g) (tm (curry g X (E_ e))) (tm (curry g X (E_ e'))) c))).
  { apply Smap_eq_ok; auto; now apply kx_ok. }
  apply good_thn; [exact wD| |apply good_turn; [exact wD|now apply cur_e_ok]|reflexivity..].
  apply good_thn; [exact wD|now apply cur_e_ok|exact S_|reflexivity..].
Qed.
Section CaseOk.
Context (O x : Tm name) (dO : ok_ O star) (dx : ok_ x (hom (Two O) top_)).
Let X := mp (Two O) top_ x.
Lemma two_ok : ok_ (Two O) star. Proof. exact (snd (fst (inj_ok O dO 0 ltac:(repeat constructor)))). Qed.
Lemma at_ok i : i < 2 -> goodm (at_ O X i).
Proof. intros lt. apply good_cmp; [now apply inj_ok| |reflexivity]. repeat split; [exact two_ok|exact top_ok|exact dx]. Qed.
Lemma restr_ok i f : i < 2 -> ok_ f (hom (Cm g (Two O) x) Z) -> goodm (restr_ g O X i (mp (Cm g (Two O) x) Z f)).
Proof.
  intros lt df. destruct (inj_ok O dO i lt) as [_ ii].
  pose proof (SR_ok N top_ n Z gN top_ok gn gZ O (Two O) (tm (inj O i)) x dO two_ok ii dx) as s.
  apply good_cmp; [exact s| |reflexivity]. repeat split; [exact (snd (fst s))|exact gZ|exact df].
Qed.
Lemma agree_ok f f' a0 a1 : ok_ f (hom (Cm g (Two O) x) Z) -> ok_ f' (hom (Cm g (Two O) x) Z) ->
  let F y := mp (Cm g (Two O) x) Z y in let e i a := eqn (Cm g O (tm (at_ O X i))) Z (tm (restr_ g O X i (F f))) (tm (restr_ g O X i (F f'))) a in
  good (e 0 a0) -> good (e 1 a1) -> good (agree g O X (F f) (F f') (e 0 a0) (e 1 a1)).
Proof.
  intros df df' F e d0 d1. unfold agree.
  pose proof top_ok as gP. destruct (Pi_ok N top_ n Z gN gP gn gZ) as [[p1 p2] p3].
  destruct (curry_ok N top_ n Z gN gP gn gZ (Two O) x f two_ok dx df) as [_ c1]. destruct (curry_ok N top_ n Z gN gP gn gZ (Two O) x f' two_ok dx df') as [_ c2].
  assert (b : forall i a, i < 2 -> good (e i a) -> good (path (fuse g (inj O i) X (F f)) [cur_cong g (at_ O X i) (e i a); turn (fuse g (inj O i) X (F f'))])).
  { intros i a lt da. unfold path. destruct (at_ok i lt) as [_ dxi]. destruct (inj_ok O dO i lt) as [_ ii].
    destruct (restr_ok i f lt df) as [_ r1]. destruct (restr_ok i f' lt df') as [_ r2].
    pose proof (fuse_ok N top_ n Z gN gP gn gZ O (Two O) (tm (inj O i)) x dO two_ok ii dx f df) as u1.
    pose proof (fuse_ok N top_ n Z gN gP gn gZ O (Two O) (tm (inj O i)) x dO two_ok ii dx f' df') as u2.
    pose proof (cur_cong_ok N top_ n Z gN gP gn gZ O (tm (at_ O X i)) (tm (restr_ g O X i (F f))) dO dxi r1 (tm (restr_ g O X i (F f'))) a r2 da) as u3.
    apply good_thn; [exact wD| |apply good_turn; [exact wD|exact u2]|reflexivity..]. apply good_thn; [exact wD|exact u1|exact u3|reflexivity..]. }
  apply uncurried_ok; auto using two_ok. set (b0 := path _ _). set (b1 := path _ _).
  exact (by_points_ok O (Pi g) dO p1 (tm (curry g X (F f))) (tm (curry g X (F f'))) (pf b0) (pf b1) c1 c2 (b 0 a0 ltac:(repeat constructor) d0) (b 1 a1 ltac:(repeat constructor) d1)).
Qed.
Section GlueOk.
Context (k0 k1 : Tm name).
Let E_ i k := mp (Cm g O (tm (at_ O X i))) Z k.
Context (dk0 : ok_ k0 (hom (Cm g O (tm (at_ O X 0))) Z)) (dk1 : ok_ k1 (hom (Cm g O (tm (at_ O X 1))) Z)).
Let e0 := E_ 0 k0. Let e1 := E_ 1 k1.
Lemma glue_ok : goodm (glue_ g O X e0 e1) * good (glue_x g O X e0 e1).
Proof.
  pose proof top_ok as gP. destruct (Pi_ok N top_ n Z gN gP gn gZ) as [[p1 p2] p3].
  assert (l0 : 0 < 2) by repeat constructor. assert (l1 : 1 < 2) by repeat constructor.
  destruct (at_ok 0 l0) as [_ x0]. destruct (at_ok 1 l1) as [_ x1].
  destruct (curry_ok N top_ n Z gN gP gn gZ O _ k0 dO x0 dk0) as [_ c0]. destruct (curry_ok N top_ n Z gN gP gn gZ O _ k1 dO x1 dk1) as [_ c1].
  pose proof (copair_ok O (Pi g) dO p1 _ _ c0 c1) as cp.
  assert (gx : goodm (xu g)) by (repeat split; auto).
  assert (px : goodm (cmp (glue_ g O X e0 e1) (xu g))) by (apply good_cmp; [exact cp|exact gx|reflexivity]).
  split; [exact cp|]. unfold glue_x.
  assert (s0 : good (path (cur_x g (at_ O X 0) e0) [post_ (turn (copair_at (curry g (at_ O X 0) e0) (curry g (at_ O X 1) e1) 0)) (xu g); assoc (inj O 0) (glue_ g O X e0 e1) (xu g)])).
  { unfold path. apply good_thn; [exact wD| |apply good_assoc; [now apply inj_ok|exact cp|exact gx|reflexivity|reflexivity]|reflexivity..].
    apply good_thn; [exact wD|now apply cur_x_ok| |reflexivity..]. apply good_post; [exact wD| |exact gx|reflexivity]. apply good_turn; [exact wD|now apply copair_at_ok]. }
  assert (s1 : good (path (cur_x g (at_ O X 1) e1) [post_ (turn (copair_at (curry g (at_ O X 0) e0) (curry g (at_ O X 1) e1) 1)) (xu g); assoc (inj O 1) (glue_ g O X e0 e1) (xu g)])).
  { unfold path. apply good_thn; [exact wD| |apply good_assoc; [now apply inj_ok|exact cp|exact gx|reflexivity|reflexivity]|reflexivity..].
    apply good_thn; [exact wD|now apply cur_x_ok| |reflexivity..]. apply good_post; [exact wD| |exact gx|reflexivity]. apply good_turn; [exact wD|now apply copair_at_ok]. }
  exact (by_points_ok O top_ dO gP x (tm (cmp (glue_ g O X e0 e1) (xu g))) _ _ dx (snd px) s0 s1).
Qed.
Theorem by_cases_ok : goodm (by_cases g O X e0 e1).
Proof. destruct glue_ok as [[_ p] u]. pose proof top_ok. now apply unc_ok; [| | | | |exact dx| |]; auto using two_ok. Qed.
Theorem by_cases_at_ok i : i < 2 -> good (by_cases_at g O X e0 e1 i).
Proof.
  intros lt. pose proof top_ok as gP. destruct glue_ok as [[_ p] u]. destruct (Pi_ok N top_ n Z gN gP gn gZ) as [[p1 p2] p3].
  destruct by_cases_ok as [_ F]. destruct (at_ok i lt) as [_ xi]. destruct (inj_ok O dO i lt) as [_ ii]. destruct (restr_ok i _ lt F) as [_ r].
  assert (l0 : 0 < 2) by repeat constructor. assert (l1 : 1 < 2) by repeat constructor.
  destruct (at_ok 0 l0) as [_ x0]. destruct (at_ok 1 l1) as [_ x1].
  destruct (curry_ok N top_ n Z gN gP gn gZ O _ k0 dO x0 dk0) as [_ c0]. destruct (curry_ok N top_ n Z gN gP gn gZ O _ k1 dO x1 dk1) as [_ c1].
  pose proof (fuse_ok N top_ n Z gN gP gn gZ O (Two O) (tm (inj O i)) x dO two_ok ii dx _ F) as u1.
  pose proof (eta_ok N top_ n Z gN gP gn gZ (Two O) x _ _ two_ok dx p u) as u2.
  pose proof (copair_at_ok O (Pi g) dO p1 _ _ i c0 c1 lt) as u3.
  assert (q : good (path (turn (fuse g (inj O i) X (by_cases g O X e0 e1))) [pre_ (inj O i) (turn (eta g X (glue_ g O X e0 e1) (mkx g X (glue_ g O X e0 e1) (glue_x g O X e0 e1)))); copair_at (curry g (at_ O X 0) e0) (curry g (at_ O X 1) e1) i])).
  { unfold path. apply good_thn; [exact wD| |exact u3|reflexivity..]. apply good_thn; [exact wD|now apply good_turn| |reflexivity..].
    apply good_pre; [exact wD|now apply inj_ok|now apply good_turn|reflexivity]. }
  unfold by_cases_at. destruct i as [|[|i]]; [| |exfalso; now do 2 apply PeanoNat.Nat.succ_lt_mono in lt]; cbn [Nat.eqb]; apply uncurried_ok; auto; reflexivity.
Qed.
End GlueOk.
End CaseOk.
End Top.
End Instances.
