(* The calculation that makes the total object of the universal cover a point, over an abstract
   context (Core/CoverTotal.v puts the cover in).

   The data ([Ql], [Qc]): Z with s : Z → Z; U with up, leg : U → Z; two points r_i : C_i → U with
   r_i ; up ≡ p_i, r_i ; leg ≡ p_i ; e_i for e₀ = 1 and e₁ = s, and an inverse c_i of p_i; E with
   ι_B, ι_C : Z → E and glue : up ; ι_B ≡ leg ; ι_C; z′ : ⊤ → E. The glue at the points gives
   γ_i : ι_B ≡ e_i ; ι_C ([gaQ], by Core/FullyFaithful.v), and so u : s ; ι_B ≡ ι_B ([uBQ]). Last,
   b : ι_B ≡ ! ; z′ with s ◃ b ≡ u · b · u′⁻¹, u′ the cell s ; (! ; z′) ≡ ! ; z′.

   Then d : ι_C ≡ ! ; z′ by γ₀ and b, and P : up ; ι_B ≡ leg ; ι_C is b, then a cell from ⊤, then d⁻¹.
     [at_points]  r_i ◃ P ≡ r_i ◃ glue for i = 0, 1 (at 1 this is the value of b at s)
     [KKq_ok]     if P ≡ glue, then ! ; z′ : E → E with b and d is a morphism of the cocone E, in the
                  form that `push_fuse` of Core/PushMaps.v takes
   Section 1 is a tool: two composites of cells in one hom-object are compared by one coherence. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.TopGroupoid Core.CircleExamples Core.FamilyCases Core.PushMaps Core.FullyFaithful.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. The tool *)
(* Comparing two composites in one hom-object: [es] is a tree of cells, each (i, d, e) with e from the
   node i to a new node (d = true) or from the new node to i; [ss] are cells (i, j, x, F, t) with
   t : x ≡ F, for F a composite of the cells before it. Then any two composites are joined *)
Definition edge := (nat * bool * eq_ (K := name))%type.
Definition cells := (nat -> eq_ (K := name)) -> (nat -> eq_ (K := name)) -> eq_ (K := name).
Definition solved_ := (nat * nat * eq_ (K := name) * cells * Tm name)%type.
Definition nd i := v (match i with 0 => 2 | S k => 3 + 2 * k end).
Definition ge (es : list edge) k : eq_ (K := name) := match nth_error es k with Some (i, d, _) => if d : bool then eqn (v 0) (v 1) (nd i) (nd (S k)) (v (4 + 2 * k)) else eqn (v 0) (v 1) (nd (S k)) (nd i) (v (4 + 2 * k)) | None => eqn (v 0) (v 0) (v 0) (v 0) (v 0) end.
Definition gs_ (n : nat) (ss : list solved_) m : eq_ (K := name) := match nth_error ss m with Some (i, j, _, _, _) => eqn (v 0) (v 1) (nd i) (nd j) (v (3 + 2 * n + 2 * m)) | None => eqn (v 0) (v 0) (v 0) (v 0) (v 0) end.
Definition ar_ (es : list edge) (ss : list solved_) : list (Tm name) := match es with
  | (_, d, e) :: _ => [from e; to e; if d : bool then lhs e else rhs e] | _ => [] end ++
  flat_map (fun '(_, d, e) => [if d : bool then rhs e else lhs e; pf e]) es ++ flat_map (fun '(_, _, x, _, t) => [pf x; t]) ss.
Definition calc (es : list edge) (ss : list solved_) (L R : cells) : Tm name := let n := length es in let g := ge es in let s := gs_ n ss in
  let D : list (Ty name) := [star; star; ob 0 1] ++ flat_map (fun k => [ob 0 1; eq_ty (g k)]) (seq 0 n) ++ flat_map (fun m => match nth_error ss m with Some (_, _, _, F, _) => [eq_ty (s m); eqv (eq_ty (s m)) (pf (s m)) (pf (F g s))] | None => [] end) (seq 0 (length ss)) in
  under D (eq_ty (L g s)) (pf (L g s)) (pf (R g s)) (ar_ es ss).
(* 2. The data, and the pieces of the calculation *)
(* The abstract form of the cover: Z = ℤ, s = suc; U with up, leg : U → Z; the two points r_i : C_i → U
   with r_i ; up ≡ p_i and r_i ; leg ≡ p_i ; e_i for e₀ = 1, e₁ = s; E with ι_B, ι_C and glue;
   γ_i : ι_B ≡ e_i ; ι_C, the glue at the points; b : ι_B ≡ ! ; z′ with its value at s *)
Definition zZ := v 0. Definition zs := mpv 0 0 1. Definition zU := v 2. Definition zup := mpv 2 0 3. Definition zlg := mpv 2 0 4.
Definition zC i := v (5 + i). Definition zr i := mp (zC i) zU (v (7 + i)). Definition zp i := mp (zC i) zZ (v (9 + i)).
Definition ze i := if Nat.eqb i 0 then id_ (K := name) zZ else zs.
Definition zrp i := eqn (zC i) zZ (tm (cmp (zr i) zup)) (tm (zp i)) (v (11 + i)). Definition zrl i := eqn (zC i) zZ (tm (cmp (zr i) zlg)) (tm (cmp (zp i) (ze i))) (v (13 + i)).
Definition zE := v 15. Definition zB := mpv 0 15 16. Definition zCc := mpv 0 15 17. Definition zgl := eqn zU zE (tm (cmp zup zB)) (tm (cmp zlg zCc)) (v 18).
Definition zpt := mp top_ zE (v 19). Definition zbg := mp zZ top_ (bang_ zZ). Definition zc := cmp zbg zpt.
Definition zga i := eqn zZ zE (v 16) (tm (cmp (ze i) zCc)) (v (20 + i)).
Definition ev i (F G : map_ (K := name)) (P : eq_ (K := name)) := path (turn (post_ (zrp i) F)) [assoc (zr i) zup F; pre_ (zr i) P; turn (assoc (zr i) zlg G); post_ (zrl i) G; assoc (zp i) (ze i) G].
Definition zb := eqn zZ zE (v 16) (tm zc) (v 24).
Definition ttc (V : Tm name) (f g : map_ (K := name)) := eqn V top_ (tm f) (tm g) (top_cc V (tm f) (tm g)).
Definition de0 := path (zga 0) [one_l zCc].
Definition uB := path (pre_ zs de0) [turn (zga 1)].
Definition uK := path (turn (assoc zs zbg zpt)) [post_ (ttc zZ (cmp zs zbg) zbg) zpt].
Definition Oml := let sq i := eqv (eq_ty (ev i zB zCc zgl)) (pf (pre_ (zp i) (zga i))) (pf (ev i zB zCc zgl)) in
  [star; ob 0 0; star; ob 2 0; ob 2 0; star; star; ob 5 2; ob 6 2; ob 5 0; ob 6 0; eq_ty (zrp 0); eq_ty (zrp 1); eq_ty (zrl 0); eq_ty (zrl 1); star; ob 0 15; ob 0 15; eq_ty zgl; hom top_ (v 15);
   eq_ty (zga 0); eq_ty (zga 1); sq 0; sq 1; eq_ty zb; eqv (eq_ty (pre_ zs zb)) (pf (pre_ zs zb)) (pf (path uB [zb; turn uK]))].
Definition Om := ctx_of Oml.
Definition dd := path (turn de0) [zb].
(* The value of ev at P: b, the map to ⊤, and d⁻¹ *)
Definition Omw := extend Om (eqv (hom zU top_) (tm (cmp zup zbg)) (tm (cmp zlg zbg))).
Definition zw := eqn zU top_ (tm (cmp zup zbg)) (tm (cmp zlg zbg)) (v 26).
Definition PP := path (pre_ zup zb) [turn (assoc zup zbg zpt); post_ zw zpt; assoc zlg zbg zpt; turn (pre_ zlg dd)].
Definition vv i := ttc zZ zbg (cmp (ze i) zbg).
Definition mm i := path (post_ (vv i) zpt) [assoc (ze i) zbg zpt].
Definition val i := path zb [mm i; turn (pre_ (ze i) dd)].
(* f ; (g ◃ k) against (f ; g) ◃ k *)
Definition S1 : list (Tm name) -> Tm name := fun args => let r := mpv 0 1 4 in let u := mpv 1 2 5 in let p := mpv 0 2 6 in let k := eqvv 2 3 (v 8) (v 9) 10 in let rp := eqvv 0 2 (tm (cmp r u)) (v 6) 7 in let F := mpv 2 3 8 in let H := mpv 2 3 9 in
  let l := pre_ r (pre_ u k) in let x := path (turn (assoc r u F)) [post_ rp F; pre_ p k; turn (post_ rp H); assoc r u H] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty rp; ob 2 3; ob 2 3; eq_ty k] (eq_ty l) (pf l) (pf x) args.
Definition s1 (r u : map_ (K := name)) (rp k : eq_ (K := name)) := S1 [dom r; cod_ r; cod_ u; to k; tm r; tm u; rhs rp; pf rp; lhs k; rhs k; pf k].
(* c ▹ (f ; g) against (c ▹ f) ▹ g *)
Definition S2 : list (Tm name) -> Tm name := fun args => let c := eqvv 0 1 (v 2) (v 3) 4 in let f := mpv 1 5 6 in let g := mpv 5 7 8 in let x := mpv 0 1 2 in let y := mpv 0 1 3 in
  let l := post_ c (cmp f g) in let r := path (turn (assoc x f g)) [post_ (post_ c f) g; assoc y f g] in
  under [star; star; ob 0 1; ob 0 1; eq_ty c; star; ob 1 5; star; ob 5 7] (eq_ty l) (pf l) (pf r) args.
Definition s2 (c : eq_ (K := name)) (f g : map_ (K := name)) := S2 [from c; to c; lhs c; rhs c; pf c; cod_ f; tm f; cod_ g; tm g].
(* f ◃ (c ▹ g) against (f ◃ c) ▹ g *)
Definition S3 : list (Tm name) -> Tm name := fun args => let f := mpv 0 1 2 in let c := eqvv 1 3 (v 4) (v 5) 6 in let g := mpv 3 7 8 in
  let l := pre_ f (post_ c g) in let r := path (turn (assoc f (mpv 1 3 4) g)) [post_ (pre_ f c) g; assoc f (mpv 1 3 5) g] in
  under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty c; star; ob 3 7] (eq_ty l) (pf l) (pf r) args.
Definition s3 (f : map_ (K := name)) (c : eq_ (K := name)) (g : map_ (K := name)) := S3 [dom f; cod_ f; tm f; to c; lhs c; rhs c; pf c; cod_ g; tm g].
(* 3. r_i ◃ P, read between p_i ; ι_B and p_i ; (e_i ; ι_C) *)
(* r ◃ of a chain, and of u ◃ k; c ▹ of a chain *)
Definition S5 : list (Tm name) -> Tm name := fun args => let r := mpv 0 1 2 in let e a b c := eqvv 1 3 (v a) (v b) c in let o := ob 1 3 in
  let b1 := e 4 5 6 in let a1 := e 7 5 8 in let w := e 7 9 10 in let a2 := e 9 11 12 in let d1 := e 13 11 14 in
  let l := pre_ r (path b1 [turn a1; w; a2; turn d1]) in let x := path (pre_ r b1) [turn (pre_ r a1); pre_ r w; pre_ r a2; turn (pre_ r d1)] in
  under [star; star; ob 0 1; star; o; o; eq_ty b1; o; eq_ty a1; o; eq_ty w; o; eq_ty a2; o; eq_ty d1] (eq_ty l) (pf l) (pf x) args.
Definition s5 (r : map_ (K := name)) (b1 a1 w a2 d1 : eq_ (K := name)) := S5 [dom r; cod_ r; tm r; to b1; lhs b1; rhs b1; pf b1; lhs a1; pf a1; rhs w; pf w; rhs a2; pf a2; lhs d1; pf d1].
(* the cell x_u ▹ z for u : U → Z₁ and rp : r ; u ≡ p *)
Definition xu_ (r u : map_ (K := name)) (rp : eq_ (K := name)) (g : map_ (K := name)) := path (turn (assoc r u g)) [post_ rp g].
Definition HX : list (Tm name) -> Tm name := fun args => let r := mpv 0 1 5 in let u := mpv 1 2 6 in let rp := eqvv 0 2 (tm (cmp r u)) (v 7) 8 in let p := mpv 0 2 7 in let g := mpv 2 3 9 in let z := mpv 3 4 10 in
  let l := post_ (xu_ r u rp g) z in let x := path (assoc r (cmp u g) z) [pre_ r (assoc u g z); turn (assoc r u (cmp g z)); post_ rp (cmp g z); turn (assoc p g z)] in
  under [star; star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty rp; ob 2 3; ob 3 4] (eq_ty l) (pf l) (pf x) args.
Definition hx_ (r u : map_ (K := name)) (rp : eq_ (K := name)) (g z : map_ (K := name)) := HX [dom r; cod_ r; cod_ u; cod_ g; cod_ z; tm r; tm u; rhs rp; pf rp; tm g; tm z].
Definition S7 : list (Tm name) -> Tm name := fun args => let e a b c := eqvv 0 1 (v a) (v b) c in let o := ob 0 1 in let x := e 2 3 4 in let y := e 2 5 6 in let w := e 5 7 8 in let z := mpv 1 9 10 in
  let l := post_ (path (turn x) [y; w]) z in let q := path (turn (post_ x z)) [post_ y z; post_ w z] in
  under [star; star; o; o; eq_ty x; o; eq_ty y; o; eq_ty w; star; ob 1 9] (eq_ty l) (pf l) (pf q) args.
Definition s7 (x y w : eq_ (K := name)) (z : map_ (K := name)) := S7 [from x; to x; lhs x; rhs x; pf x; rhs y; pf y; rhs w; pf w; cod_ z; tm z].
(* c ≡ c′ gives c ▹ z ≡ c′ ▹ z *)
Definition S0 : list (Tm name) -> Tm name := fun args => let c k := eqvv 0 1 (v 2) (v 3) k in let z := mpv 1 7 8 in
  under [star; star; ob 0 1; ob 0 1; eq_ty (c 4); eq_ty (c 4); eqv (eq_ty (c 4)) (v 4) (v 5); star; ob 1 7] (eq_ty (post_ (c 4) z)) (pf (post_ (c 4) z)) (pf (post_ (c 5) z)) args.
Definition s0 (c c' : eq_ (K := name)) t (z : map_ (K := name)) := S0 [from c; to c; lhs c; rhs c; pf c; pf c'; t; cod_ z; tm z].
Definition S8 : list (Tm name) -> Tm name := fun args => let p := mpv 0 1 5 in let e := mpv 1 2 6 in let g := mpv 2 3 7 in let g1 := mpv 1 3 8 in let vv := eqvv 1 3 (v 8) (tm (cmp e g)) 9 in let z := mpv 3 4 10 in
  let l := pre_ p (path (post_ vv z) [assoc e g z]) in let x := path (turn (assoc p g1 z)) [post_ (path (pre_ p vv) [turn (assoc p e g)]) z; assoc (cmp p e) g z; assoc p e (cmp g z)] in
  under [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eq_ty vv; ob 3 4] (eq_ty l) (pf l) (pf x) args.
Definition S9 : list (Tm name) -> Tm name := fun args => let p := mpv 0 1 2 in let e a b c := eqvv 1 3 (v a) (v b) c in let o := ob 1 3 in let x := e 4 5 6 in let y := e 5 7 8 in let w := e 9 7 10 in
  let l := pre_ p (path x [y; turn w]) in let q := path (pre_ p x) [pre_ p y; turn (pre_ p w)] in
  under [star; star; ob 0 1; star; o; o; eq_ty x; o; eq_ty y; o; eq_ty w] (eq_ty l) (pf l) (pf q) args.
Definition s9 (p : map_ (K := name)) (x y w : eq_ (K := name)) := S9 [dom p; cod_ p; tm p; to x; lhs x; rhs x; pf x; rhs y; pf y; lhs w; pf w].
Section At.
Context (i : nat).
Let r := zr i. Let p := zp i. Let e := ze i. Let q := cmp p e. Let c := zc. Let B := zB. Let Gc := zCc. Let up := zup. Let lg := zlg. Let g := zbg. Let z := zpt.
Definition tt1 := path (turn (xu_ r up (zrp i) g)) [pre_ r zw; xu_ r lg (zrl i) g].
Definition tt2 := path (pre_ p (vv i)) [turn (assoc p e g)].
Definition evE : list edge := [(0, true, assoc r up B); (0, true, post_ (zrp i) B); (2, true, pre_ p zb); (3, false, post_ (zrp i) c); (4, true, assoc r up c); (5, false, pre_ r (assoc up g z)); (6, false, assoc r (cmp up g) z);
  (7, true, post_ (pre_ r zw) z); (8, true, assoc r (cmp lg g) z); (9, true, pre_ r (assoc lg g z)); (10, false, assoc r lg c); (11, true, post_ (zrl i) c); (12, true, assoc p e c); (12, false, pre_ q dd);
  (14, true, assoc p e Gc); (14, false, post_ (zrl i) Gc); (16, true, assoc r lg Gc); (3, false, assoc p g z); (12, false, assoc q g z)].
Definition evS : list solved_ :=
  [(1, 5, pre_ r (pre_ up zb), (fun g s => path (turn (g 0)) [g 1; g 2; turn (g 3); g 4]), s1 r up (zrp i) zb);
   (17, 10, pre_ r (pre_ lg dd), (fun g s => path (turn (g 16)) [g 15; g 13; turn (g 11); g 10]), s1 r lg (zrl i) dd);
   (6, 9, pre_ r (post_ zw z), (fun g s => path (turn (g 6)) [g 7; g 8]), s3 r zw z);
   (1, 17, pre_ r PP, (fun g s => path (s 0) [turn (g 5); s 2; g 9; turn (s 1)]), s5 r (pre_ up zb) (assoc up zbg z) (post_ zw z) (assoc lg zbg z) (pre_ lg dd));
   (7, 18, post_ (xu_ r up (zrp i) g) z, (fun g s => path (g 6) [g 5; turn (g 4); g 3; turn (g 17)]), hx_ r up (zrp i) g z);
   (8, 19, post_ (xu_ r lg (zrl i) g) z, (fun g s => path (g 8) [g 9; turn (g 10); g 11; turn (g 18)]), hx_ r lg (zrl i) g z);
   (18, 19, post_ tt1 z, (fun g s => path (turn (s 4)) [g 7; s 5]), s7 (xu_ r up (zrp i) g) (pre_ r zw) (xu_ r lg (zrl i) g) z);
   (18, 19, post_ tt2 z, (fun g s => s 6), s0 tt2 tt1 (top_same (dom r) (lhs tt2) (rhs tt2) (pf tt2) (pf tt1)) z);
   (3, 13, pre_ p (mm i), (fun g s => path (turn (g 17)) [s 7; g 18; g 12]), S8 [dom p; zZ; zZ; top_; zE; tm p; tm e; tm g; tm g; pf (vv i); tm z]);
   (15, 13, pre_ p (pre_ e dd), (fun g s => path (turn (g 14)) [g 13; g 12]), pre2 p e dd)].
Definition evC := calc evE evS (fun g s => path (turn (g 1)) [g 0; s 3; turn (g 16); g 15; g 14]) (fun g s => path (g 2) [s 8; turn (s 9)]).
Definition evV := let l := ev i B Gc PP in let x := pre_ p (val i) in let m := path (pre_ p zb) [pre_ p (mm i); turn (pre_ p (pre_ e dd))] in ctr evC (csy x m (s9 p zb (mm i) (pre_ e dd))) l m x.
End At.
(* 4. The values, and back to r_i ◃ *)
(* b · m_i · (e_i ◃ d)⁻¹ ≡ γ_i. For i = 1 this is the value of b at the successor *)
Definition T1 : list (Tm name) -> Tm name := fun args => let i := id_ (K := name) (v 0) in let k := eqvv 0 1 (v 2) (v 3) 4 in let l := pre_ i k in let x := path (one_l (mpv 0 1 2)) [k; turn (one_l (mpv 0 1 3))] in
  under [star; star; ob 0 1; ob 0 1; eq_ty k] (eq_ty l) (pf l) (pf x) args.
Definition t1_ (k : eq_ (K := name)) := T1 [from k; to k; lhs k; rhs k; pf k].
Definition T2 : list (Tm name) -> Tm name := fun args => let i := id_ (K := name) (v 0) in let g := mpv 0 1 3 in let z := mpv 1 2 4 in let vv := eqvv 0 1 (v 3) (tm (cmp i g)) 5 in
  let l := path (post_ vv z) [assoc i g z] in let x := turn (one_l (cmp g z)) in
  under [star; star; star; ob 0 1; ob 1 2; eq_ty vv; eqv (eq_ty vv) (v 5) (pf (turn (one_l g)))] (eq_ty l) (pf l) (pf x) args.
Definition T3 : list (Tm name) -> Tm name := fun args => let s := mpv 0 1 3 in let g := mpv 1 2 4 in let g0 := mpv 0 2 5 in let z := mpv 2 6 7 in let vv := eqvv 0 2 (v 5) (tm (cmp s g)) 8 in let w := eqvv 0 2 (tm (cmp s g)) (v 5) 9 in
  let l := path (post_ vv z) [assoc s g z] in let x := turn (path (turn (assoc s g z)) [post_ w z]) in
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; star; ob 2 6; eq_ty vv; eq_ty w; eqv (eq_ty w) (v 9) (pf (turn vv))] (eq_ty l) (pf l) (pf x) args.
Definition S6 : list (Tm name) -> Tm name := fun args => let p := mpv 0 1 2 in let x := eqvv 1 3 (v 4) (v 5) 6 in let y := eqvv 1 3 (v 4) (v 7) 8 in
  let l := pre_ p (path (turn x) [y]) in let q := path (turn (pre_ p x)) [pre_ p y] in under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty x; ob 1 3; eq_ty y] (eq_ty l) (pf l) (pf q) args.
Definition s6 (p : map_ (K := name)) (x y : eq_ (K := name)) := S6 [dom p; cod_ p; tm p; to x; lhs x; rhs x; pf x; rhs y; pf y].
Definition vw := ttc zZ (cmp zs zbg) zbg.
Definition val0 := calc [(0, true, zga 0); (1, true, one_l zCc); (0, true, zb); (3, false, one_l zc)]
  [(1, 4, pre_ (ze 0) dd, (fun g s => path (g 1) [path (turn (path (g 0) [g 1])) [g 2]; turn (g 3)]), t1_ dd); (3, 4, mm 0, (fun g s => turn (g 3)), T2 [zZ; top_; zE; tm zbg; tm zpt; pf (vv 0); top_same zZ (tm zbg) (tm (cmp (ze 0) zbg)) (pf (vv 0)) (pf (turn (one_l zbg)))])]
  (fun g s => path (g 2) [s 1; turn (s 0)]) (fun g s => g 0).
Definition val1 := calc [(0, true, zb); (0, true, zga 1); (2, false, pre_ zs de0); (1, false, uK)]
  [(3, 4, pre_ zs zb, (fun g s => path (path (g 2) [turn (g 1)]) [g 0; turn (g 3)]), v 25); (2, 4, pre_ zs dd, (fun g s => path (turn (g 2)) [s 0]), s6 zs de0 zb);
   (1, 4, mm 1, (fun g s => turn (g 3)), T3 [zZ; zZ; top_; tm zs; tm zbg; tm zbg; zE; tm zpt; pf (vv 1); pf vw; top_same zZ (tm (cmp zs zbg)) (tm zbg) (pf vw) (pf (turn (vv 1)))])]
  (fun g s => path (g 0) [s 2; turn (s 1)]) (fun g s => g 1).
Definition valT i := if Nat.eqb i 0 then val0 else val1.
(* equal cells after p, and back from ev to r ◃ *)
Definition S10 : list (Tm name) -> Tm name := fun args => let p := mpv 0 1 2 in let k j := eqvv 1 3 (v 4) (v 5) j in
  under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty (k 6); eq_ty (k 6); eqv (eq_ty (k 6)) (v 6) (v 7)] (eq_ty (pre_ p (k 6))) (pf (pre_ p (k 6))) (pf (pre_ p (k 7))) args.
Definition s10 (p : map_ (K := name)) (k k' : eq_ (K := name)) t := S10 [dom p; cod_ p; tm p; to k; lhs k; rhs k; pf k; pf k'; t].
Section Back.
Context (i : nat).
Let r := zr i. Let q := cmp (zp i) (ze i).
Definition evT := let P := ev i zB zCc PP in let G := ev i zB zCc zgl in let x := pre_ (zp i) (val i) in let y := pre_ (zp i) (zga i) in
  ctr (evV i) (ctr (s10 (zp i) (val i) (zga i) (valT i)) (v (22 + i)) x y G) P x G.
(* node 0 = r ; (up ; B) *)
Definition ends_e : list edge := [(0, false, assoc r zup zB); (1, true, post_ (zrp i) zB)].
Definition back_ (P : eq_ (K := name)) := let G := cmp r (cmp zlg zCc) in calc [(0, false, assoc r zup zB); (1, true, post_ (zrp i) zB); (0, true, pre_ r P); (3, false, assoc r zlg zCc); (4, true, post_ (zrl i) zCc); (5, true, assoc (zp i) (ze i) zCc)] []
  (fun g s => path (turn (g 0)) [g 1; path (turn (g 1)) [g 0; g 2; turn (g 3); g 4; g 5]; turn (g 5); turn (g 4); g 3]) (fun g s => g 2).
Definition wrap (E_ : eq_ (K := name)) := path (turn (assoc r zup zB)) [post_ (zrp i) zB; E_; turn (assoc (zp i) (ze i) zCc); turn (post_ (zrl i) zCc); assoc r zlg zCc].
Definition wrapT := let P := ev i zB zCc PP in let G := ev i zB zCc zgl in calc [(0, false, assoc r zup zB); (1, true, post_ (zrp i) zB); (2, true, G); (3, false, assoc (zp i) (ze i) zCc); (4, false, post_ (zrl i) zCc); (5, true, assoc r zlg zCc)]
  [(2, 3, P, (fun g s => g 2), evT)] (fun g s => path (turn (g 0)) [g 1; s 0; turn (g 3); turn (g 4); g 5]) (fun g s => path (turn (g 0)) [g 1; g 2; turn (g 3); turn (g 4); g 5]).
Definition atP := let P := pre_ r PP in let G := pre_ r zgl in let x := wrap (ev i zB zCc PP) in let y := wrap (ev i zB zCc zgl) in
  ctr (csy x P (back_ PP)) (ctr wrapT (back_ zgl) x y G) P x G.
End Back.
(* The cell that push_fuse asks for, at c = ! ; z′ : E → E, is P *)
Definition zbE := mp zE top_ (bang_ zE). Definition cE := cmp zbE zpt.
Definition tI (io : map_ (K := name)) := ttc zZ (cmp io zbE) zbg.
Definition kapp io := path (turn (assoc io zbE zpt)) [post_ (tI io) zpt].
Definition usN k := if Nat.eqb k 0 then path (kapp zB) [turn zb] else path (kapp zCc) [turn dd].
Definition yI (u io : map_ (K := name)) := path (assoc u io zbE) [pre_ u (tI io)].
Definition zwE := path (turn (yI zup zB)) [post_ zgl zbE; yI zlg zCc].
Definition psE := [zU; zZ; zZ; v 3; v 4]. Definition sgE := [zE; v 16; v 17; v 18].
Definition niE := nicef psE sgE sgE [tm cE] usN.
Definition HY : list (Tm name) -> Tm name := fun args => let u := mpv 0 1 5 in let io := mpv 1 2 6 in let g := mpv 2 3 7 in let gb := mpv 1 3 8 in let t := eqvv 1 3 (tm (cmp io g)) (v 8) 9 in let z := mpv 3 4 10 in let ka := path (turn (assoc io g z)) [post_ t z] in
  let l := post_ (path (assoc u io g) [pre_ u t]) z in let x := path (assoc (cmp u io) g z) [assoc u io (cmp g z); pre_ u ka; turn (assoc u gb z)] in
  under [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eq_ty t; ob 3 4] (eq_ty l) (pf l) (pf x) args.
Definition hy_ (u io : map_ (K := name)) := HY [dom u; cod_ u; zE; top_; zE; tm u; tm io; tm zbE; tm zbg; pf (tI io); tm zpt].
Definition S11 : list (Tm name) -> Tm name := fun args => let p := mpv 0 1 2 in let x := eqvv 1 3 (v 4) (v 5) 6 in let y := eqvv 1 3 (v 7) (v 5) 8 in
  let l := pre_ p (path x [turn y]) in let q := path (pre_ p x) [turn (pre_ p y)] in under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eq_ty x; ob 1 3; eq_ty y] (eq_ty l) (pf l) (pf q) args.
Definition s11 (p : map_ (K := name)) (x y : eq_ (K := name)) := S11 [dom p; cod_ p; tm p; to x; lhs x; rhs x; pf x; lhs y; pf y].
Definition CVt : list (Tm name) -> Tm name := fun args => let c := eqvv 0 1 (v 2) (v 3) 4 in let a := eqvv 0 1 (v 2) (v 5) 6 in let b := eqvv 0 1 (v 3) (v 7) 8 in
  under Dv (eqv (ob 0 1) (v 5) (v 7)) (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (pf (path (turn a) [c; b])) args.
Definition niT := let up := zup in let lg := zlg in let z := zpt in let B := zB in let C_ := zCc in let cg := post_ zgl cE in let a := sidf psE sgE sgE [tm cE] usN 0 in let b := sidf psE sgE sgE [tm cE] usN 1 in
  calc [(0, true, pre_ up zb); (1, false, pre_ up (kapp B)); (2, false, assoc up B cE); (3, false, assoc (cmp up B) zbE z); (4, true, post_ (post_ zgl zbE) z); (5, true, assoc (cmp lg C_) zbE z); (6, true, assoc lg C_ cE); (7, true, pre_ lg (kapp C_));
        (8, false, pre_ lg dd); (1, false, assoc up zbg z); (8, false, assoc lg zbg z)]
    [(2, 0, pre_ up (usN 0), (fun g s => path (g 1) [turn (g 0)]), s11 up (kapp B) zb); (7, 9, pre_ lg (usN 1), (fun g s => path (g 7) [turn (g 8)]), s11 lg (kapp C_) dd);
     (3, 6, cg, (fun g s => path (turn (g 3)) [g 4; g 5]), s2 zgl zbE z); (4, 10, post_ (yI up B) z, (fun g s => path (g 3) [g 2; g 1; turn (g 9)]), hy_ up B); (5, 11, post_ (yI lg C_) z, (fun g s => path (g 5) [g 6; g 7; turn (g 10)]), hy_ lg C_);
     (10, 11, post_ zwE z, (fun g s => path (turn (s 3)) [g 4; s 4]), s7 (yI up B) (post_ zgl zbE) (yI lg C_) z);
     (0, 9, niE, (fun g s => path (turn (path (g 2) [s 0])) [s 2; path (g 6) [s 1]]), CVt [zU; zE; lhs cg; rhs cg; pf cg; rhs a; pf a; rhs b; pf b])]
    (fun g s => s 6) (fun g s => path (g 0) [turn (g 9); s 5; g 10; turn (g 8)]).
Definition PE := path (pre_ zup zb) [turn (assoc zup zbg zpt); post_ zwE zpt; assoc zlg zbg zpt; turn (pre_ zlg dd)].
(* 5. The context with the inverses c_i *)
(* From the data at the points to the context Om: p_i has an inverse c_i, and γ_i comes from it *)
Definition Ql : list (Ty name) := firstn 20 Oml ++ [ob 0 5; ob 0 6; eqv (ob 0 0) (comp (v 0) (v 5) (v 20) (v 0) (v 9)) (unit_ star (v 0)); eqv (ob 0 0) (comp (v 0) (v 6) (v 21) (v 0) (v 10)) (unit_ star (v 0));
  eqv (ob 5 5) (comp (v 5) (v 0) (v 9) (v 5) (v 20)) (unit_ star (v 5)); eqv (ob 6 6) (comp (v 6) (v 0) (v 10) (v 6) (v 21)) (unit_ star (v 6))].
Definition faA i := [zC i; zZ; tm (zp i); v (20 + i); v (20 + i); v (22 + i); v (24 + i); zE; v 16; tm (cmp (ze i) zCc); pf (ev i zB zCc zgl)].
Definition gaQ i := sub_ (pf ur_) (faA i). Definition sqQ i := sub_ urt (faA i).
Definition QA0 := Row 0 20 ++ [gaQ 0; gaQ 1].
Definition uBQ := se_ uB QA0.
Definition QC1 := let x := pre_ zs zb in let y := path uB [zb; turn uK] in subst_ty (eqv (eq_ty x) (pf x) (pf y)) (list_sub (QA0 ++ [v 26; v 26; v 26])).
Definition Qc : Ctx name := ctx_of (Ql ++ [subst_ty (eq_ty zb) (list_sub (Row 0 24)); QC1]).
Definition OmA := QA0 ++ [sqQ 0; sqQ 1; v 26; v 27].
Definition atE i := sub_ (atP i) (Row 0 26 ++ [pf zwE]).
Definition PEq := se_ PE OmA. Definition niQ := sub_ niT OmA. Definition niEq := se_ niE OmA. Definition atQ i := sub_ (atE i) OmA.
Definition usQ k := se_ (usN k) OmA.
Definition Qt : Ctx name := extend Qc (eqv (eq_ty zgl) (pf PEq) (v 18)).
Definition KKq := ctr niQ (v 28) niEq PEq zgl.
(* 6. They are typed *)
Definition is_ (a b : eq_ (K := name)) := eqv (eq_ty a) (pf a) (pf b).
Lemma Om_ok : ok_ctx name T Om. Proof. apply closed_sound. vmc. Qed.
Lemma Qc_ok : ok_ctx name T Qc. Proof. apply closed_sound. vmc. Qed.
Lemma OmA_ok : ok_sub name T Qc (list_sub OmA) Om. Proof. apply (args_sound Qc Om [] OmA); [vmc|discriminate]. Qed.
Lemma atE_ok i : i < 2 -> ok_tm name T Om (atE i) (is_ (pre_ (zr i) PE) (pre_ (zr i) zgl)).
Proof. intros lt. destruct i as [|[|i]]; [apply ctm_sound; vmc|apply ctm_sound; vmc|lia]. Qed.
Lemma niT_ok : ok_tm name T Om niT (is_ niE PE). Proof. apply ctm_sound. vmc. Qed.
Lemma PE_ok : ok_tm name T Om (pf PE) (eq_ty zgl). Proof. apply ctm_sound. vmc. Qed.
Theorem PEq_ok : ok_tm name T Qc (pf PEq) (eq_ty zgl). Proof. refine (put _ _ _ _ _ _ Om_ok OmA_ok PE_ok _). vmc. Qed.
Theorem at_points i : i < 2 -> ok_tm name T Qc (atQ i) (is_ (pre_ (zr i) PEq) (pre_ (zr i) zgl)).
Proof. intros lt. refine (put _ _ _ _ _ _ Om_ok OmA_ok (atE_ok i lt) _). destruct i as [|[|i]]; [vmc|vmc|lia]. Qed.
Theorem niQ_ok : ok_tm name T Qc niQ (is_ niEq PEq). Proof. refine (put _ _ _ _ _ _ Om_ok OmA_ok niT_ok _). vmc. Qed.
Theorem usQ_ok k : ok_tm name T Qc (pf (usQ k)) (eq_ty (usQ k)).
Proof.
  assert (c : ctm Om (pf (usN k)) (eq_ty (usN k)) = true) by (destruct k as [|k]; vmc).
  refine (put _ _ _ _ _ _ Om_ok OmA_ok (ctm_sound _ _ _ c) _). destruct k as [|k]; vmc.
Qed.
Lemma Qt_ok : ok_ctx name T Qt. Proof. apply closed_sound. vmc. Qed.
Theorem KKq_ok : ok_tm name T Qt KKq (is_ niEq zgl). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions at_points. Print Assumptions usQ_ok. Print Assumptions KKq_ok.
