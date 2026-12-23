(* The cell of a family over S = P ⊔_A P at one point a of A.

   E → S is glued from Z → P on both sides by up, leg : U → Z, and r : C → U is the part of U over a,
   with r ; up ≡ p and r ; leg ≡ p ; e. The glue of E gives γ : ι ≡ e ; ι′ at a.
     [value_at_point]  p ◃ (γ ▹ π) is p ◃ of an explicit cell, made from the cell χ of S at a (the cell iX)
   The hypothesis, how the glue of E lies over χ, is entry 35 of the context VC. It is proved for the
   gluing rule in Core/GluedCellOver.v. The first part has the tools: whiskering a composite of n
   cells, and the coherences between whiskerings. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.PullLiftLoops.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* tools: whiskering distributes over a composite of any length *)
Definition Dp (n : nat) (a b : nat) : list (Ty name) := flat_map (fun k => [ob a b; let q := match k with 0 => 4 | S k' => 5 + 2 * k' end in eqv (ob a b) (v q) (v (5 + 2 * k))]) (seq 0 n).
Definition nq k := match k with 0 => 4 | S k' => 5 + 2 * k' end.
Definition gens (a b n : nat) : list (eq_ (K := name)) := map (fun k => eqn (v a) (v b) (v (nq k)) (v (5 + 2 * k)) (v (6 + 2 * k))) (seq 0 n).
Definition pathl (l : list (eq_ (K := name))) : eq_ (K := name) := match l with e :: r => path e r | [] => eqn (v 0) (v 0) (v 0) (v 0) (v 0) end.
Definition hd_ (l : list (eq_ (K := name))) : eq_ (K := name) := match l with e :: _ => e | [] => eqn (v 0) (v 0) (v 0) (v 0) (v 0) end.
Definition preN (h : map_ (K := name)) (l : list (eq_ (K := name))) : Tm name := let n := length l in let g := gens 1 2 n in let L := pre_ (mpv 0 1 3) (pathl g) in let R := pathl (map (pre_ (mpv 0 1 3)) g) in
  under ([star; star; star; ob 0 1; ob 1 2] ++ Dp n 1 2) (eq_ty L) (pf L) (pf R) ([dom h; cod_ h; to (hd_ l); tm h; lhs (hd_ l)] ++ flat_map (fun e => [rhs e; pf e]) l).
Definition postN (l : list (eq_ (K := name))) (h : map_ (K := name)) : Tm name := let n := length l in let g := gens 0 1 n in let L := post_ (pathl g) (mpv 1 2 3) in let R := pathl (map (fun e => post_ e (mpv 1 2 3)) g) in
  under ([star; star; star; ob 1 2; ob 0 1] ++ Dp n 0 1) (eq_ty L) (pf L) (pf R) ([from (hd_ l); dom h; cod_ h; tm h; lhs (hd_ l)] ++ flat_map (fun e => [rhs e; pf e]) l).
(* (x ▹ b) under h: h ◃ (e ▹ b) ≡ assoc⁻¹ · ((h ◃ e) ▹ b) · assoc *)
Definition prepo (h : map_ (K := name)) (e : eq_ (K := name)) (b : map_ (K := name)) : Tm name :=
  let H := mpv 0 1 4 in let E0 := eqn (v 1) (v 2) (v 5) (v 6) (v 7) in let B := mpv 2 3 8 in let L := pre_ H (post_ E0 B) in let R := path (turn (assoc H (mpv 1 2 5) B)) [post_ (pre_ H E0) B; assoc H (mpv 1 2 6) B] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 5) (v 6); ob 2 3] (eq_ty L) (pf L) (pf R) [dom h; cod_ h; to e; cod_ b; tm h; lhs e; rhs e; pf e; tm b].
(* x ≡ y gives x ▹ b ≡ y ▹ b *)
Definition po2 (x y : eq_ (K := name)) (q : Tm name) (b : map_ (K := name)) : Tm name := let X k := eqn (v 0) (v 1) (v 2) (v 3) (v k) in let B := mpv 1 4 5 in
  under [star; star; ob 0 1; ob 0 1; star; ob 1 4; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 6) (v 7)] (eq_ty (post_ (X 6) B)) (pf (post_ (X 6) B)) (pf (post_ (X 7) B)) [from x; to x; lhs x; rhs x; cod_ b; tm b; pf x; pf y; q].
Definition HC : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 2; eqv (ob 3 3) (comp (v 3) (v 2) (v 8) (v 3) (v 7)) (unit_ star (v 3)); ob 0 3; eqv (ob 0 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 3) (v 10) (v 2) (v 8));
  ob 1 3; eqv (ob 1 3) (v 12) (comp (v 1) (v 2) (v 6) (v 3) (v 7)); eqv (ob 0 3) (comp (v 0) (v 1) (v 5) (v 3) (v 12)) (v 10); ob 3 4].
Definition hr := mpv 0 1 5. Definition hd := mpv 1 2 6. Definition hj := mpv 2 3 7. Definition hi := mpv 3 2 8. Definition hm := mpv 0 3 10. Definition ha := mpv 1 3 12. Definition hb := mpv 3 4 15.
Definition htau : eq_ (K := name) := eqn (v 3) (v 3) (tm (cmp hi hj)) (unit_ star (v 3)) (v 9). Definition hrho : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp hr hd)) (tm (cmp hm hi)) (v 11).
Definition hth : eq_ (K := name) := eqn (v 1) (v 3) (v 12) (tm (cmp hd hj)) (v 13). Definition hS : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp hr ha)) (v 10) (v 14).
Definition hF := [hS; turn (one_r hm); pre_ hm (turn htau); turn (assoc hm hi hj); post_ (turn hrho) hj; assoc hr hd hj].
Definition HC' := HC ++ [eqv (eq_ty (pre_ hr hth)) (pf (pre_ hr hth)) (pf (pathl hF))].
Definition hn := [turn (assoc hm hi (cmp hj hb)); post_ (turn hrho) (cmp hj hb); assoc hr hd (cmp hj hb)].
Definition hx := [turn (one_l hb); post_ (turn htau) hb; assoc hi hj hb].
Definition hL : eq_ (K := name) := pre_ hr (path (post_ hth hb) [assoc hd hj hb]).
Definition hR : eq_ (K := name) := path (turn (assoc hr ha hb)) [post_ hS hb; pre_ hm (pathl hx); pathl hn].
(* (h ◃ e) ▹ b ≡ assoc · h ◃ (e ▹ b) · assoc⁻¹ *)
Definition popre (h : map_ (K := name)) (e : eq_ (K := name)) (b : map_ (K := name)) : Tm name :=
  let H := mpv 0 1 4 in let E0 := eqn (v 1) (v 2) (v 5) (v 6) (v 7) in let B := mpv 2 3 8 in let L := post_ (pre_ H E0) B in let R := path (assoc H (mpv 1 2 5) B) [pre_ H (post_ E0 B); turn (assoc H (mpv 1 2 6) B)] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 5) (v 6); ob 2 3] (eq_ty L) (pf L) (pf R) [dom h; cod_ h; to e; cod_ b; tm h; lhs e; rhs e; pf e; tm b].
(* (e ▹ j) ▹ b ≡ assoc · e ▹ (j ; b) · assoc⁻¹ *)
Definition popo (e : eq_ (K := name)) (j b : map_ (K := name)) : Tm name :=
  let E0 := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let J := mpv 1 2 7 in let B := mpv 2 3 8 in let L := post_ (post_ E0 J) B in let R := path (assoc (mpv 0 1 4) J B) [post_ E0 (cmp J B); turn (assoc (mpv 0 1 5) J B)] in
  under [star; star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 1 2; ob 2 3] (eq_ty L) (pf L) (pf R) [from e; to e; cod_ j; cod_ b; lhs e; rhs e; pf e; tm j; tm b].
Definition Q8 : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4].
Definition q8a (f g h k : map_ (K := name)) := [dom f; cod_ f; cod_ g; cod_ h; cod_ k; tm f; tm g; tm h; tm k].
Definition f8 := mpv 0 1 5. Definition g8 := mpv 1 2 6. Definition h8_ := mpv 2 3 7. Definition k8 := mpv 3 4 8.
Definition pn (d : bool) (f g h k : map_ (K := name)) : Tm name := let t (e : eq_ (K := name)) := if d then turn e else e in
  let L := post_ (assoc f8 g8 h8_) k8 in let R := path (assoc (cmp f8 g8) h8_ k8) [assoc f8 g8 (cmp h8_ k8); turn (pre_ f8 (assoc g8 h8_ k8)); turn (assoc f8 (cmp g8 h8_) k8)] in
  let L' := post_ (turn (assoc f8 g8 h8_)) k8 in let R' := path (assoc f8 (cmp g8 h8_) k8) [pre_ f8 (assoc g8 h8_ k8); turn (assoc f8 g8 (cmp h8_ k8)); turn (assoc (cmp f8 g8) h8_ k8)] in
  if d then under Q8 (eq_ty L') (pf L') (pf R') (q8a f g h k) else under Q8 (eq_ty L) (pf L) (pf R) (q8a f g h k).
Definition i1_ := mp (v 1) (v 1) (unit_ star (v 1)).
Definition tri (m b : map_ (K := name)) : Tm name := let M := mpv 0 1 3 in let B := mpv 1 2 4 in let L := post_ (turn (one_r M)) B in let R := path (pre_ M (turn (one_l B))) [turn (assoc M i1_ B)] in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty L) (pf L) (pf R) [dom m; cod_ m; cod_ b; tm m; tm b].
Definition i3_ := mp (v 3) (v 3) (unit_ star (v 3)).
Definition hev : Tm name := let P e := post_ e hb in let ij := cmp hi hj in let mi := cmp hm hi in let rd := cmp hr hd in let dj := cmp hd hj in let jb := cmp hj hb in
  calc [(0, false, assoc hr ha hb); (1, true, P hS); (2, true, pre_ hm (turn (one_l hb))); (3, true, pre_ hm (post_ (turn htau) hb)); (4, true, pre_ hm (assoc hi hj hb)); (5, false, assoc hm hi jb); (6, true, post_ (turn hrho) jb); (7, true, assoc hr hd jb);
        (3, false, assoc hm i3_ hb); (4, false, assoc hm ij hb); (6, false, assoc mi hj hb); (7, false, assoc rd hj hb); (8, false, pre_ hr (assoc hd hj hb)); (13, false, assoc hr dj hb)]
  [(2, 9, P (turn (one_r hm)), (fun g s => path (g 2) [turn (g 8)]), tri hm hb); (9, 10, P (pre_ hm (turn htau)), (fun g s => path (g 8) [g 3; turn (g 9)]), popre hm (turn htau) hb);
   (10, 11, P (turn (assoc hm hi hj)), (fun g s => path (g 9) [g 4; turn (g 5); turn (g 10)]), pn true hm hi hj hb); (11, 12, P (post_ (turn hrho) hj), (fun g s => path (g 10) [g 6; turn (g 11)]), popo (turn hrho) hj hb);
   (12, 14, P (assoc hr hd hj), (fun g s => path (g 11) [g 7; turn (g 12); turn (g 13)]), pn false hr hd hj hb);
   (1, 14, P (pathl hF), (fun g s => path (g 1) [s 0; s 1; s 2; s 3; s 4]), postN hF hb); (1, 14, P (pre_ hr hth), (fun g s => s 5), po2 (pre_ hr hth) (pathl hF) (v 16) hb);
   (0, 13, pre_ hr (post_ hth hb), (fun g s => path (turn (g 0)) [s 6; g 13]), prepo hr hth hb); (0, 8, hL, (fun g s => path (s 7) [g 12]), preN hr [post_ hth hb; assoc hd hj hb]);
   (2, 5, pre_ hm (pathl hx), (fun g s => path (g 2) [g 3; g 4]), preN hm hx)]
  (fun g s => s 8) (fun g s => path (turn (g 0)) [g 1; s 9; path (turn (g 5)) [g 6; g 7]]).
(* h ◃ e⁻¹ ≡ (h ◃ e)⁻¹ *)
Definition preT (h : map_ (K := name)) (e : eq_ (K := name)) : Tm name := let H := mpv 0 1 3 in let E0 := eqn (v 1) (v 2) (v 4) (v 5) (v 6) in let L := pre_ H (turn E0) in
  under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)] (eq_ty L) (pf L) (pf (turn (pre_ H E0))) [dom h; cod_ h; to e; tm h; lhs e; rhs e; pf e].
(* (f ; g) ◃ e against f ◃ (g ◃ e), both ways *)
Definition prpr (d : bool) (f g : map_ (K := name)) (e : eq_ (K := name)) : Tm name := let F := mpv 0 1 4 in let G0 := mpv 1 2 5 in let E0 := eqn (v 2) (v 3) (v 6) (v 7) (v 8) in let A := assoc F G0 (mpv 2 3 6) in let B := assoc F G0 (mpv 2 3 7) in
  let P := pre_ (cmp F G0) E0 in let Q := pre_ F (pre_ G0 E0) in let L := if d then P else Q in let R := if d then path A [Q; turn B] else path (turn A) [P; B] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eqv (ob 2 3) (v 6) (v 7)] (eq_ty L) (pf L) (pf R) [dom f; cod_ f; cod_ g; to e; tm f; tm g; lhs e; rhs e; pf e].
(* interchange: f′ ◃ k ≡ (e ▹ x)⁻¹ · f ◃ k · (e ▹ x′) for e : f ≡ f′ *)
Definition inter (e k : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let K0 := eqn (v 1) (v 2) (v 6) (v 7) (v 8) in let L := pre_ (mpv 0 1 4) K0 in
  let R := path (turn (post_ E0 (mpv 1 2 6))) [pre_ (mpv 0 1 3) K0; post_ E0 (mpv 1 2 7)] in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2; ob 1 2; eqv (ob 1 2) (v 6) (v 7)] (eq_ty L) (pf L) (pf R) [from e; to e; to k; lhs e; rhs e; pf e; lhs k; rhs k; pf k].
Definition ha' := mpv 1 3 17. Definition hb' := mpv 3 4 20. Definition hchi : eq_ (K := name) := eqn (v 2) (v 4) (tm (cmp hj hb)) (tm (cmp hj hb')) (v 22).
Definition hS' : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp hr ha')) (v 10) (v 19).
Definition two_ := Row 0 12 ++ [v 17; v 18; v 19; v 20; v 21].
Definition ML : list (Ty name) := HC' ++ [ob 1 3; eqv (ob 1 3) (v 17) (comp (v 1) (v 2) (v 6) (v 3) (v 7)); eqv (ob 0 3) (comp (v 0) (v 1) (v 5) (v 3) (v 17)) (v 10); ob 3 4;
  subst_ty (eqv (eq_ty (pre_ hr hth)) (pf (pre_ hr hth)) (pf (pathl hF))) (list_sub (Row 0 12 ++ [v 17; v 18; v 19; v 20])); eq_ty hchi].
Definition hth' : eq_ (K := name) := eqn (v 1) (v 3) (v 17) (tm (cmp hd hj)) (v 18).
Definition W0 : eq_ (K := name) := path (post_ hth hb) [assoc hd hj hb]. Definition W1 : eq_ (K := name) := path (post_ hth' hb') [assoc hd hj hb'].
Definition Yg : eq_ (K := name) := path W0 [pre_ hd hchi; turn W1].
Definition hx' := [turn (one_l hb'); post_ (turn htau) hb'; assoc hi hj hb'].
Definition Xl : eq_ (K := name) := path (pathl hx) [pre_ hi hchi; turn (pathl hx')].
Definition YR : eq_ (K := name) := path (turn (assoc hr ha hb)) [post_ hS hb; pre_ hm Xl; turn (post_ hS' hb'); assoc hr ha' hb'].
Definition Yev : Tm name := let x := cmp hj hb in let x' := cmp hj hb' in
  calc [(0, false, assoc hr ha hb); (1, true, post_ hS hb); (2, true, pre_ hm (pathl hx)); (3, false, assoc hm hi x); (4, true, post_ (turn hrho) x); (5, true, assoc hr hd x); (3, true, pre_ hm (pre_ hi hchi)); (7, false, assoc hm hi x'); (8, true, post_ (turn hrho) x');
        (9, true, assoc hr hd x'); (7, false, pre_ hm (pathl hx')); (11, false, post_ hS' hb'); (12, true, assoc hr ha' hb')]
   [(0, 6, pre_ hr W0, (fun g s => path (turn (g 0)) [g 1; g 2; path (turn (g 3)) [g 4; g 5]]), hev); (13, 10, pre_ hr W1, (fun g s => path (turn (g 12)) [g 11; g 10; path (turn (g 7)) [g 8; g 9]]), sub_ hev two_);
    (4, 8, pre_ (cmp hm hi) hchi, (fun g s => path (g 3) [g 6; turn (g 7)]), prpr true hm hi hchi); (5, 9, pre_ (cmp hr hd) hchi, (fun g s => path (turn (g 4)) [s 2; g 8]), inter (turn hrho) hchi);
    (6, 10, pre_ hr (pre_ hd hchi), (fun g s => path (turn (g 5)) [s 3; g 9]), prpr false hr hd hchi); (7, 11, pre_ hm (turn (pathl hx')), (fun g s => turn (g 10)), preT hm (pathl hx'));
    (2, 11, pre_ hm Xl, (fun g s => path (g 2) [g 6; s 5]), preN hm [pathl hx; pre_ hi hchi; turn (pathl hx')]); (10, 13, pre_ hr (turn W1), (fun g s => turn (s 1)), preT hr W1);
    (0, 13, pre_ hr Yg, (fun g s => path (s 0) [s 4; s 7]), preN hr [W0; pre_ hd hchi; turn W1])]
   (fun g s => s 8) (fun g s => path (turn (g 0)) [g 1; s 6; turn (g 11); g 12]).
(* e ≡ e′ after a map, and before one *)
Definition pr2 (h : map_ (K := name)) (x y : eq_ (K := name)) (q : Tm name) : Tm name := let X k := eqn (v 1) (v 2) (v 4) (v 5) (v k) in let H := mpv 0 1 3 in
  under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5); eqv (ob 1 2) (v 4) (v 5); eqv (eqv (ob 1 2) (v 4) (v 5)) (v 6) (v 7)] (eq_ty (pre_ H (X 6))) (pf (pre_ H (X 6))) (pf (pre_ H (X 7))) [dom h; from x; to x; tm h; lhs x; rhs x; pf x; pf y; q].
(* the data at one point *)
Definition iC_ := v 0. Definition ir := mpv 0 1 7. Definition ip := mpv 0 5 8. Definition iup := mpv 1 5 9. Definition ilg := mpv 1 5 10. Definition ie := mpv 5 5 11.
Definition ij := mpv 2 3 12. Definition iio := mpv 3 2 13. Definition idn := mpv 1 2 14. Definition idB := mpv 5 3 15. Definition idC := mpv 5 3 16. Definition ib := mpv 3 4 17. Definition ib' := mpv 3 4 18.
Definition iiB := mpv 5 6 19. Definition iiC := mpv 5 6 20. Definition ipi := mpv 6 4 21.
Definition irp : eq_ (K := name) := eqn (v 0) (v 5) (tm (cmp ir iup)) (v 8) (v 22). Definition irl : eq_ (K := name) := eqn (v 0) (v 5) (tm (cmp ir ilg)) (tm (cmp ip ie)) (v 23).
Definition im := cmp ip idB.
Definition itau : eq_ (K := name) := eqn (v 3) (v 3) (tm (cmp iio ij)) (unit_ star (v 3)) (v 24). Definition irho : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp ir idn)) (tm (cmp im iio)) (v 25).
Definition ith : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp iup idB)) (tm (cmp idn ij)) (v 26). Definition ith' : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp ilg idC)) (tm (cmp idn ij)) (v 27).
Definition ichi : eq_ (K := name) := eqn (v 2) (v 4) (tm (cmp ij ib)) (tm (cmp ij ib')) (v 28).
Definition ibB : eq_ (K := name) := eqn (v 5) (v 4) (tm (cmp iiB ipi)) (tm (cmp idB ib)) (v 29). Definition ibC : eq_ (K := name) := eqn (v 5) (v 4) (tm (cmp iiC ipi)) (tm (cmp idC ib')) (v 30).
Definition igl : eq_ (K := name) := eqn (v 1) (v 6) (tm (cmp iup iiB)) (tm (cmp ilg iiC)) (v 31). Definition iga : eq_ (K := name) := eqn (v 5) (v 6) (v 19) (tm (cmp ie iiC)) (v 32).
Definition ithe : eq_ (K := name) := eqn (v 5) (v 3) (v 15) (tm (cmp ie idC)) (v 33).
Definition iev := path (turn (post_ irp iiB)) [assoc ir iup iiB; pre_ ir igl; turn (assoc ir ilg iiC); post_ irl iiC; assoc ip ie iiC].
Definition iA0 := path (assoc iup iiB ipi) [pre_ iup ibB]. Definition iA1 := path (assoc ilg iiC ipi) [pre_ ilg ibC].
Definition iTC := path (turn (assoc iup idB ib)) [post_ ith ib; assoc idn ij ib; pre_ idn ichi; turn (assoc idn ij ib'); turn (post_ ith' ib'); assoc ilg idC ib'].
Definition iS := path (turn (assoc ir iup idB)) [post_ irp idB].
Definition iT := path (pre_ ip ithe) [turn (assoc ip ie idC)].
Definition iS2 := path (turn (assoc ir ilg idC)) [post_ irl idC].
Definition iS' := path iS2 [turn iT].
Definition iF (S_ : eq_ (K := name)) := pathl [S_; turn (one_r im); pre_ im (turn itau); turn (assoc im iio ij); post_ (turn irho) ij; assoc ir idn ij].
Definition VC : list (Ty name) := [star; star; star; star; star; star; star; ob 0 1; ob 0 5; ob 1 5; ob 1 5; ob 5 5; ob 2 3; ob 3 2; ob 1 2; ob 5 3; ob 5 3; ob 3 4; ob 3 4; ob 5 6; ob 5 6; ob 6 4;
  eq_ty irp; eq_ty irl; eq_ty itau; eq_ty irho; eq_ty ith; eq_ty ith'; eq_ty ichi; eq_ty ibB; eq_ty ibC; eq_ty igl; eq_ty iga; eq_ty ithe;
  eqv (eq_ty iev) (pf (pre_ ip iga)) (pf iev); eqv (eq_ty (post_ igl ipi)) (pf (post_ igl ipi)) (pf (path iA0 [iTC; turn iA1]));
  eqv (eq_ty (pre_ ir ith)) (pf (pre_ ir ith)) (pf (iF iS)); eqv (eq_ty (pre_ ir ith')) (pf (pre_ ir ith')) (pf (iF iS'))].
(* Yev here *)
Definition ML_at := [v 0; v 1; v 2; v 3; v 4; v 7; v 14; v 12; v 13; v 24; tm im; v 25; tm (cmp iup idB); v 26; pf iS; v 17; v 36; tm (cmp ilg idC); v 27; pf iS'; v 18; v 37; v 28].
Definition ihx b := [turn (one_l b); post_ (turn itau) b; assoc iio ij b].
Definition iX := path (pathl (ihx ib)) [pre_ iio ichi; turn (pathl (ihx ib'))].
Definition iW (t : eq_ (K := name)) b := path (post_ t b) [assoc idn ij b].
Definition iY := path (iW ith ib) [pre_ idn ichi; turn (iW ith' ib')].
Definition iYR := path (turn (assoc ir (cmp iup idB) ib)) [post_ iS ib; pre_ im iX; turn (post_ iS' ib'); assoc ir (cmp ilg idC) ib'].
Definition iYev := sub_ Yev ML_at.
(* the pieces, each over its own arity *)
(* a cell w : r ; u ≡ q moves with k : i ; π ≡ f; the two directions of the given cells *)
Definition Bd : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 7); ob 2 3; ob 3 4; ob 2 4; eqv (ob 2 4) (comp (v 2) (v 3) (v 9) (v 4) (v 10)) (v 11)].
Definition Bg (C_ : bool) (r u q : map_ (K := name)) (w : eq_ (K := name)) (i p f : map_ (K := name)) (k : eq_ (K := name)) : eq_ (K := name) * eq_ (K := name) :=
  (pre_ q k, if C_ then path (turn (assoc q i p)) [turn (post_ (post_ w i) p); turn (post_ (turn (assoc r u i)) p); assoc r (cmp u i) p; pre_ r (path (assoc u i p) [pre_ u k]); turn (assoc r u f); post_ w f]
     else path (turn (assoc q i p)) [post_ (turn (post_ w i)) p; post_ (assoc r u i) p; assoc r (cmp u i) p; pre_ r (path (assoc u i p) [pre_ u k]); turn (assoc r u f); post_ w f]).
Definition LB (C_ : bool) (r u q : map_ (K := name)) (w : eq_ (K := name)) (i p f : map_ (K := name)) (k : eq_ (K := name)) : Tm name :=
  let '(L, R) := Bg C_ (mpv 0 1 5) (mpv 1 2 6) (mpv 0 2 7) (eqn (v 0) (v 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 7) (v 8)) (mpv 2 3 9) (mpv 3 4 10) (mpv 2 4 11) (eqn (v 2) (v 4) (comp (v 2) (v 3) (v 9) (v 4) (v 10)) (v 11) (v 12)) in
  under Bd (eq_ty L) (pf L) (pf R) [dom r; cod_ r; cod_ u; cod_ i; cod_ p; tm r; tm u; tm q; pf w; tm i; tm p; tm f; pf k].
Definition Td : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 7); ob 2 3; ob 3 4].
Definition Tg (r u q : map_ (K := name)) (w : eq_ (K := name)) (d b : map_ (K := name)) : eq_ (K := name) * eq_ (K := name) :=
  (post_ (path (turn (assoc r u d)) [post_ w d]) b, path (assoc r (cmp u d) b) [pre_ r (assoc u d b); turn (assoc r u (cmp d b)); post_ w (cmp d b); turn (assoc q d b)]).
Definition LT (r u q : map_ (K := name)) (w : eq_ (K := name)) (d b : map_ (K := name)) : Tm name :=
  let '(L, R) := Tg (mpv 0 1 5) (mpv 1 2 6) (mpv 0 2 7) (eqn (v 0) (v 2) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (v 7) (v 8)) (mpv 2 3 9) (mpv 3 4 10) in
  under Td (eq_ty L) (pf L) (pf R) [dom r; cod_ r; cod_ u; cod_ d; cod_ b; tm r; tm u; tm q; pf w; tm d; tm b].
Definition T2d : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eqv (ob 1 3) (v 8) (comp (v 1) (v 2) (v 6) (v 3) (v 7)); ob 3 4].
Definition T2g (p e d d' : map_ (K := name)) (t : eq_ (K := name)) (b : map_ (K := name)) : eq_ (K := name) * eq_ (K := name) :=
  (pre_ p (path (post_ t b) [assoc e d b]), path (turn (assoc p d' b)) [post_ (path (pre_ p t) [turn (assoc p e d)]) b; assoc (cmp p e) d b; assoc p e (cmp d b)]).
Definition LT2 (p e d d' : map_ (K := name)) (t : eq_ (K := name)) (b : map_ (K := name)) : Tm name :=
  let '(L, R) := T2g (mpv 0 1 5) (mpv 1 2 6) (mpv 2 3 7) (mpv 1 3 8) (eqn (v 1) (v 3) (v 8) (comp (v 1) (v 2) (v 6) (v 3) (v 7)) (v 9)) (mpv 3 4 10) in
  under T2d (eq_ty L) (pf L) (pf R) [dom p; cod_ p; cod_ e; cod_ d; cod_ b; tm p; tm e; tm d; tm d'; pf t; tm b].
Definition T3d : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eqv (ob 2 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9)].
Definition T3g (p e i pi f : map_ (K := name)) (k : eq_ (K := name)) : eq_ (K := name) * eq_ (K := name) :=
  (pre_ p (path (turn (pre_ e k)) [turn (assoc e i pi)]), path (turn (assoc p e f)) [turn (pre_ (cmp p e) k); turn (assoc (cmp p e) i pi); post_ (assoc p e i) pi; assoc p (cmp e i) pi]).
Definition LT3 (p e i pi f : map_ (K := name)) (k : eq_ (K := name)) : Tm name :=
  let '(L, R) := T3g (mpv 0 1 5) (mpv 1 2 6) (mpv 2 3 7) (mpv 3 4 8) (mpv 2 4 9) (eqn (v 2) (v 4) (comp (v 2) (v 3) (v 7) (v 4) (v 8)) (v 9) (v 10)) in
  under T3d (eq_ty L) (pf L) (pf R) [dom p; cod_ p; cod_ e; cod_ i; cod_ pi; tm p; tm e; tm i; tm pi; tm f; pf k].
(* (s · t⁻¹) ▹ b *)
Definition postT (s t : eq_ (K := name)) (b : map_ (K := name)) : Tm name := let S_ := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let T_ := eqn (v 0) (v 1) (v 6) (v 4) (v 7) in let B := mpv 1 2 8 in let L := post_ (path S_ [turn T_]) B in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 0 1; eqv (ob 0 1) (v 6) (v 4); ob 1 2] (eq_ty L) (pf L) (pf (path (post_ S_ B) [turn (post_ T_ B)])) [from s; to s; cod_ b; lhs s; rhs s; pf s; lhs t; pf t; tm b].
Definition iVR := path ibB [pre_ idB iX; path (post_ ithe ib') [assoc ie idC ib']; path (turn (pre_ ie ibC)) [turn (assoc ie iiC ipi)]].
Definition iq := cmp ip ie. Definition ifB := cmp idB ib. Definition ifC := cmp idC ib'.
(* how γ_i ▹ π is given by the cell χ of the base, after p_i *)
Definition iTC' := path (turn (assoc iup idB ib)) [iY; assoc ilg idC ib'].
Definition iTCt : Tm name := calc [(0, false, assoc iup idB ib); (1, true, post_ ith ib); (2, true, assoc idn ij ib); (3, true, pre_ idn ichi); (4, false, assoc idn ij ib'); (5, false, post_ ith' ib'); (6, true, assoc ilg idC ib')] []
  (fun g s => path (turn (g 0)) [g 1; g 2; g 3; turn (g 4); turn (g 5); g 6]) (fun g s => path (turn (g 0)) [path (path (g 1) [g 2]) [g 3; turn (path (g 5) [g 4])]; g 6]).
Definition iVp : Tm name := let r := ir in let p := ip in let q := iq in let pi := ipi in
  calc [(0, false, assoc p iiB pi); (1, true, post_ (turn (post_ irp iiB)) pi); (2, true, post_ (assoc r iup iiB) pi); (3, true, assoc r (cmp iup iiB) pi); (4, true, pre_ r iA0); (5, false, pre_ r (assoc iup idB ib)); (5, false, assoc r iup ifB); (7, true, post_ irp ifB);
    (8, false, assoc p idB ib); (9, true, pre_ im iX); (10, true, assoc p idB ib'); (10, true, post_ iT ib'); (12, true, assoc q idC ib'); (13, true, assoc p ie ifC); (13, false, post_ irl ifC); (15, true, assoc r ilg ifC);
    (16, false, pre_ r (assoc ilg idC ib')); (16, false, pre_ r iA1); (18, false, assoc r (cmp ilg iiC) pi); (19, true, post_ (turn (assoc r ilg iiC)) pi); (20, true, post_ (post_ irl iiC) pi); (21, true, post_ (assoc p ie iiC) pi); (22, true, assoc p (cmp ie iiC) pi);
    (21, true, assoc q iiC pi); (6, false, assoc r (cmp iup idB) ib); (17, false, assoc r (cmp ilg idC) ib')]
   [(25, 9, post_ iS ib, (fun g s => path (g 24) [g 5; turn (g 6); g 7; turn (g 8)]), LT r iup p irp idB ib);
    (26, 12, post_ iS2 ib', (fun g s => path (g 25) [g 16; turn (g 15); g 14; turn (g 12)]), LT r ilg q irl idC ib');
    (26, 10, post_ iS' ib', (fun g s => path (s 1) [turn (g 11)]), postT iS2 iT ib');
    (6, 17, pre_ r iY, (fun g s => path (turn (g 24)) [s 0; g 9; turn (s 2); g 25]), iYev);
    (5, 6, pre_ r (turn (assoc iup idB ib)), (fun g s => turn (g 5)), preT r (assoc iup idB ib));
    (5, 16, pre_ r iTC', (fun g s => path (s 4) [s 3; g 16]), preN r [turn (assoc iup idB ib); iY; assoc ilg idC ib']);
    (5, 16, pre_ r iTC, (fun g s => s 5), pr2 r iTC iTC' iTCt);
    (16, 18, pre_ r (turn iA1), (fun g s => turn (g 17)), preT r iA1);
    (4, 18, pre_ r (path iA0 [iTC; turn iA1]), (fun g s => path (g 4) [s 6; s 7]), preN r [iA0; iTC; turn iA1]);
    (4, 18, pre_ r (post_ igl pi), (fun g s => s 8), pr2 r (post_ igl pi) (path iA0 [iTC; turn iA1]) (v 35));
    (3, 19, post_ (pre_ r igl) pi, (fun g s => path (g 3) [s 9; turn (g 18)]), popre r igl pi);
    (1, 22, post_ iev pi, (fun g s => path (g 1) [g 2; s 10; g 19; g 20; g 21]), postN [turn (post_ irp iiB); assoc r iup iiB; pre_ r igl; turn (assoc r ilg iiC); post_ irl iiC; assoc p ie iiC] pi);
    (1, 22, post_ (pre_ p iga) pi, (fun g s => s 11), po2 (pre_ p iga) iev (v 34) pi);
    (0, 23, pre_ p (post_ iga pi), (fun g s => path (turn (g 0)) [s 12; g 22]), prepo p iga pi);
    (0, 8, pre_ p ibB, (fun g s => path (turn (g 0)) [g 1; g 2; g 3; g 4; turn (g 6); g 7]), LB false r iup p irp iiB pi ifB ibB);
    (8, 11, pre_ p (pre_ idB iX), (fun g s => path (turn (g 8)) [g 9; g 10]), prpr false p idB iX);
    (11, 14, pre_ p (path (post_ ithe ib') [assoc ie idC ib']), (fun g s => path (turn (g 10)) [g 11; g 12; g 13]), LT2 p ie idC idB ithe ib');
    (24, 13, pre_ q ibC, (fun g s => path (turn (g 23)) [turn (g 20); turn (g 19); g 18; g 17; turn (g 15); g 14]), LB true r ilg q irl iiC pi ifC ibC);
    (14, 23, pre_ p (path (turn (pre_ ie ibC)) [turn (assoc ie iiC pi)]), (fun g s => path (turn (g 13)) [turn (s 17); turn (g 23); g 21; g 22]), LT3 p ie iiC pi ifC ibC);
    (0, 23, pre_ p iVR, (fun g s => path (s 14) [s 15; s 16; s 18]), preN p [ibB; pre_ idB iX; path (post_ ithe ib') [assoc ie idC ib']; path (turn (pre_ ie ibC)) [turn (assoc ie iiC pi)]])]
   (fun g s => s 13) (fun g s => s 19).
Definition eqt (e e' : eq_ (K := name)) := eqv (eq_ty e) (pf e) (pf e').
Lemma VC_ok : ok_ctx name T (ctx_of VC). Proof. apply closed_sound. vmc. Qed.
Theorem value_at_point : ok_tm name T (ctx_of VC) iVp (eqt (pre_ ip (post_ iga ipi)) (pre_ ip iVR)).
Proof. apply ctm_sound. vmc. Qed.
Print Assumptions value_at_point.
