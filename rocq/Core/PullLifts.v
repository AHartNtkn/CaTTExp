(* Maps into a base change, and the cells between them.

   The base change i*E of p : E → S along i : X → S is the last structure ([pull_sig]) with e : W → E,
   x : W → X and e ; p ≡ x ; i. Let σ and τ be such points, h : W → W′, and e ≡ h ; e′, x ≡ h ; x′ two
   cells that agree with the cells of σ and τ over S ([agree_ty]).
     [pull_fuse]     h ; [τ] ≡ [σ]                 (PF_)
     [pull_fuse_at]  what this cell is after the two universal maps, up and down      (PAt, PAd)
     [pull_agree]    the two cells of a lift into i*E agree over S   (lift_agree) *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Definition PS := pull_sig (K := name).
Definition s8 := Row 5 3. Definition t8 := Row 8 3. Definition h8 := Row 11 3.
Definition ue := usual_op 5 PS 6 (Row 0 5) s8 t8 h8 (v 0). Definition ux := usual_op 5 PS 7 (Row 0 5) s8 t8 h8 (v 3).
Definition s9 := Row 5 4. Definition t9 := Row 9 3. Definition h9 := Row 12 3.
Definition Le (sg ta hs : list (Tm name)) (k : nat) := let F := if Nat.eqb k 6 then v 0 else v 3 in let p := if Nat.eqb k 6 then v 2 else v 4 in
  side F (v 1) p (mp (nt sg 0) (nt ta 0) (nt hs 0)) (usual_op 5 PS k (Row 0 5) sg ta hs F) (mp (nt ta 0) F (nt ta (k - 5))).
Definition RV (sg ta hs : list (Tm name)) := let a := Le sg ta hs 6 in let b := Le sg ta hs 7 in cv (nt sg 0) (v 1) (lhs a) (lhs b) (nt sg 3) (rhs a) (pf a) (rhs b) (pf b).
Definition Cc := eqv (raw_t 5 PS 8) (raw_c 5 PS 8) (RV s9 t9 h9).
(* at h = 1 *)
Definition hs1 := ones 5 PS 8.
Definition u1 k F := usual_one 5 PS k (Row 0 5) s9 F.
(* the side at h = 1 *)
Definition sd W S0 E0 p e u := side E0 S0 p (id_ W) (eqn W E0 e (opP W (mp W E0 e)) u) (mp W E0 e).
Definition side_one W E0 e S0 p u hu := under [star; star; ob 0 1; star; ob 1 3; eqv (ob 0 1) (v 2) (opP (v 0) (mp (v 0) (v 1) (v 2))); eqv (eqv (ob 0 1) (v 2) (opP (v 0) (mp (v 0) (v 1) (v 2)))) (v 5) (pf (turn (one_l (mp (v 0) (v 1) (v 2)))))]
  (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (opP (v 0) (mp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4))))) (pf (sd (v 0) (v 3) (v 1) (v 4) (v 2) (v 5))) (pf (turn (one_l (mp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)))))) [W; E0; e; S0; p; u; hu].
Definition p0 := whisk n_st n_cell Kernel.bare_same Kernel.multimap 5 PS (ids 9) (ids 9) (fun k => unit_ star (v k)) (one_at n_st n_cell Kernel.bare_same Kernel.multimap 5 PS) (match lookup PS 8 with Some A => A | None => star end) (v 8).
Definition opv f := opP (v 0) (mp (v 0) (v 1) (v f)). Definition ot f := eqv (ob 0 1) (v f) (opv f). Definition ou f := pf (turn (one_l (mp (v 0) (v 1) (v f)))).
Definition Dw : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ot 2; eqv (ot 2) (v 5) (ou 2); ot 3; eqv (ot 3) (v 7) (ou 3)].
Definition fe := comp (v 5) (v 0) (v 6) (v 1) (v 2). Definition gx := comp (v 5) (v 3) (v 7) (v 1) (v 4).
Definition Le1 := Le s9 s8 hs1.
Definition rv_one := under Dw (eqv (ob 0 1) (opv 2) (opv 3)) (BU (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) (v 3) (v 4)) (cv (v 0) (v 1) (v 2) (v 3) (v 4) (opv 2) (v 5) (opv 3) (v 7))
  [v 5; v 1; fe; gx; v 8; pf (Le1 6); side_one (v 5) (v 0) (v 6) (v 1) (v 2) (pf (usual_op 5 PS 6 (Row 0 5) s9 s8 hs1 (v 0))) (u1 6 (v 0));
   pf (Le1 7); side_one (v 5) (v 3) (v 7) (v 1) (v 4) (pf (usual_op 5 PS 7 (Row 0 5) s9 s8 hs1 (v 3))) (u1 7 (v 3))].
Definition Cone := subst_ty Cc (list_sub (Row 0 9 ++ s8 ++ hs1)).
Definition A8 := match lookup PS 8 with Some A => A | None => star end.
Definition nb := kn_beta 5 (raw_head 5 PS 8 A8) (Row 0 8 ++ [p0]).
Definition lC := opP (v 5) (mp (v 5) (v 1) fe). Definition rC := opP (v 5) (mp (v 5) (v 1) gx).
Definition bu1 := BU (v 5) (v 5) (unit_ star (v 5)) (v 1) fe gx (v 8).
Definition base_c1 := let w := WB (v 5) (v 5) (unit_ star (v 5)) (v 1) fe gx (v 8) in let R := RV s9 s8 hs1 in
  tr2 (v 5) (v 1) lC rC (lhs_of Cone) p0 R nb (tr2 (v 5) (v 1) lC rC p0 bu1 R w rv_one).
Definition Rc := former (n_st (mk_st s_nat true 5 0)) (over_frame (Brep.take 8 PS) A8 Cc) (list_sub (Row 0 9 ++ Row 9 6 ++ [base_c1])).
(* E, S, p, X, i; W, e, x, c; W′, e′, x′, c′; h; e ≡ h ; e′; x ≡ h ; x′; the two cells agree *)
Section PullMor.
Context (ps sg ta : list (Tm name)) (h : Tm name) (ue ux : eq_ (K := name)) (KK : Tm name).
Let W := nt sg 0. Let W' := nt ta 0. Let hm := mp W W' h.
Let E0 := nt ps 0. Let S0 := nt ps 1. Let p := nt ps 2. Let X := nt ps 3. Let i := nt ps 4.
Definition es t := comp (nt t 0) E0 (nt t 1) S0 p. Definition xs t := comp (nt t 0) X (nt t 2) S0 i.
Definition nice (a b : eq_ (K := name)) := cv W S0 (es sg) (xs sg) (nt sg 3) (rhs a) (pf a) (rhs b) (pf b).
Definition se u := side E0 S0 p hm u (mp W' E0 (nt ta 1)). Definition sx u := side X S0 i hm u (mp W' X (nt ta 2)).
Definition agree_ty := eqv (eqv (hom W S0) (rhs (se ue)) (rhs (sx ux))) (nice (se ue) (sx ux)) (BU W W' h S0 (es ta) (xs ta) (nt ta 3)).
Definition he := raw_op 5 PS 6 ps sg ta [h] E0 ue. Definition hx := raw_op 5 PS 7 ps sg ta [h; he] X ux.
Definition hs3 := [h; he; hx].
Definition args14 := list_sub (ps ++ sg ++ firstn 3 ta ++ hs3).
Definition u2e := usual_op 5 PS 6 ps sg ta hs3 E0. Definition u2x := usual_op 5 PS 7 ps sg ta hs3 X.
(* W, S; f, g, c; E, e, p, X, x, i ... : the carried cell does not see the change of the two cells *)
Definition nn := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7);
     eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 9) (v 6); eqv (ob 0 1) (v 3) (v 7); eqv (eqv (ob 0 1) (v 3) (v 7)) (v 11) (v 8)] (eqv (ob 0 1) (v 5) (v 7))
   (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 7) (v 11)) (cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Definition sg_ F q0 h0 x1 a b r := (* side is a function of the cell: a ≡ b *)
  let U k := pf (side (v 1) (v 3) (v 4) (mp (v 0) (v 5) (v 6)) (eqn (v 0) (v 1) (v 2) (comp (v 0) (v 5) (v 6) (v 1) (v 7)) (v k)) (mp (v 5) (v 1) (v 7))) in
  let o := comp (v 0) (v 5) (v 6) (v 1) (v 7) in
  under [star; star; ob 0 1; star; ob 1 3; star; ob 0 5; ob 5 1; eqv (ob 0 1) (v 2) o; eqv (ob 0 1) (v 2) o; eqv (eqv (ob 0 1) (v 2) o) (v 8) (v 9)]
   (eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 5) (v 6) (v 3) (comp (v 5) (v 1) (v 7) (v 3) (v 4)))) (U 8) (U 9)
   [W; F; q0; S0; h0; W'; h; x1; a; b; r].
Definition hc : Tm name := let a := se ue in let b := sx ux in let a' := se u2e in let b' := sx u2x in let f' := rhs a in let g' := rhs b in
  let r := subst_tm Rc args14 in let l := subst_tm (lhs_of Cc) args14 in
  let wn := whiskN n_cell [false] W W' h S0 [(es ta, xs ta)] (nt ta 3) in let bu := BU W W' h S0 (es ta) (xs ta) (nt ta 3) in
  let back := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)] (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4)
       [W; S0; f'; g'; wn; bu; WB W W' h S0 (es ta) (xs ta) (nt ta 3)] in
  tr2 W S0 f' g' l (nice a' b') wn r (tr2 W S0 f' g' (nice a' b') (nice a b) wn
    (nn [W; S0; es sg; xs sg; nt sg 3; f'; pf a; g'; pf b; pf a'; sg_ E0 (nt sg 1) p (nt ta 1) (pf u2e) (pf ue) (uo 5 PS 6 ps sg ta hs3 E0 ue); pf b'; sg_ X (nt sg 2) i (nt ta 2) (pf u2x) (pf ux) (uo 5 PS 7 ps sg ta hs3 X ux)])
    (tr2 W S0 f' g' (nice a b) bu wn KK back)).
Definition hs4 := hs3 ++ [hc].
(* h ; [τ] ≡ [σ] *)
Definition pfuse := fuse_ 5 PS ps sg ta hs4.
End PullMor.
Definition Mg0 : list (Ty name) := firstn 9 (map (fun i => match lookup PS i with Some A => A | None => star end) (seq 0 9)).
Definition Mg1 := Mg0 ++ map (fun i => match lookup PS (5 + i) with Some A => subst_ty A (list_sub (Row 0 5 ++ Row 9 4)) | None => star end) (seq 0 4) ++
  [ob 5 9; eqv (ob 5 0) (v 6) (comp (v 5) (v 9) (v 13) (v 0) (v 10)); eqv (ob 5 3) (v 7) (comp (v 5) (v 9) (v 13) (v 3) (v 11))].
Definition UE := eqn (v 5) (v 0) (v 6) (comp (v 5) (v 9) (v 13) (v 0) (v 10)) (v 14). Definition UX := eqn (v 5) (v 3) (v 7) (comp (v 5) (v 9) (v 13) (v 3) (v 11)) (v 15).
Definition Mg := Mg1 ++ [agree_ty (Row 0 5) (Row 5 4) (Row 9 4) (v 13) UE UX].
Definition PF_ := pfuse (Row 0 5) (Row 5 4) (Row 9 4) (v 13) UE UX (v 16).
(* a lift into a pull: its cell, in solved form *)
Definition ceqc ps sg : eq_ := eqn (nt sg 0) (nt ps 1) (es ps sg) (xs ps sg) (nt sg 3).
Definition lift_agree ps sg : Tm name := let ta := last_all n_st 5 PS ps in let hs := last_lifts n_st 5 PS ps sg in let h := nt hs 0 in
  let a := se ps sg ta h (lk 5 PS ps sg 6 (nt ps 0)) in let b := sx ps sg ta h (lk 5 PS ps sg 7 (nt ps 3)) in let q := buq (mp (nt sg 0) (nt ta 0) h) (ceqc ps ta) in
  let ar := list_sub (ps ++ sg ++ firstn 3 ta ++ firstn 3 hs) in
  let ni := cv (nt sg 0) (nt ps 1) (es ps sg) (xs ps sg) (nt sg 3) (rhs a) (pf a) (rhs b) (pf b) in let k x := eqn (nt sg 0) (nt ps 1) (rhs a) (rhs b) x in
  let raw := subst_tm (lhs_of Cc) ar in let wn := whiskN n_cell [false] (nt sg 0) (nt ta 0) h (nt ps 1) [(es ps ta, xs ps ta)] (nt ta 3) in
  let r := subst_tm Rc ar in
  solve (l4 (ceqc ps sg) a b q ++ [ctr (csy (k raw) (k ni) r) (ctr (nt hs 3) (WB (nt sg 0) (nt ta 0) h (nt ps 1) (es ps ta) (xs ps ta) (nt ta 3)) (k raw) (k wn) q) (k ni) (k raw) q]).
Definition lift_ty ps sg := let ta := last_all n_st 5 PS ps in let hs := last_lifts n_st 5 PS ps sg in let h := nt hs 0 in
  sol_ty (ceqc ps sg) (se ps sg ta h (lk 5 PS ps sg 6 (nt ps 0))) (sx ps sg ta h (lk 5 PS ps sg 7 (nt ps 3))) (buq (mp (nt sg 0) (nt ta 0) h) (ceqc ps ta)).
(* the fused cell at up and down, for given components *)
Definition gen5 ps k := nt (last_all n_st 5 PS ps) (k - 5).
Definition pf_at ps sg ta h ue ux KK k : Tm name := let hs := hs4 ps sg ta h ue ux KK in let F := if Nat.eqb k 6 then nt ps 0 else nt ps 3 in let u := if Nat.eqb k 6 then ue else ux in
  let a := subst_tm (fuse_at_g 5 PS k (if Nat.eqb k 6 then v 0 else v 3)) (list_sub (ps ++ sg ++ ta ++ hs)) in
  let W := nt sg 0 in let hm := mp W (nt ta 0) h in let L := assoc hm (mp (nt ta 0) (Uo 5 PS ps) (lft 5 PS ps ta)) (mp (Uo 5 PS ps) F (gen5 ps k)) in let M := pre_ hm (turn (lk 5 PS ps ta k F)) in
  let P := path L [M] in let Q := lk 5 PS ps sg k F in let u' := usual_op 5 PS k ps sg ta hs F in
  (* P · u′⁻¹ · Q ≡ P · u⁻¹ · Q *)
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 4); ob 0 1; eqv (ob 0 1) (v 3) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 4 8) [turn (e 3 4 i); e 3 9 10]) in
  let c := under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [W; F; lhs P; nt sg (k - 5); rhs u; pf u'; pf u; uo 5 PS k ps sg ta (hs3 ps sg ta h ue ux) F u; pf P; rhs Q; pf Q] in
  ctr a c (at_k 5 PS ps sg ta hs k F) (path P [turn u'; Q]) (path P [turn u; Q]).
Definition pf_at' ps sg ta h ue k : eq_ := let F := if Nat.eqb k 6 then nt ps 0 else nt ps 3 in
  let hm := mp (nt sg 0) (nt ta 0) h in let L := assoc hm (mp (nt ta 0) (Uo 5 PS ps) (lft 5 PS ps ta)) (mp (Uo 5 PS ps) F (gen5 ps k)) in
  path (path L [pre_ hm (turn (lk 5 PS ps ta k F))]) [turn ue; lk 5 PS ps sg k F].
Definition PAt := pf_at (Row 0 5) (Row 5 4) (Row 9 4) (v 13) UE UX (v 16) 6.
Definition PAd := pf_at (Row 0 5) (Row 5 4) (Row 9 4) (v 13) UE UX (v 16) 7.
Definition pat_ty k (u : eq_ (K := name)) := let e := at_k 5 PS (Row 0 5) (Row 5 4) (Row 9 4) (hs4 (Row 0 5) (Row 5 4) (Row 9 4) (v 13) UE UX (v 16)) k (if Nat.eqb k 6 then v 0 else v 3) in
  eqv (eq_ty e) (pf e) (pf (pf_at' (Row 0 5) (Row 5 4) (Row 9 4) (v 13) u k)).
Theorem Mg_ok : ok_ctx name T (ctx_of Mg). Proof. apply closed_sound. vmc. Qed.
Theorem pull_fuse : good (ctx_of Mg) PF_. Proof. apply good_sound. vmc. Qed.
Theorem pull_fuse_at : (ok_tm name T (ctx_of Mg) PAt (pat_ty 6 UE) * ok_tm name T (ctx_of Mg) PAd (pat_ty 7 UX))%type.
Proof. split; apply ctm_sound; vmc. Qed.
Theorem pull_agree : ok_tm name T PS (lift_agree (Row 0 5) (Row 5 4)) (lift_ty (Row 0 5) (Row 5 4)). Proof. apply ctm_sound. vmc. Qed.

Print Assumptions pull_fuse. Print Assumptions pull_fuse_at. Print Assumptions pull_agree.
