(* How the glue of the universal cover lies over the loop of its base.

     [faT]              a map with a left inverse is faithful on equations
     [from_values]      over an abstract context: the values of γ₀ ▹ π and γ₁ ▹ π at the two points give
                        the cell s ◃ (ι ; π ≡ d ; b), through s ; ι ≡ ι, as the same cell followed by
                        X₁ · X₀⁻¹, the loop of the base
     [cover_over_loop]  this for the data of Core/CoverPoints.v over a base ⊤ ⊔_A ⊤ (the context OM)
     [LKa_ok]           so these data are arguments for the context LK of Core/PullLiftLoops.v
   The arguments at the circle are in Core/CoverOverLoop.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* maps with a left inverse are faithful on equations: x ≡ y from s ◃ x ≡ s ◃ y, for l ; s ≡ 1 *)
Definition fai1 (l s : map_ (K := name)) (x y : eq_ (K := name)) (t : Tm name) : Tm name := let a := lhs_m x in let b := rhs_m x in
  calc [(0, true, assoc l s a); (1, true, pre_ l (pre_ s y)); (2, false, assoc l s b)]
   [(1, 2, pre_ l (pre_ s x), (fun g s => g 1), pr2 l (pre_ s x) (pre_ s y) t); (0, 3, pre_ (cmp l s) x, (fun g s => path (g 0) [s 0; turn (g 2)]), prpr true l s x); (0, 3, pre_ (cmp l s) y, (fun g s => path (g 0) [g 1; turn (g 2)]), prpr true l s y)]
   (fun g s => s 1) (fun g s => s 2).
Definition faith (l s : map_ (K := name)) (eps : eq_ (K := name)) (x y : eq_ (K := name)) (t : Tm name) : Tm name := let a := lhs_m x in let b := rhs_m x in let ph := cmp l s in
  calc [(0, false, one_l a); (1, false, post_ eps a); (2, true, pre_ ph y); (3, true, post_ eps b); (4, true, one_l b)]
   [(2, 3, pre_ ph x, (fun g s => g 2), fai1 l s x y t); (0, 5, x, (fun g s => path (turn (g 0)) [turn (g 1); s 0; g 3; g 4]), csy (nbl eps x) x (nb_ eps x)); (0, 5, y, (fun g s => path (turn (g 0)) [turn (g 1); g 2; g 3; g 4]), csy (nbl eps y) y (nb_ eps y))]
   (fun g s => s 1) (fun g s => s 2).
Definition FaC : list (Ty name) := [star; star; ob 0 1; ob 1 0; eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1)); star; ob 1 5; ob 1 5; eqv (ob 1 5) (v 6) (v 7); eqv (ob 1 5) (v 6) (v 7);
  eqv (eq_ty (pre_ (mpv 0 1 2) (eqn (v 1) (v 5) (v 6) (v 7) (v 8)))) (pf (pre_ (mpv 0 1 2) (eqn (v 1) (v 5) (v 6) (v 7) (v 8)))) (pf (pre_ (mpv 0 1 2) (eqn (v 1) (v 5) (v 6) (v 7) (v 9))))].
Definition faT : Tm name := faith (mpv 1 0 3) (mpv 0 1 2) (eqn (v 1) (v 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1)) (v 4)) (eqn (v 1) (v 5) (v 6) (v 7) (v 8)) (eqn (v 1) (v 5) (v 6) (v 7) (v 9)) (v 10).
(* the fact about the cover, from the two values.
   0 Z, 1 E, 2 S, 3 ⊤, 4 s, 5 ι_B, 6 ι_C, 7 π, 8 dB, 9 dC, 10 b, 11 b′, 12 bB, 13 bC, 14 γ₀, 15 γ₁, 16 θ₀, 17 θ₁, 18 X₀, 19 X₁, 20 21 the two values *)
Definition js := mpv 0 0 4. Definition jB := mpv 0 1 5. Definition jC := mpv 0 1 6. Definition jp := mpv 1 2 7. Definition jdB := mpv 0 3 8. Definition jdC := mpv 0 3 9. Definition jb := mpv 3 2 10. Definition jb' := mpv 3 2 11.
Definition jbB : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp jB jp)) (tm (cmp jdB jb)) (v 12). Definition jbC : eq_ (K := name) := eqn (v 0) (v 2) (tm (cmp jC jp)) (tm (cmp jdC jb')) (v 13).
Definition jid := mp (v 0) (v 0) (unit_ star (v 0)).
Definition je i := if Nat.eqb i 0 then jid else js.
Definition jga i : eq_ (K := name) := eqn (v 0) (v 1) (v 5) (tm (cmp (je i) jC)) (v (14 + i)).
Definition jth i : eq_ (K := name) := eqn (v 0) (v 3) (v 8) (tm (cmp (je i) jdC)) (v (16 + i)).
Definition jX i : eq_ (K := name) := eqn (v 3) (v 2) (v 10) (v 11) (v (18 + i)).
Definition jV i : eq_ (K := name) := path jbB [pre_ jdB (jX i); path (post_ (jth i) jb') [assoc (je i) jdC jb']; path (turn (pre_ (je i) jbC)) [turn (assoc (je i) jC jp)]].
Definition JC : list (Ty name) := [star; star; star; star; ob 0 0; ob 0 1; ob 0 1; ob 1 2; ob 0 3; ob 0 3; ob 3 2; ob 3 2; eq_ty jbB; eq_ty jbC; eq_ty (jga 0); eq_ty (jga 1); eq_ty (jth 0); eq_ty (jth 1); eq_ty (jX 0); eq_ty (jX 1);
  eqv (eq_ty (jV 0)) (pf (post_ (jga 0) jp)) (pf (jV 0)); eqv (eq_ty (jV 1)) (pf (post_ (jga 1) jp)) (pf (jV 1))].
Definition jde := path (jga 0) [one_l jC]. Definition ju := path (pre_ js jde) [turn (jga 1)].
Definition jtd := path (jth 0) [one_l jdC]. Definition jux := path (jth 1) [turn (pre_ js jtd)].
Definition jL := path (jX 1) [turn (jX 0)].
Definition jKP := path (turn (assoc js jB jp)) [post_ ju jp; jbB; pre_ jdB jL; post_ jux jb; assoc js jdB jb].
(* v₀ without the unit: δ₀ ▹ π from θ₀ · 1_l *)
Definition jW := path jbB [pre_ jdB (jX 0); post_ jtd jb'; turn jbC].
Definition J1d : list (Ty name) := [star; star; star; ob 0 1; ob 0 1; ob 1 2; eqv (ob 0 1) (v 3) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 4))].
Definition post1 (e : eq_ (K := name)) (g h : map_ (K := name)) : Tm name := let G_ := mpv 0 1 4 in let H := mpv 1 2 5 in let E0 := eqn (v 0) (v 1) (v 3) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 4)) (v 6) in let I := mp (v 0) (v 0) (unit_ star (v 0)) in let L := post_ (path E0 [one_l G_]) H in
  under J1d (eq_ty L) (pf L) (pf (path (post_ E0 H) [assoc I G_ H; one_l (cmp G_ H)])) [from e; to e; cod_ h; lhs e; tm g; tm h; pf e].
Definition un1 (e : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let I := mp (v 0) (v 0) (unit_ star (v 0)) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eq_ty (pre_ I E0)) (pf (pre_ I E0)) (pf (path (one_l (mpv 0 1 2)) [E0; turn (one_l (mpv 0 1 3))])) [from e; to e; lhs e; rhs e; pf e].
Definition jWt : Tm name := let fB := cmp jdB jb in let fC := cmp jdC jb' in let gC := cmp jC jp in
  calc [(0, true, jbB); (1, true, pre_ jdB (jX 0)); (2, true, post_ (jth 0) jb'); (3, true, assoc jid jdC jb'); (4, true, one_l fC); (5, false, jbC); (6, false, one_l gC); (7, false, assoc jid jC jp)]
   [(4, 7, turn (pre_ jid jbC), (fun g s => path (g 4) [turn (g 5); turn (g 6)]), csy (path (one_l fC) [turn jbC; turn (one_l gC)]) (turn (pre_ jid jbC)) (calc [(0, true, one_l fC); (1, false, jbC); (2, false, one_l gC)] [(3, 0, pre_ jid jbC, (fun g s => path (g 2) [g 1; turn (g 0)]), un1 jbC)] (fun g s => path (g 0) [turn (g 1); turn (g 2)]) (fun g s => turn (s 0))));
    (0, 8, post_ (jga 0) jp, (fun g s => path (g 0) [g 1; path (g 2) [g 3]; path (s 0) [turn (g 7)]]), v 20);
    (0, 6, post_ jde jp, (fun g s => path (s 1) [g 7; g 6]), post1 (jga 0) jC jp); (2, 5, post_ jtd jb', (fun g s => path (g 2) [g 3; g 4]), post1 (jth 0) jdC jb')]
   (fun g s => s 2) (fun g s => path (g 0) [g 1; s 3; turn (g 5)]).
(* interchange, solved for e ▹ x *)
Definition inter' (e k : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let K0 := eqn (v 1) (v 2) (v 6) (v 7) (v 8) in let L := post_ E0 (mpv 1 2 6) in
  let R := path (pre_ (mpv 0 1 3) K0) [post_ E0 (mpv 1 2 7); turn (pre_ (mpv 0 1 4) K0)] in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2; ob 1 2; eqv (ob 1 2) (v 6) (v 7)] (eq_ty L) (pf L) (pf R) [from e; to e; to k; lhs e; rhs e; pf e; lhs k; rhs k; pf k].
Definition jKPt : Tm name := let s := js in let st := pre_ s jtd in
  calc [(0, false, assoc s jB jp); (0, true, pre_ s jbB); (2, true, pre_ s (pre_ jdB (jX 0))); (3, true, pre_ s (post_ jtd jb')); (4, false, pre_ s jbC); (5, false, assoc s jC jp); (4, false, assoc s jdC jb'); (7, false, post_ (jth 1) jb'); (8, false, pre_ jdB (jX 1)); (9, false, jbB);
     (8, false, pre_ jdB (jX 0)); (11, true, post_ (jth 1) jb); (2, false, assoc s jdB jb); (3, false, assoc s jdB jb')]
   [(4, 5, pre_ s (turn jbC), (fun g s => turn (g 4)), preT s jbC);
    (0, 5, pre_ s jW, (fun g s => path (g 1) [g 2; g 3; s 0]), preN s [jbB; pre_ jdB (jX 0); post_ jtd jb'; turn jbC]);
    (0, 5, pre_ s (post_ jde jp), (fun g s => s 1), pr2 s (post_ jde jp) jW jWt);
    (1, 6, post_ (pre_ s jde) jp, (fun g s => path (g 0) [s 2; turn (g 5)]), popre s jde jp);
    (10, 6, post_ (jga 1) jp, (fun g s => path (g 9) [g 8; path (g 7) [g 6]; path (turn (g 4)) [turn (g 5)]]), v 21);
    (1, 10, post_ ju jp, (fun g s => path (s 3) [turn (s 4)]), postT (pre_ s jde) (jga 1) jp);
    (8, 11, pre_ jdB (turn (jX 0)), (fun g s => turn (g 10)), preT jdB (jX 0));
    (9, 11, pre_ jdB jL, (fun g s => path (g 8) [s 6]), preN jdB [jX 1; turn (jX 0)]);
    (14, 7, post_ st jb', (fun g s => path (g 13) [g 3; turn (g 6)]), popre s jtd jb');
    (13, 14, pre_ (cmp s jdB) (jX 0), (fun g s => path (g 12) [g 2; turn (g 13)]), prpr true s jdB (jX 0));
    (12, 7, pre_ (cmp s jdC) (jX 0), (fun g s => path (turn (g 11)) [g 10; g 7]), inter (jth 1) (jX 0));
    (13, 12, post_ st jb, (fun g s => path (s 9) [s 8; turn (s 10)]), inter' st (jX 0));
    (11, 13, post_ jux jb, (fun g s => path (g 11) [turn (s 11)]), postT (jth 1) st jb)]
   (fun g s => g 1) (fun g s => path (turn (g 0)) [s 5; g 9; s 7; s 12; g 12]).
(* The data of Core/CoverPoints.v over a base S = ⊤ ⊔_A ⊤, with S and its cell χ as variables *)
Definition oA_ := v 26. Definition ooS := v 27. Definition ooj := mpv 26 26 28.
Definition oj' : map_ (K := name) := mp (v 26) top_ (v 28). Definition oio i : map_ (K := name) := mp top_ (v 26) (v (29 + i)). Definition odd := mpv 2 26 31.
Definition odB : map_ (K := name) := mp (v 0) top_ (v 32). Definition odC : map_ (K := name) := mp (v 0) top_ (v 33).
Definition obb : map_ (K := name) := mp top_ (v 27) (v 34). Definition obb' : map_ (K := name) := mp top_ (v 27) (v 35). Definition oppi := mpv 15 27 36.
Definition orho i : eq_ (K := name) := eqn (zC i) (v 26) (tm (cmp (zr i) odd)) (tm (cmp (cmp (zp i) odB) (oio i))) (v (37 + i)).
Definition oth : eq_ (K := name) := eqn (v 2) top_ (tm (cmp zup odB)) (tm (cmp odd oj')) (v 39). Definition oth' : eq_ (K := name) := eqn (v 2) top_ (tm (cmp zlg odC)) (tm (cmp odd oj')) (v 40).
Definition oochi : eq_ (K := name) := eqn (v 26) (v 27) (tm (cmp oj' obb)) (tm (cmp oj' obb')) (v 41).
Definition oobB : eq_ (K := name) := eqn (v 0) (v 27) (tm (cmp zB oppi)) (tm (cmp odB obb)) (v 42). Definition oobC : eq_ (K := name) := eqn (v 0) (v 27) (tm (cmp zCc oppi)) (tm (cmp odC obb')) (v 43).
Definition ooTC := path (turn (assoc zup odB obb)) [post_ oth obb; assoc odd oj' obb; pre_ odd oochi; turn (assoc odd oj' obb'); turn (post_ oth' obb'); assoc zlg odC obb'].
Definition ooA0 := path (assoc zup zB oppi) [pre_ zup oobB]. Definition ooA1 := path (assoc zlg zCc oppi) [pre_ zlg oobC].
Definition OMl : list (Ty name) := Ql ++ [star; star; hom (v 26) top_; hom top_ (v 26); hom top_ (v 26); ob 2 26; hom (v 0) top_; hom (v 0) top_; hom top_ (v 27); hom top_ (v 27); ob 15 27; eq_ty (orho 0); eq_ty (orho 1); eq_ty oth; eq_ty oth'; eq_ty oochi; eq_ty oobB; eq_ty oobC;
  eqv (eq_ty (post_ zgl oppi)) (pf (post_ zgl oppi)) (pf (path ooA0 [ooTC; turn ooA1]))].
Definition OM := ctx_of OMl.
Definition tcc (V : Tm name) (f g : map_ (K := name)) := top_cc V (tm f) (tm g).
Definition VA0 i := [zC i; zU; oA_; top_; ooS; zZ; zE; tm (zr i); tm (zp i); tm zup; tm zlg; tm (ze i); v 28; v (29 + i); v 31; v 32; v 33; v 34; v 35; v 16; v 17; v 36;
  v (11 + i); v (13 + i); tcc top_ (cmp (oio i) oj') (id_ top_); v (37 + i); v 39; v 40; v 41; v 42; v 43; v 18; gaQ i; tcc zZ odB (cmp (ze i) odC); sqQ i; v 44].
Definition esb (e : eq_ (K := name)) l := eqn (sub_ (from e) l) (sub_ (to e) l) (sub_ (lhs e) l) (sub_ (rhs e) l) (sub_ (pf e) l).
Definition tsam (x y : eq_ (K := name)) := top_same (from x) (lhs x) (rhs x) (pf x) (pf y).
Definition VA i := let l := VA0 i in l ++ [tsam (esb (pre_ ir ith) l) (esb (iF iS) l); tsam (esb (pre_ ir ith') l) (esb (iF iS') l)].
Lemma OM_ok : ok_ctx name T OM. Proof. apply closed_sound. vmc. Qed.
Lemma FaC_ok : ok_ctx name T (ctx_of FaC) * ok_tm name T (ctx_of FaC) faT (eqv (eqv (ob 1 5) (v 6) (v 7)) (v 8) (v 9)).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem from_values : ok_ctx name T (ctx_of JC) * ok_tm name T (ctx_of JC) jKPt (eqt (pre_ js jbB) jKP).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma VA_ok i : i < 2 -> ok_sub name T OM (list_sub (VA i)) (ctx_of VC).
Proof. intros l. destruct i as [|[|i]]; [| |lia]; (apply (args_sound OM (ctx_of VC) [] (VA _)); [vmc|discriminate]). Qed.
Definition oga i : eq_ (K := name) := eqn (v 0) (v 15) (v 16) (tm (cmp (ze i) zCc)) (gaQ i).
Definition othe i : eq_ (K := name) := eqn (v 0) top_ (v 32) (tm (cmp (ze i) odC)) (tcc zZ odB (cmp (ze i) odC)).
Definition oX i : eq_ (K := name) := esb iX (VA i).
Definition oV i := path oobB [pre_ odB (oX i); path (post_ (othe i) obb') [assoc (ze i) odC obb']; path (turn (pre_ (ze i) oobC)) [turn (assoc (ze i) zCc oppi)]].
Definition Fai i := [zC i; v 0; tm (zp i); v (20 + i); v (22 + i); ooS; tm (cmp zB oppi); rhs (post_ (oga i) oppi); pf (post_ (oga i) oppi); pf (oV i); sub_ iVp (VA i)].
Definition oVt i := sub_ faT (Fai i).
Definition Jar := [v 0; v 15; ooS; top_; v 1; v 16; v 17; v 36; v 32; v 33; v 34; v 35; v 42; v 43; gaQ 0; gaQ 1; pf (othe 0); pf (othe 1); pf (oX 0); pf (oX 1); oVt 0; oVt 1].
Lemma FaC_len : length FaC = 11. Proof. reflexivity. Qed.
Lemma Fai_ok i : i < 2 -> ok_sub name T OM (list_sub (Fai i)) (ctx_of FaC).
Proof.
  intros l. pose proof (puts _ _ _ _ _ _ VC_ok (VA_ok i l) value_at_point eq_refl) as d.
  apply (args_known OM (ctx_of FaC) [10]); [destruct i as [|[|i]]; [| |lia]; vmc|]. repeat split. refine (ok_as _ _ _ _ d _). destruct i as [|[|i]]; [| |lia]; vmc.
Qed.
Lemma oVt_ok i : i < 2 -> ok_tm name T OM (oVt i) (eqt (post_ (oga i) oppi) (oV i)).
Proof. intros l. refine (ok_as _ _ _ _ (puts _ _ _ _ _ _ (fst FaC_ok) (Fai_ok i l) (snd FaC_ok) eq_refl) _). destruct i as [|[|i]]; [| |lia]; vmc. Qed.
Lemma Jar_ok : ok_sub name T OM (list_sub Jar) (ctx_of JC).
Proof.
  apply (args_known OM (ctx_of JC) [20; 21]); [vmc|]. repeat split; [refine (ok_as _ _ _ _ (oVt_ok 0 ltac:(lia)) _)|refine (ok_as _ _ _ _ (oVt_ok 1 ltac:(lia)) _)]; vmc.
Qed.
(* s ◃ (ι_B ; π ≡ dB ; b) through u : s ; ι_B ≡ ι_B, and the loop L = X₁ · X₀⁻¹ *)
Definition ouu : eq_ (K := name) := eqn (v 0) (v 15) (tm (cmp zs zB)) (v 16) uBt.
Definition oL : eq_ (K := name) := path (oX 1) [turn (oX 0)].
Definition oux : eq_ (K := name) := esb jux Jar.
Definition oKP := path (turn (assoc zs zB oppi)) [post_ ouu oppi; oobB; pre_ odB oL; post_ oux obb; assoc zs odB obb].
Definition oKPt := sub_ jKPt Jar.
Theorem cover_over_loop : ok_tm name T OM oKPt (eqt (pre_ zs oobB) oKP).
Proof. refine (ok_as _ _ _ _ (puts _ _ _ _ _ _ (fst from_values) Jar_ok (snd from_values) eq_refl) _). vmc. Qed.
(* the same over the data of the cover: t : E → ⊤ and κ : t ; b ≡ π *)
Definition okk : eq_ (K := name) := eqn (v 15) (v 27) (comp (v 15) top_ (v 45) (v 27) (v 34)) (v 36) (v 46).
Definition ON := ctx_of (OMl ++ [hom (v 15) top_; eq_ty okk]).
Definition LKa := [v 0; v 15; top_; ooS; v 1; v 16; v 45; v 34; v 36; v 46; v 32; v 42; uBt; pf oL; pf oux; sub_ oKPt (Row 0 45)].
Lemma ON_ok : ok_ctx name T ON. Proof. apply closed_sound. vmc. Qed.
Lemma LKa_ok : ok_sub name T ON (list_sub LKa) (ctx_of LK).
Proof.
  assert (w : ok_sub name T ON (list_sub (Row 0 45)) OM) by (apply (args_sound ON OM [] (Row 0 45)); [vmc|discriminate]).
  pose proof (Kernel.kernel_subst _ _ OM ON _ _ _ OM_ok w cover_over_loop) as d.
  apply (args_known ON (ctx_of LK) [15]); [vmc|]. repeat split. refine (ok_as _ _ _ _ d _). vmc.
Qed.
Print Assumptions cover_over_loop.
