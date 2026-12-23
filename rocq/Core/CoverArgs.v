(* The map ι_B from ℤ to the total space E of the universal cover of S¹ is constant.

     [bV_ok]    for B : ℤ → E with s ; B ≡ B, B ≡ ! ; z ; B, by Core/IntegerMaps.v
     [agV_ok]   and this cell commutes with the successor
     [Qz_ok]    so all of the context of Core/CoverPoints.v has arguments at the universal cover
   The arguments are large terms, so their types are compared with the large ones as variables. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 4. b : ι_B ≡ ! ; z′, by the theorem on maps out of ℤ; over E = v 0, ι_B = v 1, u = v 2, u′ = v 3 *)
Definition ptZ := mp top_ Z_ (Z_part s_gen 2). Definition gZ := mp Z_ top_ (bang_ Z_).
Definition vB := mp Z_ (v 0) (v 1). Definition vz := cmp ptZ vB. Definition vc := cmp gZ vz. Definition sZ := suc.
Definition QBc : Ctx name := ctx_of [star; hom Z_ (v 0); eqv (hom Z_ (v 0)) (tm (cmp sZ vB)) (tm vB); eqv (hom Z_ (v 0)) (tm (cmp sZ vc)) (tm vc)].
Definition a0Z := let l := cmp ptZ gZ in path (turn (one_l vz)) [post_ (eqn top_ top_ (unit_ star top_) (tm l) (top_cc top_ (unit_ star top_) (tm l))) vz; assoc ptZ gZ vz].
Definition BaZ := [top_; v 0; tm vB; tm vc; v 2; v 3; pf a0Z].
Lemma QBc_ok : ok_ctx name T QBc. Proof. apply closed_sound. vmc. Qed.
Lemma BaZ_ok : ok_sub name T QBc (list_sub BaZ) QZ. Proof. apply (args_sound QBc QZ [] BaZ); [vmc|discriminate]. Qed.
Definition bV := sub_ same_b BaZ. Definition agV := sub_ (sub_ sucW Wa) BaZ.
Definition bvq := eqn Z_ (v 0) (tm vB) (tm vc) bV.
Definition agTy := let x := pre_ sZ bvq in let y := path (eqn Z_ (v 0) (tm (cmp sZ vB)) (tm vB) (v 2)) [bvq; turn (eqn Z_ (v 0) (tm (cmp sZ vc)) (tm vc) (v 3))] in eqv (eq_ty x) (pf x) (pf y).
Lemma bV_ok : ok_tm name T QBc bV (eq_ty bvq). Proof. refine (put _ _ _ _ _ _ QZ_ok BaZ_ok integers_same _). vmc. Qed.
Lemma agV_ok : ok_tm name T QBc agV agTy. Proof. refine (put _ _ _ _ _ _ QZ_ok BaZ_ok integers_same_suc _). vmc. Qed.
(* 5. The whole context Qc of Core/CoverPoints.v at the real cover *)
Definition uBt := pf uBQ. Definition uKt := se_ uK QA0.
Definition uBz := sub_ uBt Qa. Definition uKz := sub_ (pf uKt) Qa. Definition Bargs := [zE_; tm zI; uBz; uKz].
Lemma uB_ok : ok_tm name T Qlc uBt (eqv (ob 0 15) (tm (cmp zs zB)) (v 16)). Proof. apply ctm_sound. vmc. Qed.
Lemma uK_ok : ok_tm name T Qlc (pf uKt) (eqv (ob 0 15) (tm (cmp zs zc)) (tm zc)). Proof. apply ctm_sound. vmc. Qed.
(* the arguments, with the large ones and the glued object as variables *)
Definition Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 := asl (dA true) ++ [rl0; rl1] ++ [e1; e2; e3; e4] ++ [tm (cmp ptZ (mp Z_ e1 e2))] ++ asl [tm (cS 0); tm (cS 1); pf (cLs 0); pf (cLs 1)] ++ [sr0; sr1].
Lemma Qa_gen : Qa = Qgen (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3). Proof. reflexivity. Qed.
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
Lemma at_ i B A : lookup Qlc i = Some A -> subst_ty A (list_sub Qa) = B -> ok_tm name T empty (sub_ (v i) Qa) B.
Proof. intros l e. exact (puts _ _ _ _ _ _ Qlc_ok Qa_ok (ok_var _ _ _ _ _ l) e). Qed.
Lemma gen0 rl0 rl1 sr0 sr1 e1 e2 e3 e4 x y : let Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 in
  (subst_ty (ob 0 15) (list_sub Q) = typ QBc 1 [e1; e2; x; y]) * (subst_ty (eqv (ob 0 15) (tm (cmp zs zB)) (v 16)) (list_sub Q) = typ QBc 2 [e1; e2; x; y]) *
  (subst_ty (eqv (ob 0 15) (tm (cmp zs zc)) (tm zc)) (list_sub Q) = typ QBc 3 [e1; e2; x; y]).
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Bargs_ok : ok_sub name T empty (list_sub Bargs) QBc.
Proof.
  pose proof (gen0 (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) uBz uKz) as g. cbv zeta in g. rewrite <- Qa_gen in g. destruct g as [[g1 g2] g3].
  apply (args_known empty QBc [0; 1; 2; 3]); [reflexivity|]. repeat split.
  - exact (at_ 15 star star eq_refl eq_refl).
  - exact (at_ 16 _ (ob 0 15) eq_refl g1).
  - exact (puts _ _ _ _ _ _ Qlc_ok Qa_ok uB_ok g2).
  - exact (puts _ _ _ _ _ _ Qlc_ok Qa_ok uK_ok g3).
Qed.
Definition Qz := Qa ++ [sub_ bV Bargs; sub_ agV Bargs].
(* the agreement of b with the successor, with b as the variable 4 *)
Definition agF t := let k := eqn Z_ (v 0) (tm vB) (tm vc) t in let x := pre_ sZ k in let y := path (eqn Z_ (v 0) (tm (cmp sZ vB)) (tm vB) (v 2)) [k; turn (eqn Z_ (v 0) (tm (cmp sZ vc)) (tm vc) (v 3))] in eqv (eq_ty x) (pf x) (pf y).
Definition agTyV := agF (v 4).
Lemma ag_as t a b c d : subst_ty (agF t) (list_sub [a; b; c; d]) = subst_ty agTyV (list_sub [a; b; c; d; sub_ t [a; b; c; d]]). Proof. vm_compute. reflexivity. Qed.
Lemma agV_as a b c d : subst_ty agTy (list_sub [a; b; c; d]) = subst_ty agTyV (list_sub [a; b; c; d; sub_ bV [a; b; c; d]]). Proof. exact (ag_as bV a b c d). Qed.
Definition QF s t := let k := eqn (v 0) (v 15) (tm zB) (tm zc) (v 26) in let x := pre_ zs k in let y := path (eqn (v 0) (v 15) (tm (cmp zs zB)) (tm zB) s) [k; turn (eqn (v 0) (v 15) (tm (cmp zs zc)) (tm zc) t)] in eqv (eq_ty x) (pf x) (pf y).
Lemma QC1_as : QC1 = QF uBt (pf uKt). Proof. vm_compute. reflexivity. Qed.
Lemma gen1 rl0 rl1 sr0 sr1 e1 e2 e3 e4 b x : let Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 in let Bx := [e1; e2; sub_ uBt Q; sub_ (pf uKt) Q] in
  subst_ty (eq_ty bvq) (list_sub Bx) = typ Qc 26 (Q ++ [b; x]).
Proof. vm_compute. reflexivity. Qed.
(* both are one type over [Z; E : objects; s; B; c; u; u'; b], substituted *)
Definition AG := let s := mp (v 0) (v 0) (v 2) in let B := mp (v 0) (v 1) (v 3) in let c := mp (v 0) (v 1) (v 4) in let k := eqn (v 0) (v 1) (v 3) (v 4) (v 7) in
  let x := pre_ s k in let y := path (eqn (v 0) (v 1) (tm (cmp s B)) (v 3) (v 5)) [k; turn (eqn (v 0) (v 1) (tm (cmp s c)) (v 4) (v 6))] in eqv (eq_ty x) (pf x) (pf y).
Definition Lq s t := [v 0; v 15; tm zs; tm zB; tm zc; s; t; v 26].
Definition Lb := [Z_; v 0; tm sZ; tm vB; tm vc; v 2; v 3; v 4].
Lemma AGq s t : QF s t = subst_ty AG (list_sub (Lq s t)). Proof. vm_compute. reflexivity. Qed.
Lemma AGb : agTyV = subst_ty AG (list_sub Lb). Proof. vm_compute. reflexivity. Qed.
Lemma AGin l r : length l = 8 -> subst_ty (subst_ty AG (list_sub l)) (list_sub r) = subst_ty AG (compose (list_sub l) (list_sub r)).
Proof. intros e. do 9 (destruct l as [|? l]; try discriminate). apply (proj1 Syntax.assoc). vm_compute. reflexivity. Qed.
Lemma comp8 a b c d e f g h l : compose (list_sub [a; b; c; d; e; f; g; h]) (list_sub l) = list_sub [sub_ a l; sub_ b l; sub_ c l; sub_ d l; sub_ e l; sub_ f l; sub_ g l; sub_ h l]. Proof. reflexivity. Qed.
Lemma gen2 s t rl0 rl1 sr0 sr1 e1 e2 e3 e4 b : let Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 in
  subst_ty agTyV (list_sub [e1; e2; sub_ s (Q ++ [b]); sub_ t (Q ++ [b]); b]) = subst_ty (QF s t) (list_sub (Q ++ [b])).
Proof.
  cbv zeta. rewrite AGq, AGb, !AGin by reflexivity. apply (f_equal (subst_ty AG)). set (Q := Qgen rl0 rl1 sr0 sr1 e1 e2 e3 e4 ++ [b]). unfold Lb, Lq. rewrite !comp8.
  assert (h0 : sub_ (v 0) Q = Z_) by (vm_compute; reflexivity). assert (h1 : sub_ (v 1) Q = tm sZ) by (vm_compute; reflexivity). assert (h2 : sub_ (v 15) Q = e1) by (vm_compute; reflexivity).
  assert (h3 : sub_ (v 16) Q = e2) by (vm_compute; reflexivity). assert (h4 : sub_ (tm zc) Q = sub_ (tm vc) [e1; e2]) by (vm_compute; reflexivity). assert (h5 : sub_ (v 26) Q = b) by (vm_compute; reflexivity).
  change (tm zs) with (v 1). change (tm zB) with (v 16). rewrite h0, h1, h2, h3, h4, h5. clearbody Q. generalize (sub_ s Q) (sub_ t Q). intros x y. vm_compute. reflexivity.
Qed.
Lemma past t A b : ok_tm name T Qlc t A -> sub_ t (Qa ++ [b]) = sub_ t Qa.
Proof. intros d. pose proof (tm_scope _ _ _ _ _ d) as h. exact (proj1 (proj2 unused) t (list_sub Qa) b h). Qed.
Lemma Qz_ok : ok_sub name T empty (list_sub Qz) Qc.
Proof.
  set (b := sub_ bV Bargs). set (a := sub_ agV Bargs).
  pose proof (gen1 (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) b a) as g1. cbv zeta in g1. rewrite <- Qa_gen in g1.
  pose proof (gen2 uBt (pf uKt) (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))) (nt cE_ 0) (nt cE_ 1) (nt cE_ 2) (nt cE_ 3) b) as g2. cbv zeta in g2. rewrite <- Qa_gen, <- QC1_as, (past _ _ b uB_ok), (past _ _ b uK_ok) in g2.
  pose proof (puts _ _ _ _ _ _ QBc_ok Bargs_ok bV_ok g1) as d1.
  pose proof (puts _ _ _ _ _ _ QBc_ok Bargs_ok agV_ok (eq_trans (agV_as _ _ _ _) g2)) as d2.
  assert (e : list_sub Qz = sub_extend (sub_extend (list_sub Qa) b) a) by reflexivity. rewrite e.
  refine (ok_snoc _ _ _ _ _ _ _ (ok_snoc _ _ _ _ _ _ _ Qa_ok d1) d2).
Qed.
