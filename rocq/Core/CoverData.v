(* The universal cover of S¹ as an instance of the abstract data of Core/CoverPoints.v.

   Over an object A with a self-equivalence e (the context D of Core/CircleFamilies.v), U is A ×_⊤ (⊤ ⊔ ⊤),
   up and leg are its two maps to A, and for i = 0, 1 r_i : C_i → U is the part of U over the point i.
     [cRl_ok]   r_i ; leg ≡ p_i ; e_i, with e_0 = 1 and e_1 = e
     [cSr_ok]   p_i : C_i → A is invertible
     [Qa_ok]    at A = ℤ and e = the successor, these and the glued object E = A ⊔_U A are arguments for the
                context of Core/CoverPoints.v, up to b : ι_B ≡ ! ; z ; ι_B, which is in Core/CoverArgs.v *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation psig := (pull_sig (K := name)). Local Notation csig := (ext_sig (K := name) true).
(* 1. The data of Core/CoverPoints.v over an object A = v 0 with a self-equivalence e = v 1 *)
Definition aW := whole oA. Definition aP i := pt oA i.
Definition cUp := pr_ psig aW. Definition cLg := cmp hA (pr_ psig aW).
Definition cR i := FamilyOver.r_ oA i. Definition cPr i := pr_ csig (aP i). Definition cK i := k_hat oA oA k0 k1 i.
Definition cRp i := r_pr oA i.
(* r_i ; (h ; pr) ≡ k_i *)
Definition cRl i := path (turn (assoc (cR i) hA (pr_ psig aW))) [square_l oA oA k0 k1 i; path (assoc (cK i) (cR i) (pr_ psig aW)) [pre_ (cK i) (r_pr oA i); lift_leg csig true (aP i) (ki k0 k1 i) (cd_ csig (aP i)) false]].
Definition bA := mp A_ top_ (bang_ A_).
Definition cS i := lift_ csig true (aP i) i1 bA. Definition cLs i := lift_leg csig true (aP i) i1 bA false.
Definition cSr i := let p := cPr i in let c := cd_ csig (aP i) in let l := cmp (cmp p (cS i)) c in let r := cmp (id_ (C (aP i))) c in
  comma_by (aP i) (cmp p (cS i)) (id_ (C (aP i))) (path (assoc p (cS i) p) [pre_ p (cLs i); one_r p; turn (one_l p)]) (eqn (dom l) (cod_ l) (tm l) (tm r) (top_cc (dom l) (tm l) (tm r))).
Definition psD := [UA; A_; A_; tm cUp; tm cLg].
Definition coE := upsS psD.
Definition dA (x : bool) := [A_; tm ea; UA; tm cUp; tm cLg; C (aP 0); C (aP 1); tm (cR 0); tm (cR 1); tm (cPr 0); tm (cPr 1); pf (cRp 0); pf (cRp 1)].
(* 2. They are typed. The large ones by the lemmas of Core/FamilyOver.v *)
Lemma l02 : 0 < 2. Proof. lia. Qed. Lemma l12 : 1 < 2. Proof. lia. Qed.
Lemma k_ok : ok_tm name T D (tm k0) (hom (C (aP 0)) A_) * ok_tm name T D (tm k1) (hom (C (aP 1)) A_).
Proof. destruct maps_ok as [[[[[g1 g2] _] _] _] _]. split; [exact (over_pt_ok i1 g1 eq_refl eq_refl 0 l02)|exact (over_pt_ok ea g2 eq_refl eq_refl 1 l12)]. Qed.
Ltac gx := unfold EquationCells.path; lazymatch goal with
  | |- Equations.good _ (EquationCells.thn _ _ _) => apply good_thn; [exact wD|gx|gx|reflexivity..]
  | |- Equations.good _ (turn _) => apply good_turn; [exact wD|gx]
  | |- Equations.good _ (pre_ _ _) => apply good_pre; [exact wD|gx|gx|reflexivity]
  | |- Equations.good _ (post_ _ _) => apply good_post; [exact wD|gx|gx|reflexivity]
  | |- Equations.good _ (assoc _ _ _) => apply good_assoc; [gx|gx|gx|reflexivity|reflexivity]
  | |- Equations.good _ (one_l _) => refine (fst (fst (good_one_l D _ _))); gx
  | |- Equations.good _ (one_r _) => refine (snd (fst (good_one_l D _ _))); gx
  | |- Equations.goodm _ (cmp _ _) => first [match goal with h : ?A |- ?A => exact h end | apply good_cmp; [gx|gx|reflexivity]]
  | |- Equations.goodm _ (id_ _) => apply good_id; gx
  | |- Equations.good _ (lift_leg _ _ _ _ _ _) => match goal with h : forall b : bool, Equations.good _ (lift_leg ?E ?r ?x ?f ?g b) |- Equations.good _ (lift_leg ?E ?r ?x ?f ?g _) => exact (h _) end
  | |- _ => first [match goal with h : ?A |- ?A => exact h end | match goal with h : Equations.goodm _ ?f |- ok_tm _ _ _ (dom ?f) _ => exact (fst (fst h)) | h : Equations.goodm _ ?f |- ok_tm _ _ _ (cod_ ?f) _ => exact (snd (fst h)) end | match goal with |- ?G => idtac "UNSOLVED" G end] end.
Lemma cRl_ok i : i < 2 -> good D (cRl i).
Proof.
  intros lt. destruct k_ok as [d0 d1]. set (o := oA). pose proof oA_ok as go. fold o in go.
  destruct (F_ok D wD o A_ (bang_ A_) (bang_ (Two top_)) go go _ _ d0 d1) as [F Fi]. specialize (Fi i lt). destruct (h_legs D wD o A_ (bang_ A_) (bang_ (Two top_)) go go _ _ d0 d1) as [gh lh].
  destruct (hat_legs D o A_ (bang_ A_) (bang_ (Two top_)) go go _ _ d0 d1 i lt) as [gk lk].
  destruct (Ob_ok D psig (whole o) (left eq_refl) (whole_ok D o go)) as [p1 p2]. destruct (Ob_ok D csig (pt o i) (right eq_refl) (pt_ok D o go i lt)) as [q1 q2].
  destruct (cd_ok D wD (whole o) (whole_ok D o go)) as [[[gc gd_] _] dc]. destruct (FamilyOver.r_ok D wD o go i lt) as [[r rp] rc].
  pose proof (Sr_ok D o go i lt) as s. pose proof (Srz_ok D o go A_ i lt (E'_ok D o A_ (bang_ A_) (bang_ (Two top_)) go)) as sz. pose proof (Sz_ok D wD o go A_ i lt (E'_ok D o A_ (bang_ A_) (bang_ (Two top_)) go)) as w.
  destruct i as [|[|i]]; [| |lia].
  - unfold cRl, square_l. cbv zeta. gx.
  - unfold cRl, square_l. cbv zeta. gx.
Qed.
Lemma cSr_ok i : i < 2 -> good D (cSr i).
Proof.
  intros lt. pose proof oA_ok as go. pose proof (pt_ok D oA go i lt) as ga. destruct (Ob_ok D csig (aP i) (right eq_refl) ga) as [q1 q2].
  assert (dC : ok_tm name T D (C (aP i)) star) by exact (fst (fst q1)).
  assert (g1 : goodm D i1) by (apply good_id; exact (fst (fst (fst go)))).
  assert (gb : goodm D bA) by (repeat split; apply ctm_sound; vm_compute; reflexivity).
  destruct (lift_ok D true (aP i) i1 bA ga g1 gb eq_refl eq_refl eq_refl) as [gS lS]. fold (cS i) in gS.
  assert (gp : goodm D (cmp (cPr i) (cS i))) by gx. assert (g_ : goodm D (id_ (C (aP i)))) by (exact (good_id D _ (fst (fst q1)))).
  assert (gl : goodm D (cmp (cmp (cPr i) (cS i)) (cd_ csig (aP i)))) by gx. assert (gr : goodm D (cmp (id_ (C (aP i))) (cd_ csig (aP i)))) by gx.
  unfold cSr. cbv zeta. refine (comma_by_ok D (aP i) (C (aP i)) _ _ ga (fst (fst q1)) _ _ (snd gp) (snd g_) _ _ _ _); [| |reflexivity|reflexivity].
  - unfold cLs. gx.
  - assert (P2 : ctm (ctx_of [star; hom (v 0) top_; hom (v 0) top_]) (top_cc (v 0) (v 1) (v 2)) (eqv (hom (v 0) top_) (v 1) (v 2)) = true) by (vm_compute; reflexivity).
    refine (moved D [star; hom (v 0) top_; hom (v 0) top_] [_; _; _] _ _ _ _ _ P2 _ _ _); [apply closed_sound; vm_compute; reflexivity| |reflexivity|reflexivity].
    unfold list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact (fst (fst q1))|exact (snd gl)|exact (snd gr)]]). constructor.
Qed.
(* 3. At ℤ: the glued object, and the data over the empty context *)
Definition az (t : Tm name) := subst_tm t Z_auto. Definition asl := map (fun t => az t).
Definition psZ := asl psD. Definition cE_ := asl coE.
Definition zE_ := nt cE_ 0. Definition zI := mp Z_ zE_ (nt cE_ 1).
Definition zpt_ := cmp (mp top_ Z_ (Z_part s_gen 2)) zI.
Definition rl_ i := az (pf (cRl i)).
Definition Qrest rl0 rl1 sr0 sr1 := asl (dA true) ++ [rl0; rl1] ++ cE_ ++ [tm zpt_] ++ asl [tm (cS 0); tm (cS 1); pf (cLs 0); pf (cLs 1)] ++ [sr0; sr1].
Definition Qa := Qrest (rl_ 0) (rl_ 1) (az (pf (cSr 0))) (az (pf (cSr 1))).
Definition Qlc := ctx_of Ql.
Lemma Qlc_ok : ok_ctx name T Qlc. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Lemma from_D t A B : ok_tm name T D t A -> same_ty (subst_ty A Z_auto) B = true -> ok_tm name T empty (az t) B.
Proof. intros d e. refine (ok_as _ _ _ _ (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok d) e). Qed.
Lemma Qa_ok : ok_sub name T empty (list_sub Qa) Qlc.
Proof.
  apply (args_known empty Qlc [13; 14; 24; 25]); [vmc|]. repeat split.
  - apply (from_D _ _ _ (cRl_ok 0 l02)). vmc.
  - apply (from_D _ _ _ (cRl_ok 1 l12)). vmc.
  - apply (from_D _ _ _ (cSr_ok 0 l02)). vmc.
  - apply (from_D _ _ _ (cSr_ok 1 l12)). vmc.
Qed.
