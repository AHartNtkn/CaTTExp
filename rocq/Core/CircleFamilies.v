(* For any object A with maps e, e′ : A → A, e ; e′ ≡ 1 and e′ ; e ≡ 1: the map h of
   A ×_⊤ (⊤ ⊔ ⊤) to itself, over ⊤ ⊔ ⊤, that is 1 at the first point and e at the second, and its
   inverse, given by 1 and e′ ([hA_inverse]). It is the h that glues a family over S¹ in
   Core/CircleZ.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.ConstantTargets Core.Equations Core.TopGroupoid Core.CircleExamples Core.FamilyCases Core.FamilyMaps Core.FamilyOver.
Import ListNotations.

Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation cmp := (@cmp name). Local Notation mp := (@mp name).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation same := (EquationCells.same n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation psig := (pull_sig (K := name)). Local Notation csig := (ext_sig (K := name) true).
(* 1. An object A with maps e, e′ : A → A, inverse to each other *)
Definition Auto : list (Ty name) := [star; ob 0 0; ob 0 0; eqv (ob 0 0) (comp (v 0) (v 0) (v 1) (v 0) (v 2)) (unit_ star (v 0)); eqv (ob 0 0) (comp (v 0) (v 0) (v 2) (v 0) (v 1)) (unit_ star (v 0))].
Definition A_ := v 0. Definition ea := mp A_ A_ (v 1). Definition ea' := mp A_ A_ (v 2).
Definition ab := eqn A_ A_ (tm (cmp ea ea')) (unit_ star A_) (v 3). Definition ba := eqn A_ A_ (tm (cmp ea' ea)) (unit_ star A_) (v 4).
Definition oA : ov := mkov A_ (bang_ A_) top_ (bang_ (Two top_)).
Example same_points : top_ = point /\ bang_ two = to_point two /\ Two top_ = two. Proof. vm_compute. repeat split; reflexivity. Qed.
(* A map e : A → A as a map A ↓ ⊤ → A, and the cell for its inverse *)
Definition over_pt i (e : map_ (K := name)) : map_ := cmp (pr_ csig (pt oA i)) e.
Definition cancel (k0 k1 l0 l1 e e' : map_ (K := name)) (c : eq_ (K := name)) i : eq_ := let p := pt oA i in let kh := k_hat oA oA k0 k1 i in
  path (turn (assoc kh (pr_ csig p) e')) [post_ (lift_leg csig true p (ki k0 k1 i) (cd_ csig p) false) e'; assoc (pr_ csig p) e e'; pre_ (pr_ csig p) c; one_r (pr_ csig p)].
(* h is 1 over the first point and e over the second *)
Definition i1 := id_ A_. Definition ii := one_l i1.
Definition k0 := over_pt 0 i1. Definition k1 := over_pt 1 ea. Definition l0 := over_pt 0 i1. Definition l1 := over_pt 1 ea'.
Definition hA := h_ oA oA k0 k1. Definition hA' := h_ oA oA l0 l1.
Definition ab_ := h_inverse oA oA k0 k1 l0 l1 (cancel k0 k1 l0 l1 i1 i1 ii 0) (cancel k0 k1 l0 l1 ea ea' ab 1).
Definition ba_ := h_inverse oA oA l0 l1 k0 k1 (cancel l0 l1 k0 k1 i1 i1 ii 0) (cancel l0 l1 k0 k1 ea' ea ba 1).
Definition JA := J (whole oA).
Definition D := ctx_of Auto.
Lemma wD : ok_ctx name T D. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Local Notation ok_ := (ok_tm name T D). Local Notation good := (good D). Local Notation goodm := (goodm D).
Ltac gd := unfold path; lazymatch goal with
  | |- Equations.good _ (thn _ _) => apply good_thn; [exact wD|gd|gd|reflexivity..]
  | |- Equations.good _ (turn _) => apply good_turn; [exact wD|gd]
  | |- Equations.good _ (pre_ _ _) => apply good_pre; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (post_ _ _) => apply good_post; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (assoc _ _ _) => apply good_assoc; [gd|gd|gd|reflexivity|reflexivity]
  | |- Equations.good _ (one_l _) => refine (fst (fst (good_one_l D _ _))); gd
  | |- Equations.good _ (one_r _) => refine (snd (fst (good_one_l D _ _))); gd
  | |- Equations.goodm _ (cmp _ _) => first [match goal with h : ?A |- ?A => exact h end | apply good_cmp; [gd|gd|reflexivity]]
  | |- Equations.goodm _ (id_ _) => apply good_id; gd
  | |- Equations.good _ (lift_leg _ _ _ _ _ _) => match goal with h : forall b : bool, Equations.good _ (lift_leg ?E ?r ?x ?f ?g b) |- Equations.good _ (lift_leg ?E ?r ?x ?f ?g _) => exact (h _) end
  | |- _ => first [match goal with h : ?A |- ?A => exact h end | match goal with h : Equations.goodm _ ?f |- ok_tm _ _ _ (dom ?f) _ => exact (fst (fst h)) | h : Equations.goodm _ ?f |- ok_tm _ _ _ (cod_ ?f) _ => exact (snd (fst h)) end | match goal with |- ?G => idtac "UNSOLVED" G end] end.

Lemma no_third i : S (S i) < 2 -> False. Proof. intros h. now do 2 apply PeanoNat.Nat.succ_lt_mono in h. Qed.
Ltac two i lt := destruct i as [|[|i]]; [| |exact (False_rect _ (no_third _ lt))].
Ltac small := apply ck_sound; vm_compute; reflexivity.
Lemma oA_ok : goodo D oA. Proof. repeat split; small. Qed.
Lemma maps_ok : goodm i1 * goodm ea * goodm ea' * good ii * good ab * good ba. Proof. repeat split; small. Qed.
Section Point.
Context (e : map_ (K := name)) (ge : goodm e) (e1 : dom e = A_) (e2 : cod_ e = A_) (i : nat) (lt : i < 2).
Lemma over_pt_ok : ok_ (tm (over_pt i e)) (hom (C (pt oA i)) A_).
Proof.
  destruct (Ob_ok D csig (pt oA i) (right eq_refl) (pt_ok D oA oA_ok i lt)) as [q1 _]. destruct e as [a b t]. cbn [dom cod_] in *. subst a b.
  assert (m : goodm (over_pt i (mp A_ A_ t))) by (unfold over_pt; gd). exact (snd m).
Qed.
End Point.
Lemma cancel_ok e e' f f' (ce cf : eq_ (K := name)) i : i < 2 ->
  let ok1 (a a' : map_ (K := name)) (c : eq_ (K := name)) := (goodm a * goodm a' * good c * (dom a = A_) * (cod_ a = A_) * (dom a' = A_) * (cod_ a' = A_) * (eq_ty c = eqv (ob 0 0) (tm (cmp a a')) (unit_ star A_)))%type in
  ok1 e e' ce -> ok1 f f' cf ->
  let k0 := over_pt 0 e in let k1 := over_pt 1 f in let l0 := over_pt 0 e' in let l1 := over_pt 1 f' in
  let c := if Nat.eqb i 0 then cancel k0 k1 l0 l1 e e' ce 0 else cancel k0 k1 l0 l1 f f' cf 1 in
  ok_ (pf c) (eqv (hom (C (pt oA i)) A_) (tm (cmp (k_hat oA oA k0 k1 i) (ki l0 l1 i))) (tm (pr_ csig (pt oA i)))).
Proof.
  intros lt ok1 [[[[[[[g g'] gc] a1] a2] a3] a4] a5] [[[[[[[h h'] hc] b1] b2] b3] b4] b5]. cbv zeta.
  destruct (Ob_ok D csig (pt oA i) (right eq_refl) (pt_ok D oA oA_ok i lt)) as [q1 q2].
  assert (lt0 : 0 < 2) by repeat constructor. assert (lt1 : 1 < 2) by repeat constructor.
  pose proof (over_pt_ok e g a1 a2 0 lt0) as m0. pose proof (over_pt_ok f h b1 b2 1 lt1) as m1.
  destruct e as [ea1 eb1 e], e' as [ea2 eb2 e'], f as [fa1 fb1 f], f' as [fa2 fb2 f'], ce as [cx cy cl cr cp], cf as [dx dy dl dr dp].
  cbn [dom cod_ eq_ty from to lhs rhs] in *. injection a5 as -> -> -> ->. injection b5 as -> -> -> ->. subst.
  destruct (hat_legs D oA A_ (bang_ A_) (bang_ (Two top_)) oA_ok oA_ok _ _ m0 m1 i lt) as [gk lk].
  two i lt; cbn [Nat.eqb].
  - change (mkov A_ (bang_ A_) (oO oA) (bang_ (Two top_))) with oA in *.
    change (mp (C (pt oA 0)) A_ (tm (over_pt 0 (mp A_ A_ e)))) with (over_pt 0 (mp A_ A_ e)) in *. change (mp (C (pt oA 1)) A_ (tm (over_pt 1 (mp A_ A_ f)))) with (over_pt 1 (mp A_ A_ f)) in *.
    assert (z : good (cancel (over_pt 0 (mp A_ A_ e)) (over_pt 1 (mp A_ A_ f)) (over_pt 0 (mp A_ A_ e')) (over_pt 1 (mp A_ A_ f')) (mp A_ A_ e) (mp A_ A_ e') (eqn A_ A_ (tm (cmp (mp A_ A_ e) (mp A_ A_ e'))) (unit_ star A_) cp) 0)).
    { unfold cancel. cbv zeta. gd. }
    exact z.
  - change (mkov A_ (bang_ A_) (oO oA) (bang_ (Two top_))) with oA in *.
    change (mp (C (pt oA 0)) A_ (tm (over_pt 0 (mp A_ A_ e)))) with (over_pt 0 (mp A_ A_ e)) in *. change (mp (C (pt oA 1)) A_ (tm (over_pt 1 (mp A_ A_ f)))) with (over_pt 1 (mp A_ A_ f)) in *.
    assert (z : good (cancel (over_pt 0 (mp A_ A_ e)) (over_pt 1 (mp A_ A_ f)) (over_pt 0 (mp A_ A_ e')) (over_pt 1 (mp A_ A_ f')) (mp A_ A_ f) (mp A_ A_ f') (eqn A_ A_ (tm (cmp (mp A_ A_ f) (mp A_ A_ f'))) (unit_ star A_) dp) 1)).
    { unfold cancel. cbv zeta. gd. }
    exact z.
Qed.
Theorem hA_inverse : good ab_ * good ba_ * goodm hA * goodm hA'.
Proof.
  destruct maps_ok as [[[[[g1 g2] g3] gi] gab] gba].
  assert (lt0 : 0 < 2) by repeat constructor. assert (lt1 : 1 < 2) by repeat constructor.
  assert (r1 : goodm i1 * goodm i1 * good ii * (dom i1 = A_) * (cod_ i1 = A_) * (dom i1 = A_) * (cod_ i1 = A_) * (eq_ty ii = eqv (ob 0 0) (tm (cmp i1 i1)) (unit_ star A_))) by exact (g1, g1, gi, eq_refl, eq_refl, eq_refl, eq_refl, eq_refl).
  assert (r2 : goodm ea * goodm ea' * good ab * (dom ea = A_) * (cod_ ea = A_) * (dom ea' = A_) * (cod_ ea' = A_) * (eq_ty ab = eqv (ob 0 0) (tm (cmp ea ea')) (unit_ star A_))) by exact (g2, g3, gab, eq_refl, eq_refl, eq_refl, eq_refl, eq_refl).
  assert (r3 : goodm ea' * goodm ea * good ba * (dom ea' = A_) * (cod_ ea' = A_) * (dom ea = A_) * (cod_ ea = A_) * (eq_ty ba = eqv (ob 0 0) (tm (cmp ea' ea)) (unit_ star A_))) by exact (g3, g2, gba, eq_refl, eq_refl, eq_refl, eq_refl, eq_refl).
  pose proof (over_pt_ok i1 g1 eq_refl eq_refl 0 lt0) as m0. pose proof (over_pt_ok ea g2 eq_refl eq_refl 1 lt1) as m1. pose proof (over_pt_ok ea' g3 eq_refl eq_refl 1 lt1) as m2.
  pose proof (cancel_ok i1 i1 ea ea' ii ab 0 lt0 r1 r2) as c0. pose proof (cancel_ok i1 i1 ea ea' ii ab 1 lt1 r1 r2) as c1.
  pose proof (cancel_ok i1 i1 ea' ea ii ba 0 lt0 r1 r3) as d0. pose proof (cancel_ok i1 i1 ea' ea ii ba 1 lt1 r1 r3) as d1.
  pose proof (h_inverse_ok D wD oA A_ (bang_ A_) (bang_ (Two top_)) oA_ok oA_ok) as T1.
  split; [split; [split|]|].
  - exact (T1 _ _ _ _ m0 m1 m0 m2 _ _ c0 c1).
  - exact (T1 _ _ _ _ m0 m2 m0 m1 _ _ d0 d1).
  - exact (fst (h_legs D wD oA A_ (bang_ A_) (bang_ (Two top_)) oA_ok oA_ok _ _ m0 m1)).
  - exact (fst (h_legs D wD oA A_ (bang_ A_) (bang_ (Two top_)) oA_ok oA_ok _ _ m0 m2)).
Qed.
Print Assumptions hA_inverse.
