(* The successor of ℤ goes to the loop of S¹.

     [the_loop]              base ≡ base in S¹ = ⊤ ⊔_{⊤ ⊔ ⊤} ⊤: the cell of S¹ at the second point, then
                             the one at the first point backwards
     [go_round]              composition with it, as a map ΩS¹ → ΩS¹
     [successor_goes_round]  suc ; g ≡ g ; go_round, for g : ℤ → ΩS¹ the map of the cell of
                             Core/CircleLoops.v. In the empty context *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow Core.CircleMap Core.PullLiftLoops Core.PointValues Core.LoopOverCover Core.GluedCellOver Core.CoverOverLoop.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* composition with a cell L : i ≡ i of S¹, as a map of the pullback ⊤ ×_{S¹} ⊤ *)
Definition Lxl := [v 15; v 27; top_; v 34; v 36; top_; v 34; v 45; v 46; v 0; v 16; v 32; v 42].
Definition round_by S_ b L := sub_ Lam [top_; S_; b; top_; b; v 0; v 0; v 0; v 0; b; L].
Definition PO' := plb top_ ooS (v 34) top_ (v 34).
Lemma suc_ON : ok_tm name T ON (sub_ gsuc LKa) (eqv (hom (v 0) PO') (comp (v 0) (v 0) (v 1) PO' (sub_ lxs Lxl)) (comp (v 0) PO' (sub_ lxs Lxl) PO' (round_by ooS (v 34) (pf oL)))).
Proof. refine (ok_as _ _ _ _ (puts _ _ _ _ _ _ (fst suc_then_lift) LKa_ok (snd suc_then_lift) eq_refl) _). vmc. Qed.
Definition LX0 := ctx_of LX.
Lemma lxs_scope : tm_in 13 lxs = true. Proof. vmc. Qed.
Lemma Lam_scope : tm_in 11 Lam = true. Proof. vmc. Qed.
Lemma lxs_at : sub_ (sub_ lxs Lxl) ONz = gLift.
Proof.
  unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by exact lxs_scope. unfold gLift, sub_. apply (f_equal (subst_tm lxs)).
  assert (e : compose (list_sub Lxl) (list_sub ONz) = list_sub [ntt Qa 15; zfa oS; top_; zfa (tm oiB); zfa (g_map gg); top_; zfa (tm oiB); wT; kap_; ntt Qa 0; ntt Qa 16; zfa (v 6); zfa btG]) by reflexivity.
  rewrite e, hS, hb, hp. reflexivity.
Qed.
Lemma PO_at : sub_ PO' ONz = loops.
Proof. assert (e : sub_ PO' ONz = plb top_ (zfa oS) (zfa (tm oiB)) top_ (zfa (tm oiB))) by reflexivity. rewrite e, hS, hb. reflexivity. Qed.
Definition oloop := sub_ (pf oL) ONz.
Lemma round_at : sub_ (round_by ooS (v 34) (pf oL)) ONz = sub_ Lam [top_; Sc; base_; top_; base_; Z_; Z_; Z_; Z_; base_; oloop].
Proof.
  unfold sub_ at 1. unfold round_by at 1. unfold sub_ at 1. rewrite (proj1 (proj2 Syntax.assoc)) by exact Lam_scope. unfold sub_. apply (f_equal (subst_tm Lam)).
  assert (e : compose (list_sub [top_; ooS; v 34; top_; v 34; v 0; v 0; v 0; v 0; v 34; pf oL]) (list_sub ONz) = list_sub [top_; zfa oS; zfa (tm oiB); top_; zfa (tm oiB); Z_; Z_; Z_; Z_; zfa (tm oiB); oloop]) by reflexivity.
  rewrite e, hS, hb. reflexivity.
Qed.
(* the loop. 0 S, 1 A, 2 j : A → ⊤, 3 4 two points of A, 5 b, 6 b′, 7 χ : j ; b ≡ j ; b′. The strand at the point i is b ≡ a_i ; j ; b ≡ a_i ; j ; b′ ≡ b′ *)
Definition strand (S_ A a j b b' chi : Tm name) : eq_ (K := name) := let J := mp A top_ j in let P := mp top_ A a in let B := mp top_ S_ b in let B' := mp top_ S_ b' in
  let t := eqn top_ top_ (tm (cmp P J)) (unit_ star top_) (top_cc top_ (tm (cmp P J)) (unit_ star top_)) in let to_ B := path (turn (one_l B)) [post_ (turn t) B; assoc P J B] in
  path (to_ B) [pre_ P (eqn A S_ (tm (cmp J B)) (tm (cmp J B')) chi); turn (to_ B')].
Definition loop_of (S_ A a0 a1 j b b' chi : Tm name) : eq_ (K := name) := path (strand S_ A a1 j b b' chi) [turn (strand S_ A a0 j b b' chi)].
Definition loopV := pf (loop_of (v 0) (v 1) (v 3) (v 4) (v 2) (v 5) (v 6) (v 7)).
Lemma loop_ON : pf oL = sub_ loopV [v 27; v 26; v 28; v 29; v 30; v 34; v 35; v 41]. Proof. apply same_t_eq. vmc. Qed.
Lemma loopV_scope : tm_in 8 loopV = true. Proof. vmc. Qed.
Lemma loop_args x0 x1 x2 x3 x4 x5 x6 x7 : sub_ loopV [x0; x1; x2; x3; x4; x5; x6; x7] = pf (loop_of x0 x1 x3 x4 x2 x5 x6 x7). Proof. vm_compute. reflexivity. Qed.
Definition S1_cell := glue n_st two top_ top_ (to_point two) (to_point two).
Definition base'_ := in_r n_st two top_ top_ (to_point two) (to_point two).
Definition point_of i := at_head n_st s_gen true 1 (2 + i) (sig_ix two_sig) (subs [point]).
Lemma points : (az (Dio 0) = point_of 0) * (az (Dio 1) = point_of 1). Proof. split; vm_compute; reflexivity. Qed.
Definition the_loop := loop_of Sc two (point_of 0) (point_of 1) (to_point two) base_ base'_ S1_cell.
Lemma ho : (zfa (v 3) = to_point two) * (zfa (tm oiC) = base'_) * (zfa (pf ochi) = S1_cell) * (zfa (v 0) = two). Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma loop_at : oloop = pf the_loop.
Proof.
  unfold oloop. rewrite loop_ON. unfold sub_ at 1 2. rewrite (proj1 (proj2 Syntax.assoc)) by exact loopV_scope.
  assert (e : compose (list_sub [v 27; v 26; v 28; v 29; v 30; v 34; v 35; v 41]) (list_sub ONz) = list_sub [zfa oS; zfa (v 0); zfa (v 3); az (Dio 0); az (Dio 1); zfa (tm oiB); zfa (tm oiC); zfa (pf ochi)]) by reflexivity.
  destruct ho as [[[h1 h3] h4] h5]. rewrite e, (fst points), (snd points), hS, hb, h1, h3, h4, h5. exact (loop_args _ _ _ _ _ _ _ _).
Qed.
Definition go_round := sub_ Lam [top_; Sc; base_; top_; base_; Z_; Z_; Z_; Z_; base_; pf the_loop].
(* s ; g ≡ g ; Λ from g ≡ g′ and s ; g′ ≡ g′ ; Λ *)
Definition Cg : Ctx name := ctx_of [star; star; ob 0 0; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 1; eqv (ob 0 1) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) (comp (v 0) (v 1) (v 4) (v 1) (v 6))].
Definition cg_ : eq_ (K := name) := let q := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in path (pre_ (mpv 0 0 2) q) [eqn (v 0) (v 1) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) (comp (v 0) (v 1) (v 4) (v 1) (v 6)) (v 7); turn (post_ q (mpv 1 1 6))].
Lemma Cg_ok : ok_ctx name T Cg * ok_tm name T Cg (pf cg_) (eqv (ob 0 1) (comp (v 0) (v 0) (v 2) (v 1) (v 3)) (comp (v 0) (v 1) (v 3) (v 1) (v 6))). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition Cl : Ctx name := ctx_of [star; star; ob 0 1; star; ob 3 1; ob 3 1; eqv (ob 3 1) (v 4) (v 5)].
Lemma Cl_ok : ok_ctx name T Cl * ok_tm name T Cl (sub_ Lam [v 0; v 1; v 2; v 3; v 4; v 0; v 0; v 0; v 0; v 5; v 6]) (hom (plb (v 0) (v 1) (v 2) (v 3) (v 4)) (plb (v 0) (v 1) (v 2) (v 3) (v 5))).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem the_loop_ok : ok_tm name T empty (pf the_loop) (eqv (hom top_ Sc) base_ base_). Proof. apply ctm_sound. vmc. Qed.
Theorem go_round_ok : ok_tm name T empty go_round (hom loops loops).
Proof.
  assert (w : ok_sub name T empty (list_sub [top_; Sc; base_; top_; base_; base_; pf the_loop]) Cl) by (apply (args_sound empty Cl [] [top_; Sc; base_; top_; base_; base_; pf the_loop]); [vmc|discriminate]).
  refine (eq_rect _ (fun t => ok_tm name T empty t (hom loops loops)) (puts _ _ _ _ _ _ (fst Cl_ok) w (snd Cl_ok) eq_refl) _ _).
  unfold sub_ at 1 2. rewrite (proj1 (proj2 Syntax.assoc)) by exact Lam_scope. vm_compute. reflexivity.
Qed.
Definition lift_suc := sub_ (sub_ gsuc LKa) ONz.
Lemma suc_of_lift : ok_tm name T empty lift_suc (eqv (hom Z_ loops) (comp Z_ Z_ (tm suc) loops gLift) (comp Z_ loops gLift loops go_round)).
Proof.
  pose proof (puts _ _ _ _ _ _ ON_ok cover_args suc_ON eq_refl) as d. refine (eq_rect _ (fun A => ok_tm name T empty lift_suc A) d _ _).
  assert (e : subst_ty (eqv (hom (v 0) PO') (comp (v 0) (v 0) (v 1) PO' (sub_ lxs Lxl)) (comp (v 0) PO' (sub_ lxs Lxl) PO' (round_by ooS (v 34) (pf oL)))) (list_sub ONz)
    = eqv (hom Z_ (sub_ PO' ONz)) (comp Z_ Z_ (tm suc) (sub_ PO' ONz) (sub_ (sub_ lxs Lxl) ONz)) (comp Z_ (sub_ PO' ONz) (sub_ (sub_ lxs Lxl) ONz) (sub_ PO' ONz) (sub_ (round_by ooS (v 34) (pf oL)) ONz))) by reflexivity.
  rewrite e, PO_at, lxs_at, round_at, loop_at. reflexivity.
Qed.
Lemma join_suc Z O s g g' L q r : ok_tm name T empty Z star -> ok_tm name T empty O star -> ok_tm name T empty s (hom Z Z) -> ok_tm name T empty L (hom O O) -> ok_tm name T empty q (eqv (hom Z O) g g') ->
  ok_tm name T empty r (eqv (hom Z O) (comp Z Z s O g') (comp Z O g' O L)) -> ok_tm name T empty (sub_ (pf cg_) [Z; O; s; g; g'; q; L; r]) (eqv (hom Z O) (comp Z Z s O g) (comp Z O g O L)).
Proof.
  intros dZ dO ds dL dq dr. destruct (eqv_ends _ _ _ _ dq) as [g1 g2]. refine (puts _ _ _ _ _ _ (fst Cg_ok) _ (snd Cg_ok) eq_refl).
  apply (args_known empty Cg [0; 1; 2; 3; 4; 5; 6; 7]); [reflexivity|]. cbn [known]. repeat split; assumption.
Qed.
Lemma suc_ok : ok_tm name T empty (tm suc) (hom Z_ Z_). Proof. apply ctm_sound. vmc. Qed.
Definition gen_suc := sub_ (pf cg_) [Z_; loops; tm suc; gmap; gLift; gmap_cell; go_round; lift_suc].
Theorem successor_goes_round : ok_tm name T empty gen_suc (eqv (hom Z_ loops) (comp Z_ Z_ (tm suc) loops gmap) (comp Z_ loops gmap loops go_round)).
Proof. exact (join_suc _ _ _ _ _ _ _ _ zz_ok (snd obs_ok) suc_ok go_round_ok gmap_is suc_of_lift). Qed.
Print Assumptions successor_goes_round.
