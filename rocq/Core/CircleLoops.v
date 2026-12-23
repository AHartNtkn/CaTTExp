(* ΩS¹ is ℤ, in the kernel's table and in the empty context.

   ΩS¹ is the base change of base : ⊤ → S¹ along itself ([loops]).
     [cong_p_ok]             p ≡ p′ gives i*(p) ≡ i*(p′), by induction on ≡
     [move_p_ok]             w : E ≡ F gives i*(E, p) ≡ i*(F, |w|⁻¹ ; p), by induction on ≡
     [fibre_is_Z]            the fibre of the universal cover at the base point is ℤ (a part of the descent rule)
     [total_same_point]      its total space is ⊤ (Core/CoverTotal.v)
     [loops_of_the_circle]   ℤ ≡ ΩS¹
   The map ℤ → ΩS¹ of this cell takes 0 to the constant loop (Core/CircleZero.v) and the successor to
   composition with the loop of S¹ (Core/CircleSuccessor.v). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Base change along equal maps from equal objects. Pp = [E; S; X; i : X → S; p : E → S] *)
Local Notation plb := (pull n_st).
Definition symO a b c := under [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) [a; b; c].
Definition arO a b c := arrow_of n_cell star a b c.
Definition Pp : Ctx name := ctx_of [star; star; star; ob 2 1; ob 0 1].
Definition pl p := plb (v 0) (v 1) p (v 2) (v 3).
(* p ≡ p′ gives pull p ≡ pull p′, by induction on p ≡ p′ *)
Definition Cq := eqv star (pl (v 4)) (pl (v 5)).
Definition cong_p s p' q := InductionEvery.J n_cell Pp (ob 0 1) (v 4) Cq s (subst_tm (refl_ n_cell star (pl (v 4))) s) p' q.
(* w : E ≡ F gives pull p ≡ pull (|w|⁻¹ ; p), by induction on w *)
Definition back_p b w := comp b (v 0) (arO b (v 0) (symO (v 0) b w)) (v 1) (v 4).
Definition Cp := eqv star (pl (v 4)) (plb (v 5) (v 1) (back_p (v 5) (v 6)) (v 2) (v 3)).
Definition refO := refl_ n_cell star (v 0).
Definition at1 := let e := arO (v 0) (v 0) (symO (v 0) (v 0) refO) in let p := mp (v 0) (v 1) (v 4) in path (turn (one_l p)) [post_ (eqn (v 0) (v 0) (unit_ star (v 0)) e (under [star] (ob 0 0) (unit_ star (v 0)) (arO (v 0) (v 0) (symO (v 0) (v 0) refO)) [v 0])) p].
Definition dp := InductionEvery.J n_cell Pp (ob 0 1) (v 4) Cq (list_sub (Row 0 5)) (refl_ n_cell star (pl (v 4))) (back_p (v 0) refO) (pf at1).
Lemma Pp_ok : ok_ctx name T Pp. Proof. apply closed_sound. vmc. Qed.
Lemma tyck G A : ok_ctx name T (extend G A) -> ok_ty name T G A. Proof. intros w. now inversion w. Qed.
Ltac tyv := apply tyck; apply closed_sound; vmc.
Lemma r0_ok : ok_tm name T Pp (refl_ n_cell star (pl (v 4))) (subst_ty (at_refl n_cell Pp (ob 0 1) (v 4) Cq) (list_sub (Row 0 5))).
Proof. apply ctm_sound. vmc. Qed.
Lemma dp_ok : ok_tm name T Pp dp (at_refl n_cell Pp star (v 0) Cp).
Proof.
  assert (s : ok_sub name T Pp (list_sub (Row 0 5)) Pp) by (apply (args_sound Pp Pp [] (Row 0 5)); [vmc|discriminate]).
  assert (d1 : ok_tm name T Pp (back_p (v 0) refO) (subst_ty (ob 0 1) (list_sub (Row 0 5)))) by (apply ctm_sound; vmc).
  assert (d2 : ok_tm name T Pp (pf at1) (eqv (subst_ty (ob 0 1) (list_sub (Row 0 5))) (subst_tm (v 4) (list_sub (Row 0 5))) (back_p (v 0) refO))) by (apply ctm_sound; vmc).
  refine (ok_as _ _ _ _ (ind_rule Pp (ob 0 1) (v 4) Cq Pp_ok _ _ eq_refl _ eq_refl eq_refl Pp _ _ _ _ s r0_ok d1 d2) _); [tyv|apply ctm_sound; vmc|tyv|vmc].
Qed.
Lemma Cp_ty : ok_ty name T (motive_ctx Pp star (v 0)) Cp. Proof. tyv. Qed.
Section Along.
Context (G : Ctx name).
Theorem cong_p_ok E S X i p p' q : ok_sub name T G (list_sub [E; S; X; i; p]) Pp -> ok_tm name T G p' (hom E S) -> ok_tm name T G q (eqv (hom E S) p p') ->
  ok_tm name T G (cong_p (list_sub [E; S; X; i; p]) p' q) (eqv star (plb E S p X i) (plb E S p' X i)).
Proof.
  intros s dp' dq. unfold cong_p. refine (ind_rule Pp (ob 0 1) (v 4) Cq Pp_ok _ _ eq_refl _ eq_refl eq_refl G _ _ _ _ s _ dp' dq); [tyv|apply ctm_sound; vmc|tyv|].
  assert (d : ok_tm name T Pp (refl_ n_cell star (pl (v 4))) (at_refl n_cell Pp (ob 0 1) (v 4) Cq)) by (apply ctm_sound; vmc). exact (Kernel.kernel_subst _ _ Pp G _ _ _ Pp_ok s d).
Qed.
Definition move_p s F w := InductionEvery.J n_cell Pp star (v 0) Cp s (subst_tm dp s) F w.
Theorem move_p_ok E S X i p F w : ok_sub name T G (list_sub [E; S; X; i; p]) Pp -> ok_tm name T G F star -> ok_tm name T G w (eqv star E F) ->
  ok_tm name T G (move_p (list_sub [E; S; X; i; p]) F w) (eqv star (plb E S p X i) (plb F S (comp F E (arO F E (symO E F w)) S p) X i)).
Proof.
  intros s dF dw. unfold move_p. refine (ind_rule Pp star (v 0) Cp Pp_ok _ _ eq_refl Cp_ty eq_refl eq_refl G _ _ _ _ s (Kernel.kernel_subst _ _ Pp G _ _ _ Pp_ok s dp_ok) dF dw); [tyv|apply ctm_sound; vmc].
Qed.
End Along.
(* 2. The arrow of w⁻¹, for w : E ≡ F over f with f ; g ≡ 1: |w⁻¹| ; p ≡ b if g ; p ≡ b *)
Definition Lw : Ctx name := ctx_of [star; star; star; eqv star (v 0) (v 1); ob 0 1; eqv (ob 0 1) (arO (v 0) (v 1) (v 3)) (v 4); ob 1 0; eqv (ob 0 0) (comp (v 0) (v 1) (v 4) (v 0) (v 6)) (unit_ star (v 0)); ob 0 2; ob 1 2; eqv (ob 1 2) (comp (v 1) (v 0) (v 6) (v 2) (v 8)) (v 9)].
Definition bw := arO (v 1) (v 0) (symO (v 0) (v 1) (v 3)).
Definition bwt := under [star; star; eqv star (v 0) (v 1)] (ob 1 1) (comp (v 1) (v 0) (arO (v 1) (v 0) (symO (v 0) (v 1) (v 2))) (v 1) (arO (v 0) (v 1) (v 2))) (unit_ star (v 1)) [v 0; v 1; v 3].
Definition bwq := let s := mp (v 1) (v 0) bw in let t := mp (v 0) (v 1) (arO (v 0) (v 1) (v 3)) in let f := mpv 0 1 4 in let g := mpv 1 0 6 in let p := mpv 0 2 8 in let i := unit_ star (v 0) in
  path (turn (post_ (path (assoc s f g) [pre_ s (eqn (v 0) (v 0) (tm (cmp f g)) i (v 7)); one_r s]) p)) [post_ (post_ (turn (pre_ s (eqn (v 0) (v 1) (tm t) (v 4) (v 5)))) g) p; post_ (post_ (eqn (v 1) (v 1) (tm (cmp s t)) (unit_ star (v 1)) bwt) g) p; post_ (one_l g) p; eqn (v 1) (v 2) (tm (cmp g p)) (v 9) (v 10)].
Lemma Lw_ok : ok_ctx name T Lw. Proof. apply closed_sound. vmc. Qed.
Lemma bwq_ok : ok_tm name T Lw (pf bwq) (eqv (ob 1 2) (comp (v 1) (v 0) bw (v 2) (v 8)) (v 9)). Proof. apply ctm_sound. vmc. Qed.
(* 3. The parts of the family at ℤ *)
Definition zfa t := subst_tm (subst_tm t glue_args) Z_auto.
Definition piE := zfa (g_map (G t_eqv)). Definition base_ := in_l n_st two point point (to_point two) (to_point two).
Definition same_t (a b : Tm name) := eqb_tm name Kernel.bare_same a b.
Lemma same_t_eq a b : same_t a b = true -> a = b. Proof. exact (proj1 (proj2 (eqb_sound name Kernel.bare_same (same_name_sound name T))) a b). Qed.
Definition loops := pull n_st top_ CircleExamples.S1 base_ top_ base_.
Definition fibE := pull n_st zE_ CircleExamples.S1 piE top_ base_.
Theorem fibre_is_Z : ok_tm name T empty (Z_family 6) (eqv star Z_ fibE).
Proof.
  destruct (glued_type n_st n_cell n_desc t_eqv 6) as [A|] eqn:e; [|discriminate e]. refine (ok_as _ _ _ _ (universal_cover 6 A e) _). injection e as <-. vmc.
Qed.
(* ι_B ; π ≡ (ℤ → ⊤) ; base: the last argument of the map from the left piece to the restriction *)
Definition last_arg (t : Tm name) := match t with former _ _ (sub_extend _ c) => c | _ => t end.
Definition btG := last_arg (pc_map (g_left (G t_eqv))).
Definition down6 := zfa (v 6).
Definition btGt : Ty name := let g := G t_eqv in let S0 := g_base g in eqv (hom (v 5) S0) (comp (v 5) (g_total g) (match pc_map (g_left g) with former _ _ (sub_extend (sub_extend (sub_extend _ e) _) _) => e | t => t end) S0 (g_map g)) (comp (v 5) (v 1) (v 6) S0 (pc_in (g_left g))).
Definition bt_ := zfa btG.
Lemma bt_ok : ok_tm name T empty bt_ (eqv (hom Z_ CircleExamples.S1) (comp Z_ zE_ (nt cE_ 1) CircleExamples.S1 piE) (comp Z_ top_ down6 CircleExamples.S1 base_)).
Proof.
  assert (g : ok_tm name T (g_ctx (G t_eqv)) btG btGt) by (apply ctm_sound; vmc).
  refine (ok_as _ _ _ _ (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Kernel.kernel_subst _ _ _ D _ _ _ (fst (fst (fst (gluing_ok t_eqv)))) glue_data g)) _). vmc.
Qed.
(* z ; ι_B ; π ≡ base, over [E; ι_B; S; π; q : ℤ → ⊤; b; ι_B ; π ≡ q ; b] *)
Definition Lk : Ctx name := ctx_of [star; hom Z_ (v 0); star; ob 0 2; hom Z_ top_; hom top_ (v 2); eqv (hom Z_ (v 2)) (comp Z_ (v 0) (v 1) (v 2) (v 3)) (comp Z_ top_ (v 4) (v 2) (v 5))].
Definition kpq := let z := ptZ in let i := mp Z_ (v 0) (v 1) in let p := mpv 0 2 3 in let q := mp Z_ top_ (v 4) in let b := mp top_ (v 2) (v 5) in let l := tm (cmp z q) in
  path (assoc z i p) [pre_ z (eqn Z_ (v 2) (tm (cmp i p)) (tm (cmp q b)) (v 6)); turn (assoc z q b); post_ (eqn top_ top_ l (unit_ star top_) (top_cc top_ l (unit_ star top_))) b; one_l b].
Definition kpt := eqv (hom top_ (v 2)) (comp top_ (v 0) (tm (cmp ptZ (mp Z_ (v 0) (v 1)))) (v 2) (v 3)) (v 5).
Lemma Lk_ok : ok_ctx name T Lk. Proof. apply closed_sound. vmc. Qed.
Lemma kpq_ok : ok_tm name T Lk (pf kpq) kpt. Proof. apply ctm_sound. vmc. Qed.
(* 4. The total space is a point, as a cell E ≡ ⊤; its fibre over the base point is ΩS¹ *)
Lemma nil_ok : ok_ctx name T empty. Proof. constructor. Qed.
Definition zpT := tm zpt_.
Lemma tE_ok : ok_tm name T empty zE_ star. Proof. exact (at_ 15 star star eq_refl eq_refl). Qed.
Lemma tp_ok : ok_tm name T empty top_ star. Proof. apply ctm_sound. vmc. Qed.
Lemma o1 (t : Tm name) A E0 : ok_ctx name T (ctx_of [star]) -> ctm (ctx_of [star]) t A = true -> ok_tm name T empty E0 star -> ok_tm name T empty (sub_ t [E0]) (subst_ty A (list_sub [E0])).
Proof. intros w c d. apply ctm_sound in c. refine (puts _ _ _ _ _ _ w _ c eq_refl). apply (args_known empty (ctx_of [star]) [0]); [reflexivity|]. repeat split. exact d. Qed.
Lemma s1_ok : ok_ctx name T (ctx_of [star]). Proof. apply closed_sound. vmc. Qed.
Lemma bE_ok : ok_tm name T empty (bang_ zE_) (hom zE_ top_). Proof. exact (o1 (bang_ (v 0)) (hom (v 0) top_) zE_ s1_ok eq_refl tE_ok). Qed.
Lemma zp_ok : ok_tm name T empty zpT (hom top_ zE_). Proof. exact (at_ 19 (hom top_ zE_) (hom top_ zE) eq_refl eq_refl). Qed.
Definition zb1 := top_cc top_ (tm (cmp (mp top_ zE_ zpT) (mp zE_ top_ (bang_ zE_)))) (unit_ star top_).
Definition s2 : Ctx name := ctx_of [star; hom top_ (v 0)].
Definition zb1v := top_cc top_ (tm (cmp (mp top_ (v 0) (v 1)) (mp (v 0) top_ (bang_ (v 0))))) (unit_ star top_).
Lemma s2_ok : ok_ctx name T s2. Proof. apply closed_sound. vmc. Qed.
Lemma zb1_ok : ok_tm name T empty zb1 (eqv (hom top_ top_) (comp top_ zE_ zpT top_ (bang_ zE_)) (unit_ star top_)).
Proof.
  assert (d : ok_tm name T s2 zb1v (eqv (hom top_ top_) (comp top_ (v 0) (v 1) top_ (bang_ (v 0))) (unit_ star top_))) by (apply ctm_sound; vmc).
  assert (s : ok_sub name T empty (list_sub [zE_; zpT]) s2) by (apply (args_known empty s2 [0; 1]); [reflexivity|repeat split; [exact tE_ok|exact zp_ok]]).
  exact (puts _ _ _ _ _ _ s2_ok s d eq_refl).
Qed.
Definition toP := inverse_of n_cell zE_ top_ (bang_ zE_) zpT zb1 (sub_ (pf fin) Fl).
Definition toPa := inverse_arrow n_cell zE_ top_ (bang_ zE_) zpT zb1 (sub_ (pf fin) Fl).
Theorem total_same_point : ok_tm name T empty toP (eqv star zE_ top_) * ok_tm name T empty toPa (eqv (hom zE_ top_) (arO zE_ top_ toP) (bang_ zE_)).
Proof. exact (inverse_ok empty _ _ _ _ _ _ tE_ok tp_ok bE_ok zp_ok zb1_ok total_is_point). Qed.
Lemma sS_ok : ok_tm name T empty CircleExamples.S1 star * ok_tm name T empty base_ (hom top_ CircleExamples.S1). Proof. split; apply ctm_sound; vmc. Qed.
Lemma dn_ok : ok_tm name T empty down6 (hom Z_ top_). Proof. apply ctm_sound. vmc. Qed.
Lemma pi_ok : ok_tm name T empty piE (hom zE_ CircleExamples.S1).
Proof. refine (ok_as _ _ _ _ (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Kernel.kernel_subst _ _ _ D _ _ _ (fst (fst (fst (gluing_ok t_eqv)))) glue_data (snd (gluing_ok t_eqv)))) _). vmc. Qed.
Definition kpZ := sub_ (pf kpq) [zE_; nt cE_ 1; CircleExamples.S1; piE; down6; base_; bt_].
Lemma kpZ_ok : ok_tm name T empty kpZ (eqv (hom top_ CircleExamples.S1) (comp top_ zE_ zpT CircleExamples.S1 piE) base_).
Proof.
  assert (s : ok_sub name T empty (list_sub [zE_; nt cE_ 1; CircleExamples.S1; piE; down6; base_; bt_]) Lk).
  { apply (args_known empty Lk [0; 1; 2; 3; 4; 5; 6]); [reflexivity|]. repeat split; [exact tE_ok|exact (at_ 16 (hom Z_ zE_) (ob 0 15) eq_refl ltac:(vm_compute; reflexivity))|exact (fst sS_ok)|exact pi_ok|exact dn_ok|exact (snd sS_ok)|exact bt_ok]. }
  exact (puts _ _ _ _ _ _ Lk_ok s kpq_ok eq_refl).
Qed.
Definition Lwa := [zE_; top_; CircleExamples.S1; toP; bang_ zE_; toPa; zpT; sub_ (pf fin) Fl; piE; base_; kpZ].
Definition kbZ := sub_ (pf bwq) Lwa.
Definition mvp := comp top_ zE_ (arO top_ zE_ (symO zE_ top_ toP)) CircleExamples.S1 piE.
Lemma kbZ_ok : ok_tm name T empty kbZ (eqv (hom top_ CircleExamples.S1) mvp base_).
Proof.
  assert (s : ok_sub name T empty (list_sub Lwa) Lw).
  { apply (args_known empty Lw [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10]); [reflexivity|]. repeat split; [exact tE_ok|exact tp_ok|exact (fst sS_ok)|exact (fst total_same_point)|exact bE_ok|exact (snd total_same_point)|exact zp_ok|exact total_is_point|exact pi_ok|exact (snd sS_ok)|exact kpZ_ok]. }
  exact (puts _ _ _ _ _ _ Lw_ok s bwq_ok eq_refl).
Qed.
Definition step2 := move_p (list_sub [zE_; CircleExamples.S1; top_; base_; piE]) top_ toP.
Definition step3 := cong_p (list_sub [top_; CircleExamples.S1; top_; base_; mvp]) base_ kbZ.
Lemma mv_ok : ok_tm name T empty mvp (hom top_ CircleExamples.S1). Proof. pose proof (typed_type name T _ _ _ nil_ok kbZ_ok) as h. now inversion h. Qed.
Lemma Pp_at E p : ok_tm name T empty E star -> ok_tm name T empty p (hom E CircleExamples.S1) -> ok_sub name T empty (list_sub [E; CircleExamples.S1; top_; base_; p]) Pp.
Proof. intros a b. apply (args_known empty Pp [0; 1; 2; 3; 4]); [reflexivity|]. repeat split; [exact a|exact (fst sS_ok)|exact tp_ok|exact (snd sS_ok)|exact b]. Qed.
Definition Tr : Ctx name := ctx_of [star; star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); eqv star (v 2) (v 3)].
Definition tr3 := under [star; star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); eqv star (v 2) (v 3)] star (v 0) (v 3) (Row 0 7).
Lemma Tr_ok : ok_ctx name T Tr * ok_tm name T Tr tr3 (eqv star (v 0) (v 3)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition mid_ := pull n_st top_ CircleExamples.S1 mvp top_ base_.
Definition loops_cell := sub_ tr3 [Z_; fibE; mid_; loops; Z_family 6; step2; step3].
(* ℤ ≡ ΩS¹ *)
Theorem loops_of_the_circle : ok_tm name T empty loops_cell (eqv star Z_ loops).
Proof.
  pose proof (move_p_ok empty _ _ _ _ _ _ _ (Pp_at _ _ tE_ok pi_ok) tp_ok (fst total_same_point)) as d2.
  pose proof (cong_p_ok empty _ _ _ _ _ _ _ (Pp_at _ _ tp_ok mv_ok) (snd sS_ok) kbZ_ok) as d3. pose proof fibre_is_Z as d1.
  pose proof (typed_type name T _ _ _ nil_ok d1) as h1. pose proof (typed_type name T _ _ _ nil_ok d2) as h2. pose proof (typed_type name T _ _ _ nil_ok d3) as h3.
  assert (s : ok_sub name T empty (list_sub [Z_; fibE; mid_; loops; Z_family 6; step2; step3]) Tr).
  { apply (args_known empty Tr [0; 1; 2; 3; 4; 5; 6]); [reflexivity|]. repeat split; [now inversion h1|now inversion h1|now inversion h2|now inversion h3|exact d1|exact d2|exact d3]. }
  exact (puts _ _ _ _ _ _ (fst Tr_ok) s (snd Tr_ok) eq_refl).
Qed.
Print Assumptions loops_of_the_circle.
