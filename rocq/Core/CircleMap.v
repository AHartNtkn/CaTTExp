(* The map ℤ → ΩS¹ of the cell ℤ ≡ ΩS¹ of Core/CircleLoops.v.

     [gmap]     the arrow of that cell
     [gmap_is]  it is the lift [ι ; t, !, c] into ΩS¹ = ⊤ ×_{S¹} ⊤, for ι : ℤ → E the inclusion of the
                fibre in the universal cover, t : E → ⊤ and c made from t ; base ≡ π and from the cell of ι
   So the map can be calculated with: Core/CircleSuccessor.v and Core/CircleZero.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation plb := (pull n_st).
(* The map g : ℤ → ΩS¹ of the cell of Core/CircleLoops.v, as a lift *)
Definition Sc := CircleExamples.S1.
Definition gmap := arO Z_ loops loops_cell.
Definition wT := arO zE_ top_ toP.
Definition kap_ := sub_ (kq (v 7) (v 8)) [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ].
Definition c1 := Z_family 6.
Definition c23 := sub_ moved_cell [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ].
Lemma P5a_ok : ok_sub name T empty (list_sub [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ]) P5b.
Proof. apply (args_known empty P5b [0; 1; 2; 3; 4; 5; 6; 7; 8]); [reflexivity|]. repeat split; [exact tE_ok|exact (fst sS_ok)|exact tp_ok|exact (snd sS_ok)|exact pi_ok|exact tp_ok|exact (fst total_same_point)|exact (snd sS_ok)|exact kbZ_ok]. Qed.
Definition Mloop := sub_ moved_map [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ].
Lemma c23_ok : ok_tm name T empty (sub_ bca [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ]) (eqv (hom fibE loops) (arO fibE loops c23) Mloop).
Proof. exact (puts _ _ _ _ _ _ P5b_ok P5a_ok base_change_arrow eq_refl). Qed.
(* |c₁| is the map from the left piece to the restriction, which is a lift *)
Definition psE_ := [zE_; Sc; piE; top_; base_]. Definition lE := lft 5 PS psE_ [Z_; nt cE_ 1; down6; bt_].
Definition gg := G t_eqv.
Definition inG := match pc_map (g_left gg) with former _ _ (sub_extend (sub_extend (sub_extend _ e) _) _) => e | t => t end.
Definition lG := lft 5 PS [g_total gg; g_base gg; g_map gg; v 1; pc_in (g_left gg)] [v 5; inG; v 6; btG].
Lemma lG_as : pc_map (g_left gg) = lG. Proof. vm_compute. reflexivity. Qed.
Lemma lft_at a b c d e f g h i s : subst_tm (lft 5 PS [a; b; c; d; e] [f; g; h; i]) s = lft 5 PS [subst_tm a s; subst_tm b s; subst_tm c s; subst_tm d s; subst_tm e s] [subst_tm f s; subst_tm g s; subst_tm h s; subst_tm i s].
Proof. reflexivity. Qed.
Definition t7 : Ty name := eqv (hom (v 5) (restrict n_st gg (g_left gg))) (arO (v 5) (restrict n_st gg (g_left gg)) (symbol n_st n_cell n_desc t_eqv 6)) lG.
Lemma t7_ok : ok_tm name T (g_ctx gg) (symbol n_st n_cell n_desc t_eqv 7) t7.
Proof. apply ctm_sound. vmc. Qed.
Lemma zfa_vals : (zfa (v 5) = Z_) * (zfa (g_total gg) = zE_) * (zfa (g_base gg) = Sc) * (zfa (v 1) = top_) * (zfa (pc_in (g_left gg)) = base_) * (zfa inG = nt cE_ 1) * (zfa (symbol n_st n_cell n_desc t_eqv 6) = c1) * (zfa (symbol n_st n_cell n_desc t_eqv 7) = Z_family 7).
Proof. repeat split; apply same_t_eq; vm_cast_no_check (eq_refl true). Qed.
Lemma t7_at (a R f : Tm name) : zfa a = Z_ -> zfa R = fibE -> zfa f = c1 -> forall l l', zfa l = l' -> subst_ty (subst_ty (eqv (hom a R) (arO a R f) l) glue_args) Z_auto = eqv (hom Z_ fibE) (arO Z_ fibE c1) l'.
Proof. intros <- <- <- l l' <-. reflexivity. Qed.
Lemma c1_ok : ok_tm name T empty (Z_family 7) (eqv (hom Z_ fibE) (arO Z_ fibE c1) lE).
Proof.
  pose proof (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (Kernel.kernel_subst _ _ _ D _ _ _ (fst (fst (fst (gluing_ok t_eqv)))) glue_data t7_ok)) as d.
  destruct zfa_vals as [[[[[[[h0 h1] h2] h3] h4] h5] h6] h7].
  assert (r : zfa (restrict n_st gg (g_left gg)) = fibE).
  { change (pull n_st (zfa (g_total gg)) (zfa (g_base gg)) (zfa (g_map gg)) (zfa (v 1)) (zfa (pc_in (g_left gg))) = fibE). rewrite h1, h2, h3, h4. reflexivity. }
  assert (l : zfa lG = lE).
  { unfold zfa, lG. rewrite !lft_at. change (lft 5 PS [zfa (g_total gg); zfa (g_base gg); piE; zfa (v 1); zfa (pc_in (g_left gg))] [zfa (v 5); zfa inG; down6; bt_] = lE). now rewrite h0, h1, h2, h3, h4, h5. }
  unfold t7 in d. rewrite (t7_at _ _ _ h0 r h6 _ _ l) in d. change (subst_tm (subst_tm (symbol n_st n_cell n_desc t_eqv 7) glue_args) Z_auto) with (zfa (symbol n_st n_cell n_desc t_eqv 7)) in d. now rewrite h7 in d.
Qed.
(* so g is [ι_B ; |E ≡ ⊤|, ℤ → ⊤, γ] *)
Definition LXa := [zE_; Sc; top_; base_; piE; top_; base_; wT; kap_; Z_; nt cE_ 1; down6; bt_].
Definition gLift := sub_ lxs LXa. Definition gCell := sub_ (pf xcs) LXa.
Lemma iB_ok : ok_tm name T empty (nt cE_ 1) (hom Z_ zE_). Proof. exact (at_ 16 (hom Z_ zE_) (ob 0 15) eq_refl ltac:(vm_compute; reflexivity)). Qed.
Lemma wT_ok : ok_tm name T empty wT (hom zE_ top_). Proof. pose proof (typed_type name T _ _ _ nil_ok (snd total_same_point)) as h. now inversion h. Qed.
Lemma kap_ok : ok_tm name T empty kap_ (eqv (hom zE_ Sc) (comp zE_ top_ wT Sc base_) piE).
Proof.
  assert (d : ok_tm name T P5b (kq (v 7) (v 8)) (eqv (ob 0 1) (comp (v 0) (v 5) t3 (v 1) (v 7)) (v 4))) by (apply ctm_sound; vmc). exact (puts _ _ _ _ _ _ P5b_ok P5a_ok d eq_refl).
Qed.
Lemma LXt a b c d e f g h i j k l m : let L := [a; b; c; d; e; f; g; h; i; j; k; l; m] in
  (typ (ctx_of LX) 3 L = hom c b) * (typ (ctx_of LX) 4 L = hom a b) * (typ (ctx_of LX) 6 L = hom f b) * (typ (ctx_of LX) 7 L = hom a f) * (typ (ctx_of LX) 8 L = eqv (hom a b) (comp a f h b g) e) *
  (typ (ctx_of LX) 10 L = hom j a) * (typ (ctx_of LX) 11 L = hom j c) * (typ (ctx_of LX) 12 L = eqv (hom j b) (comp j a k b e) (comp j c l b d)).
Proof. vm_compute. repeat split. Qed.
Lemma zz_ok : ok_tm name T empty Z_ star. Proof. exact (at_ 0 star star eq_refl eq_refl). Qed.
Lemma LX_from a b c d e f g h i j k l m : ok_tm name T empty a star -> ok_tm name T empty b star -> ok_tm name T empty c star -> ok_tm name T empty d (hom c b) -> ok_tm name T empty e (hom a b) -> ok_tm name T empty f star ->
  ok_tm name T empty g (hom f b) -> ok_tm name T empty h (hom a f) -> ok_tm name T empty i (eqv (hom a b) (comp a f h b g) e) -> ok_tm name T empty j star -> ok_tm name T empty k (hom j a) -> ok_tm name T empty l (hom j c) ->
  ok_tm name T empty m (eqv (hom j b) (comp j a k b e) (comp j c l b d)) -> ok_sub name T empty (list_sub [a; b; c; d; e; f; g; h; i; j; k; l; m]) (ctx_of LX).
Proof.
  intros. destruct (LXt a b c d e f g h i j k l m) as [[[[[[[e3 e4] e6] e7] e8] e10] e11] e12].
  apply (args_known empty (ctx_of LX) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12]); [reflexivity|]. cbn [known]. rewrite e3, e4, e6, e7, e8, e10, e11, e12. repeat split; assumption.
Qed.
Lemma LXa_ok : ok_sub name T empty (list_sub LXa) (ctx_of LX).
Proof. exact (LX_from _ _ _ _ _ _ _ _ _ _ _ _ _ tE_ok (fst sS_ok) tp_ok (snd sS_ok) pi_ok tp_ok (snd sS_ok) wT_ok kap_ok zz_ok iB_ok dn_ok bt_ok). Qed.
Definition gfus := sub_ xfuse LXa.
Lemma gfus_ok : ok_tm name T empty gfus (eqv (hom Z_ loops) (comp Z_ fibE lE loops Mloop) gLift).
Proof.
  refine (puts _ _ _ _ _ _ LX_ok LXa_ok lift_then_map _). reflexivity.
Qed.
(* the arrow of a composite of three, the last two joined first *)
Definition Ar3 : Ctx name := ctx_of [star; star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); eqv star (v 2) (v 3)].
Definition ar3 : Tm name := under [star; star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); eqv star (v 2) (v 3)] (ob 0 3) (arO (v 0) (v 3) tr3) (comp (v 0) (v 1) (arO (v 0) (v 1) (v 4)) (v 3) (arO (v 1) (v 3) (tr (v 1) (v 2) (v 3) (v 5) (v 6)))) (Row 0 7).
Lemma ar3_ok : ok_tm name T Tr ar3 (eqv (ob 0 3) (arO (v 0) (v 3) tr3) (comp (v 0) (v 1) (arO (v 0) (v 1) (v 4)) (v 3) (arO (v 1) (v 3) (tr (v 1) (v 2) (v 3) (v 5) (v 6))))).
Proof. apply ctm_sound. vmc. Qed.
Definition l3 := [Z_; fibE; mid_; loops; Z_family 6; step2; step3].
Lemma l3_ok : ok_sub name T empty (list_sub l3) Tr.
Proof.
  pose proof (move_p_ok empty _ _ _ _ _ _ _ (Pp_at _ _ tE_ok pi_ok) tp_ok (fst total_same_point)) as d2.
  pose proof (cong_p_ok empty _ _ _ _ _ _ _ (Pp_at _ _ tp_ok mv_ok) (snd sS_ok) kbZ_ok) as d3. pose proof fibre_is_Z as d1.
  pose proof (typed_type name T _ _ _ nil_ok d1) as h1. pose proof (typed_type name T _ _ _ nil_ok d2) as h2. pose proof (typed_type name T _ _ _ nil_ok d3) as h3.
  apply (args_known empty Tr [0; 1; 2; 3; 4; 5; 6]); [reflexivity|]. repeat split; [now inversion h1|now inversion h1|now inversion h2|now inversion h3|exact d1|exact d2|exact d3].
Qed.
(* over [A; B; C; f, f′ : A → B; g, g′ : B → C; k : A → C, …] *)
Definition J3 : Ctx name := ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; ob 1 2; ob 0 2; ob 0 2; eqv (ob 0 2) (v 7) (comp (v 0) (v 1) (v 3) (v 2) (v 5)); eqv (ob 0 1) (v 3) (v 4); eqv (ob 1 2) (v 5) (v 6); eqv (ob 0 2) (comp (v 0) (v 1) (v 4) (v 2) (v 6)) (v 8)].
Definition j3 : eq_ (K := name) := path (eqn (v 0) (v 2) (v 7) (comp (v 0) (v 1) (v 3) (v 2) (v 5)) (v 9)) [post_ (eqn (v 0) (v 1) (v 3) (v 4) (v 10)) (mpv 1 2 5); pre_ (mpv 0 1 4) (eqn (v 1) (v 2) (v 5) (v 6) (v 11)); eqn (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 6)) (v 8) (v 12)].
Lemma J3_ok : ok_ctx name T J3 * ok_tm name T J3 (pf j3) (eqv (ob 0 2) (v 7) (v 8)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma eqv_ends B a b x : ok_tm name T empty x (eqv B a b) -> ok_tm name T empty a B * ok_tm name T empty b B.
Proof. intros d. pose proof (typed_type name T _ _ _ nil_ok d) as h. now inversion h. Qed.
Lemma join3 A B C0 f f' g g' k k' x y z w : ok_tm name T empty A star -> ok_tm name T empty B star -> ok_tm name T empty C0 star -> ok_tm name T empty x (eqv (hom A C0) k (comp A B f C0 g)) -> ok_tm name T empty y (eqv (hom A B) f f') ->
  ok_tm name T empty z (eqv (hom B C0) g g') -> ok_tm name T empty w (eqv (hom A C0) (comp A B f' C0 g') k') -> ok_tm name T empty (sub_ (pf j3) [A; B; C0; f; f'; g; g'; k; k'; x; y; z; w]) (eqv (hom A C0) k k').
Proof.
  intros dA dB dC dx dy dz dw. destruct (eqv_ends _ _ _ _ dx) as [dk _]. destruct (eqv_ends _ _ _ _ dy) as [df df']. destruct (eqv_ends _ _ _ _ dz) as [dg dg']. destruct (eqv_ends _ _ _ _ dw) as [_ dk'].
  refine (puts _ _ _ _ _ _ (fst J3_ok) _ (snd J3_ok) eq_refl). apply (args_known empty J3 [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12]); [reflexivity|]. cbn [known]. repeat split; assumption.
Qed.
Lemma obs_ok : ok_tm name T empty fibE star * ok_tm name T empty loops star.
Proof. split; [exact (snd (eqv_ends _ _ _ _ fibre_is_Z))|exact (snd (eqv_ends _ _ _ _ loops_of_the_circle))]. Qed.
Definition gmap_cell := sub_ (pf j3) [Z_; fibE; loops; arO Z_ fibE c1; lE; arO fibE loops c23; Mloop; gmap; gLift; sub_ ar3 l3; Z_family 7; sub_ bca [zE_; Sc; top_; base_; piE; top_; toP; base_; kbZ]; gfus].
Theorem gmap_is : ok_tm name T empty gmap_cell (eqv (hom Z_ loops) gmap gLift).
Proof. exact (join3 _ _ _ _ _ _ _ _ _ _ _ _ _ zz_ok (fst obs_ok) (snd obs_ok) (puts _ _ _ _ _ _ (fst Tr_ok) l3_ok ar3_ok eq_refl) c1_ok c23_ok gfus_ok). Qed.
Print Assumptions gmap_is.
