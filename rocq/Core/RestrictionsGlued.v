(* The restrictions of a fibration as an input of the rule (effective), at ≡.

   Let p : E → S with S = B ⊔_A C have the data of Fib(S), and let ι_B*E → B and ι_C*E → C have any data of a fibration.
   With the comparison h : j*ι_B*E → k*ι_C*E of Core/RestrictedCan.v they are an instance of the arity of Core/Desc.v's
   rule, for any d : U ≡ V with |d| ≡ h ([gl_ok]). So the rule gives inverses of E_B → ι_B*L and E_C → ι_C*L, for the
   glued object L ([part_ok], [lxa_ok]). [lk_ok]: the first 23 entries of the context of Core/GluedFamily.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover Core.UsualForms Core.CircleLoops.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.RestrictedCan.
From CaTTExp Require Import Core.PointIsLift.
From CaTTExp Require Import Core.DoublePull.
From CaTTExp Require Import Core.PushMaps Core.PointTransport Core.GluedPoints Core.PullLifts.
From CaTTExp Require Import Core.ComparisonInverse.
From CaTTExp Require Import Core.PieceEntries Core.LegsAgree Core.LegsOfFamily.
From CaTTExp Require Import Core.SectionOfCan1 Core.SectionOfCan2.
From CaTTExp Require Import Core.PieceEndo Core.PieceCells Core.GluedEndo Core.GluedFamily.
(* 1. The context: a fibration p : E → S over S = B ⊔_A C, and data of a fibration for each of its two restrictions.
   0 A, 1 B, 2 C, 3 j, 4 k, 5 E, 6 p, 7-12 the data of Fib(S), 13-18 the data for ι_B*E, 19-24 the data for ι_C*E *)
Definition Bl := [v 5; Sp; v 6; v 1; iB]. Definition Cl := [v 5; Sp; v 6; v 2; iC].
Definition zEB := Uo 5 PS Bl. Definition zpB := gn 5 PS Bl 7. Definition zEC := Uo 5 PS Cl. Definition zpC := gn 5 PS Cl 7.
Definition fibat (X Y p : Tm name) n i := match lookup (fib n_st n_cell) i with Some A => subst_ty A (list_sub ([X; Y; p] ++ map v (seq n (i - 3)))) | None => star end.
Definition VFl := VSl ++ map (fibat (v 1) zEB zpB 13) (seq 3 6) ++ map (fibat (v 2) zEC zpC 19) (seq 3 6). Definition VF := ctx_of VFl.
Lemma VF_ok : ok_ctx name T VF. Proof. apply closed_sound. vmc. Qed.
Lemma weaken_to (D : Ctx name) n : ok_ctx name T D -> forall t A, ok_tm name T (Brep.take n D) t A -> ok_tm name T D t A.
Proof.
  induction D as [|D IH B]; intros w t A d; [exact d|]. cbn [Brep.take] in d. destruct (Nat.leb (len (extend D B)) n); [exact d|].
  pose proof (ctx_tail _ _ w) as w'. exact (weak1 _ _ _ _ w' (IH w' t A d)).
Qed.
Lemma VS_VF : Brep.take 13 VF = VS. Proof. vm_compute. reflexivity. Qed.
(* 2. The comparison h of the two restrictions over A. The context for the rule has also 25 d : U ≡ V and 26 |d| ≡ h *)
Definition zU := sub_ cU_ vci. Definition zV := sub_ cV_ vci. Definition zh := sub_ ch vci. Definition zh' := sub_ ch' vci.
Definition WFl := VFl ++ [eqv star zU zV; eqv (hom zU zV) (arrow_of n_cell star zU zV (v 25)) zh]. Definition WF := ctx_of WFl.
Lemma WF_ok : ok_ctx name T WF. Proof. apply closed_sound. vmc. Qed.
Lemma VS_WF : Brep.take 13 WF = VS. Proof. vm_compute. reflexivity. Qed.
Lemma to_VF t A : ok_tm name T VS t A -> ok_tm name T VF t A. Proof. rewrite <- VS_VF. exact (weaken_to VF 13 VF_ok t A). Qed.
Lemma to_WF t A : ok_tm name T VS t A -> ok_tm name T WF t A. Proof. rewrite <- VS_WF. exact (weaken_to WF 13 WF_ok t A). Qed.
(* the comparison is over A *)
Definition zs := sub_ (pf (turn RestrictedCan.ia3)) (ob_ vci ica).
(* the input of the rule *)
Definition gl := Row 0 5 ++ [zEB; zpB] ++ Row 13 6 ++ [zEC; zpC] ++ Row 19 6 ++ [zh; zs; v 25; v 26].
Definition gc := g_ctx (G t_eqv).
Theorem gl_ok : ok_sub name T WF (list_sub gl) gc. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* 3. The rule: the glued object, and the inverses of the maps from the restrictions of E to its restrictions *)
Definition zL := sub_ (g_total (G t_eqv)) gl.
Definition part i := former (n_desc (mk_desc t_eqv i)) d_nil (list_sub gl).
Definition zty i := match glued_type n_st n_cell n_desc t_eqv i with Some A => subst_ty A (list_sub gl) | None => star end.
Lemma part_ok : ok_tm name T WF (part 6) (zty 6) * ok_tm name T WF (part 7) (zty 7) * ok_tm name T WF (part 8) (zty 8) * ok_tm name T WF (part 9) (zty 9).
Proof. repeat split; refine (part_at WF t_eqv _ _ _ _ gl_ok); reflexivity. Qed.
(* an inverse in the form of the rule gives a map back and the two cells *)
Definition Lx : Ctx name := ctx_of [star; star; eqv star (v 0) (v 1); ob 0 1; eqv (ob 0 1) (arrow_of n_cell star (v 0) (v 1) (v 2)) (v 3)].
Definition xl_ := CircleLoops.arO (v 1) (v 0) (CircleLoops.symO (v 0) (v 1) (v 2)).
Definition xe_ := eqn (v 0) (v 1) (arrow_of n_cell star (v 0) (v 1) (v 2)) (v 3) (v 4).
Definition xw i j a b := under [star; star; eqv star (v 0) (v 1)] (ob i i) (comp (v i) (v j) a (v i) b) (unit_ star (v i)) [v 0; v 1; v 2].
Definition xlm := path (turn (pre_ (mp (v 1) (v 0) xl_) xe_)) [eqn (v 1) (v 1) (tm (cmp (mp (v 1) (v 0) xl_) (mp (v 0) (v 1) (lhs xe_)))) (unit_ star (v 1)) (xw 1 0 xl_ (lhs xe_))].
Definition xml := path (turn (post_ xe_ (mp (v 1) (v 0) xl_))) [eqn (v 0) (v 0) (tm (cmp (mp (v 0) (v 1) (lhs xe_)) (mp (v 1) (v 0) xl_))) (unit_ star (v 0)) (xw 0 1 (lhs xe_) xl_)].
Lemma Lx_ok : ok_ctx name T Lx. Proof. apply closed_sound. vmc. Qed.
Lemma xl_ok : ok_tm name T Lx xl_ (ob 1 0) * ok_tm name T Lx (pf xlm) (eqv (ob 1 1) (comp (v 1) (v 0) xl_ (v 1) (v 3)) (unit_ star (v 1))) * ok_tm name T Lx (pf xml) (eqv (ob 0 0) (comp (v 0) (v 1) (v 3) (v 0) xl_) (unit_ star (v 0))).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition pcm i := sub_ (pc_map ((if Nat.eqb i 0 then g_left else g_right) (G t_eqv))) gl.
Definition res_ i := sub_ (restrict n_st (G t_eqv) ((if Nat.eqb i 0 then g_left else g_right) (G t_eqv))) gl.
Definition lxa i := [if Nat.eqb i 0 then zEB else zEC; res_ i; part (6 + 2 * i); pcm i; part (7 + 2 * i)].
Definition side i := (if Nat.eqb i 0 then g_left else g_right) (G t_eqv).
Lemma gc_ok : ok_ctx name T gc. Proof. exact (fst (fst (fst (gluing_ok t_eqv)))). Qed.
Lemma side_ok : (ok_tm name T gc (restrict n_st (G t_eqv) (side 0)) star * ok_tm name T gc (pc_map (side 0)) (hom (pc_total (side 0)) (restrict n_st (G t_eqv) (side 0))) *
  ok_tm name T gc (restrict n_st (G t_eqv) (side 1)) star * ok_tm name T gc (pc_map (side 1)) (hom (pc_total (side 1)) (restrict n_st (G t_eqv) (side 1))))%type.
Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma five G0 E0 E1 d m e : ok_tm name T G0 E0 star -> ok_tm name T G0 E1 star -> ok_tm name T G0 d (eqv star E0 E1) -> ok_tm name T G0 m (hom E0 E1) -> ok_tm name T G0 e (eqv (hom E0 E1) (arrow_of n_cell star E0 E1 d) m) ->
  ok_sub name T G0 (list_sub [E0; E1; d; m; e]) Lx.
Proof. intros a b c f g. unfold Lx, ctx_of, list_sub. cbn [fold_left]. repeat (apply ok_snoc; [|assumption]). constructor. Qed.
Lemma lxa_ok : ok_sub name T WF (list_sub (lxa 0)) Lx * ok_sub name T WF (list_sub (lxa 1)) Lx.
Proof.
  destruct part_ok as [[[a b] c] d]. destruct side_ok as [[[r0 m0] r1] m1]. split; apply five.
  - apply ctm_sound. vmc.
  - refine (puts _ _ _ _ _ _ gc_ok gl_ok r0 eq_refl).
  - refine (ok_as _ _ _ _ a _). vm_cast_no_check (eq_refl true).
  - refine (put _ _ _ _ _ _ gc_ok gl_ok m0 _). vm_compute. reflexivity.
  - refine (ok_as _ _ _ _ b _). vm_cast_no_check (eq_refl true).
  - apply ctm_sound. vmc.
  - refine (puts _ _ _ _ _ _ gc_ok gl_ok r1 eq_refl).
  - refine (ok_as _ _ _ _ c _). vm_cast_no_check (eq_refl true).
  - refine (put _ _ _ _ _ _ gc_ok gl_ok m1 _). vm_compute. reflexivity.
  - refine (ok_as _ _ _ _ d _). vm_cast_no_check (eq_refl true).
Qed.
Definition four i := map (fun t => sub_ t (lxa i)) [xl_; xl_; pf xlm; pf xml].
(* 4. The first 31 entries of the context of Core/GluedFamily.v; then comes a section of can with its cell *)
Definition lo := vci ++ map (nt vkA) [0; 8; 13; 23; 19; 20; 25; 26; 27; 28; 29; 30] ++ four 0 ++ four 1.
Definition Ul := ctx_of (firstn 31 UBl).
Definition lk_ := vci ++ map (nt vkA) [0; 8; 13; 23; 19; 20; 25; 26; 27; 28; 29; 30].
(* the entries that come from Core/CanOverBase.v *)
Lemma KA_vars : forallb (fun i => ctm KA (v i) (nth i KAl star)) (seq 0 31) = true. Proof. vmc. Qed.
Lemma from_KA i B : i < 31 -> same_ty (subst_ty (subst_ty (subst_ty (nth i KAl star) (list_sub ika)) (list_sub ica)) (list_sub vci)) B = true -> ok_tm name T WF (ch3 (v i)) B.
Proof.
  intros b e. apply to_WF. refine (ch3_ok (v i) (nth i KAl star) B _ e). apply ctm_sound. apply (proj1 (forallb_forall _ _) KA_vars i). apply in_seq. lia.
Qed.
Lemma typ_cut (Dl : list (Ty name)) i (l l' : list (Tm name)) : i <= length l -> typ (ctx_of Dl) i (l ++ l') = typ (ctx_of Dl) i l.
Proof. intros b. unfold typ. destruct (lookup (ctx_of Dl) i); [|reflexivity]. rewrite firstn_app. replace (i - length l) with 0 by lia. cbn [firstn]. now rewrite app_nil_r. Qed.
Lemma lo_KA : (ok_tm name T WF (nt lk_ 21) (typ Ul 21 lk_) * ok_tm name T WF (nt lk_ 22) (typ Ul 22 lk_) * ok_tm name T WF (nt lk_ 17) (typ Ul 17 lk_) * ok_tm name T WF (nt lk_ 18) (typ Ul 18 lk_) * ok_tm name T WF (nt lk_ 19) (typ Ul 19 lk_) * ok_tm name T WF (nt lk_ 20) (typ Ul 20 lk_))%type.
Proof. repeat split; [apply (from_KA 29)|apply (from_KA 30)|apply (from_KA 25)|apply (from_KA 26)|apply (from_KA 27)|apply (from_KA 28)]; try lia; vm_compute; reflexivity. Qed.
Lemma lk_ok : ok_sub name T WF (list_sub lk_) (ctx_of (firstn 23 UBl)).
Proof. destruct lo_KA as [[[[[a b] c] d] e] f]. apply (args_known _ _ [21; 22; 17; 18; 19; 20]); [vmc|]. exact (a, (b, (c, (d, (e, (f, tt)))))). Qed.
