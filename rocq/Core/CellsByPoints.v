(* Two cells P, P′ : F ≡ G between maps out of U = A ×_⊤ (⊤ ⊔ ⊤) are equal if r_i ◃ P ≡ r_i ◃ P′ for
   i = 0, 1, where r_i : A ↓ ⊤ → U is the inclusion of the copy i ([cells_by_points]).

   `agree_J` of Core/FamilyOver.v joins F and G from r_i ; F ≡ r_i ; G. Write α for that cell. By
   induction on ≡, P is what α gives at r_i ◃ P, up to its value at F and refl ([ofJ_ok]). α
   respects ≡ in its two cells ([cong_ok]), again by induction, so P only depends on the two r_i ◃ P.
   α is large (about 3·10⁸ nodes as a tree), so it is never compared by computation: from section 2
   on it is a term with a type, moved by the substitution lemma ([ag_sub]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.TopGroupoid Core.CircleExamples Core.FamilyCases Core.FamilyMaps Core.FamilyOver.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Two cells P, P′ : F ≡ G between maps out of U = A ×_⊤ (⊤ ⊔ ⊤) are equal if r_i ◃ P ≡ r_i ◃ P′
   for i = 0, 1. `agree_J` of Core/FamilyOver.v joins F and G from r_i ; F ≡ r_i ; G. By induction
   P is what it gives at r_i ◃ P, up to its value at 1, so P only depends on the two r_i ◃ P. *)
Definition o0 := mkov (v 0) (bang_ (v 0)) top_ (bang_ (Two top_)).
Definition U0 := J (whole o0). Definition r0 i := r_ o0 i. Definition C0 i := C (pt o0 i).
Definition HU0 := hom U0 (v 1).
Definition mU k := mp U0 (v 1) (v k). Definition cU i j k := eqn U0 (v 1) (v i) (v j) (v k).
Definition agU F G a b : eq_ (K := name) := agree_J o0 F G a b.
Definition ptc i (P : eq_ (K := name)) := pre_ (r0 i) P.
Definition byP (F G : map_ (K := name)) (P : eq_ (K := name)) := agU F G (ptc 0 P) (ptc 1 P).
Definition refU := eqn U0 (v 1) (v 2) (v 2) (refl_ n_cell HU0 (v 2)).
Definition ofP := path (turn (byP (mU 2) (mU 2) refU)) [byP (mU 2) (mU 3) (cU 2 3 4)].
Lemma moved G P l t A u B : ok_ctx name T (ctx_of P) -> ctm (ctx_of P) t A = true -> ok_sub name T G (list_sub l) (ctx_of P) -> sub_ t l = u -> subst_ty A (list_sub l) = B -> ok_tm name T G u B.
Proof. intros w c s <- <-. apply ctm_sound in c. exact (Kernel.kernel_subst _ _ _ G _ _ _ w s c). Qed.
Lemma o0_ok G : ok_tm name T G (v 0) star -> goodo G o0.
Proof.
  intros d. assert (w0 : ok_ctx name T (ctx_of [])) by constructor. assert (w1 : ok_ctx name T (ctx_of [star])) by (apply closed_sound; vm_compute; reflexivity).
  assert (s0 : ok_sub name T G (list_sub []) (ctx_of [])) by constructor. assert (s1 : ok_sub name T G (list_sub [v 0]) (ctx_of [star])) by (constructor; [constructor|exact d]).
  split; [split; [split; [exact d|]|]|].
  - refine (moved G [star] [v 0] (bang_ (v 0)) (hom (v 0) top_) _ _ w1 _ s1 _ _); vm_compute; reflexivity.
  - refine (moved G [] [] top_ star _ _ w0 _ s0 _ _); vm_compute; reflexivity.
  - refine (moved G [] [] (bang_ (Two top_)) (hom (Two top_) top_) _ _ w0 _ s0 _ _); vm_compute; reflexivity.
Qed.
Section Over.
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Let go := o0_ok G d0.
Lemma U0_ok : ok_tm name T G U0 star. Proof. exact (fst (fst (fst (Ob_ok G (pull_sig (K := name)) (whole o0) (left eq_refl) (whole_ok G o0 go))))). Qed.
Lemma mU_ok k : ok_tm name T G (v k) HU0 -> goodm G (mU k). Proof. intros d. repeat split; [exact U0_ok|exact d1|exact d]. Qed.
Definition aT i (F H : map_ (K := name)) := eqv (hom (C0 i) (v 1)) (tm (cmp (r0 i) F)) (tm (cmp (r0 i) H)).
Lemma agU_ok i j a b : ok_tm name T G (v i) HU0 -> ok_tm name T G (v j) HU0 -> ok_tm name T G a (aT 0 (mU i) (mU j)) -> ok_tm name T G b (aT 1 (mU i) (mU j)) ->
  let e k x := eqn (C0 k) (v 1) (tm (cmp (r0 k) (mU i))) (tm (cmp (r0 k) (mU j))) x in good G (agU (mU i) (mU j) (e 0 a) (e 1 b)).
Proof. intros di dj da db e. apply (agree_J_ok G wG o0 go); [now apply mU_ok|now apply mU_ok|reflexivity..|exact da|exact db|repeat split|repeat split]. Qed.
Lemma ptc_ok k i j x : k < 2 -> ok_tm name T G x (eqv HU0 (v i) (v j)) -> good G (ptc k (eqn U0 (v 1) (v i) (v j) x)).
Proof. intros lt d. apply good_pre; [exact wG|exact (fst (fst (r_ok G wG o0 go k lt)))|exact d|reflexivity]. Qed.
Lemma byP_ok i j x : ok_tm name T G (v i) HU0 -> ok_tm name T G (v j) HU0 -> ok_tm name T G x (eqv HU0 (v i) (v j)) -> good G (byP (mU i) (mU j) (eqn U0 (v 1) (v i) (v j) x)).
Proof. intros di dj dx. exact (agU_ok i j _ _ di dj (ptc_ok 0 i j x ltac:(lia) dx) (ptc_ok 1 i j x ltac:(lia) dx)). Qed.
End Over.
Lemma ind_rule P B a A : ok_ctx name T P -> ok_ty name T P B -> ok_tm name T P a B -> is_star A = false -> ok_ty name T (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d b c, ok_sub name T G s P -> ok_tm name T G d (subst_ty (at_refl n_cell P B a A) s) -> ok_tm name T G b (subst_ty B s) -> ok_tm name T G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm name T G (InductionEvery.J n_cell P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof.
  assert (r : forall k, same_name name T k k = true) by exact (Kernel.same_head_refl (fun a : Empty_set => match a return Empty_set -> bool with end) (fun a => match a with end)).
  exact (J_ok n_cell T (@Kernel.kernel_globular Empty_set _ _) r P B a A).
Qed.
(* 2. The joining cell as a term α over F, G and the two cells; only its type is used from here *)
Definition Gab : Ctx name := ctx_of [star; star; HU0; HU0; aT 0 (mU 2) (mU 3); aT 1 (mU 2) (mU 3)].
Lemma Gab_ok : ok_ctx name T Gab. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Ltac var_ := apply ctm_sound; vm_compute; reflexivity.
Definition alU := pf (agU (mU 2) (mU 3) (eqn (C0 0) (v 1) (tm (cmp (r0 0) (mU 2))) (tm (cmp (r0 0) (mU 3))) (v 4)) (eqn (C0 1) (v 1) (tm (cmp (r0 1) (mU 2))) (tm (cmp (r0 1) (mU 3))) (v 5))).
Lemma alU_ok : ok_tm name T Gab alU (eqv HU0 (v 2) (v 3)).
Proof. pose proof Gab_ok as w. refine (agU_ok Gab w _ _ 2 3 _ _ _ _ _ _); var_. Qed.
Definition pto k f g p := pf (ptc k (eqn U0 (v 1) f g p)).
Definition rfU f := refl_ n_cell HU0 f.
Definition sA f g a b : Sub name := list_sub [v 0; v 1; f; g; a; b].
Definition se5 f g p : Sub name := list_sub [v 0; v 1; f; g; p].
Definition JP : Ctx name := ctx_of [star; star; HU0].
Lemma JP_ok : ok_ctx name T JP. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Lemma rfJ : ok_tm name T JP (rfU (v 2)) (eqv HU0 (v 2) (v 2)). Proof. var_. Qed.
Definition J4 : Ctx name := ctx_of [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)].
Definition rfU_ f g p := refl_ n_cell (eqv HU0 f g) p.
Lemma J4_ok : ok_ctx name T J4 * ok_tm name T J4 (refl_ n_cell (eqv (ob 0 1) (v 2) (v 3)) (v 4)) (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 4)). Proof. split; [apply closed_sound; vm_compute; reflexivity|var_]. Qed.
Lemma rfU__ok G (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star) f g p : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G p (eqv HU0 f g) -> ok_tm name T G (rfU_ f g p) (eqv (eqv HU0 f g) p p).
Proof.
  intros df dg dp. assert (s5 : ok_sub name T G (list_sub [U0; v 1; f; g; p]) J4).
  { unfold list_sub, J4, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact (U0_ok G d0)|exact d1|exact df|exact dg|exact dp]]). constructor. }
  exact (Kernel.kernel_subst _ _ J4 G _ _ _ (fst J4_ok) s5 (snd J4_ok)).
Qed.
Section Alpha.
Context (al : Tm name) (dal : ok_tm name T Gab al (eqv HU0 (v 2) (v 3))).
Definition ag f g a b := subst_tm al (sA f g a b).
Lemma al_in : tm_in 6 al = true. Proof. exact (tm_scope name T _ _ _ dal). Qed.
Lemma ag_sub f g a b s : subst_tm (ag f g a b) s = subst_tm al (compose (sA f g a b) s).
Proof. unfold ag. apply (proj1 (proj2 Syntax.assoc)). exact al_in. Qed.
Definition by_ f g p := eqn U0 (v 1) f g (ag f g (pto 0 f g p) (pto 1 f g p)).
Definition T5 f g p := eqv (eqv HU0 f g) p (pf (path (turn (by_ f f (rfU f))) [by_ f g p])).
Lemma T5_sub f g p : subst_ty (T5 (v 2) (v 3) (v 4)) (se5 f g p) = T5 f g p.
Proof.
  assert (e1 : subst_tm (ag (v 2) (v 2) (pto 0 (v 2) (v 2) (rfU (v 2))) (pto 1 (v 2) (v 2) (rfU (v 2)))) (se5 f g p) = ag f f (pto 0 f f (rfU f)) (pto 1 f f (rfU f))) by (rewrite ag_sub; reflexivity).
  assert (e2 : subst_tm (ag (v 2) (v 3) (pto 0 (v 2) (v 3) (v 4)) (pto 1 (v 2) (v 3) (v 4))) (se5 f g p) = ag f g (pto 0 f g p) (pto 1 f g p)) by (rewrite ag_sub; reflexivity).
  unfold T5, by_. revert e1 e2. generalize (ag f f (pto 0 f f (rfU f)) (pto 1 f f (rfU f))) (ag f g (pto 0 f g p) (pto 1 f g p)). generalize (ag (v 2) (v 2) (pto 0 (v 2) (v 2) (rfU (v 2))) (pto 1 (v 2) (v 2) (rfU (v 2)))) (ag (v 2) (v 3) (pto 0 (v 2) (v 3) (v 4)) (pto 1 (v 2) (v 3) (v 4))).
  intros x y x' y' <- <-. reflexivity.
Qed.
(* they are typed over any context *)
Section In.
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Lemma HU_ty : ok_ty name T G HU0. Proof. exact (Typing.ok_arr _ _ G star U0 (v 1) eq_refl (Typing.ok_star _ _ G) (U0_ok G d0) d1). Qed.
Definition aTT k f g := eqv (hom (C0 k) (v 1)) (tm (cmp (r0 k) (mp U0 (v 1) f))) (tm (cmp (r0 k) (mp U0 (v 1) g))).
Lemma sA_ok f g a b : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G a (aTT 0 f g) -> ok_tm name T G b (aTT 1 f g) -> ok_sub name T G (sA f g a b) Gab.
Proof. intros df dg da db. unfold sA, list_sub, Gab, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact d0|exact d1|exact df|exact dg|exact da|exact db]]). constructor. Qed.
Lemma ag_ok f g a b : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G a (aTT 0 f g) -> ok_tm name T G b (aTT 1 f g) -> ok_tm name T G (ag f g a b) (eqv HU0 f g).
Proof. intros df dg da db. exact (Kernel.kernel_subst _ _ Gab G _ _ _ Gab_ok (sA_ok f g a b df dg da db) dal). Qed.
Lemma pt_ok_ k f g p : k < 2 -> ok_tm name T G p (eqv HU0 f g) -> ok_tm name T G (pto k f g p) (aTT k f g).
Proof. intros lt d. exact (good_pre G wG (r0 k) (eqn U0 (v 1) f g p) (fst (fst (r_ok G wG o0 (o0_ok G d0) k lt))) d eq_refl). Qed.
Lemma s3_ok f : ok_tm name T G f HU0 -> ok_sub name T G (list_sub [v 0; v 1; f]) JP.
Proof. intros df. unfold list_sub, JP, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact d0|exact d1|exact df]]). constructor. Qed.
Lemma rfU_ok f : ok_tm name T G f HU0 -> ok_tm name T G (rfU f) (eqv HU0 f f).
Proof. intros df. exact (Kernel.kernel_subst _ _ JP G _ _ _ JP_ok (s3_ok f df) rfJ). Qed.
Lemma by_ok f g p : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G p (eqv HU0 f g) -> good G (by_ f g p).
Proof. intros df dg dp. exact (ag_ok f g _ _ df dg (pt_ok_ 0 f g p ltac:(lia) dp) (pt_ok_ 1 f g p ltac:(lia) dp)). Qed.
Lemma T5_ty f g p : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G p (eqv HU0 f g) -> ok_ty name T G (T5 f g p).
Proof.
  intros df dg dp. refine (Typing.ok_eqv _ _ G _ _ _ (Typing.ok_eqv _ _ G _ _ _ HU_ty df dg) dp _).
  assert (g_ : good G (path (turn (by_ f f (rfU f))) [by_ f g p])) by (apply good_thn; [exact wG|apply good_turn; [exact wG|now apply by_ok, rfU_ok]|now apply by_ok|reflexivity..]). exact g_.
Qed.
(* P is what α gives at its two values *)
Definition ofB := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 3) (v 3)) (refl_ n_cell (ob 0 1) (v 3)) (pf (path (turn (eqvv 0 1 (v 2) (v 3) 4)) [eqvv 0 1 (v 2) (v 3) 4])).
Definition ofJ f g p := InductionEvery.J n_cell JP HU0 (v 2) (T5 (v 2) (v 3) (v 4)) (list_sub [v 0; v 1; f]) (ofB [U0; v 1; f; f; pf (by_ f f (rfU f))]) g p.
End In.
Definition ofD : Ctx name := ctx_of [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)].
Lemma ofD_ok : ok_ctx name T ofD * ok_tm name T ofD (ofB (Row 0 5)) (eqv (eqv (ob 0 1) (v 3) (v 3)) (refl_ n_cell (ob 0 1) (v 3)) (pf (path (turn (eqvv 0 1 (v 2) (v 3) 4)) [eqvv 0 1 (v 2) (v 3) 4]))).
Proof. split; [apply closed_sound; vm_compute; reflexivity|var_]. Qed.
Definition Gfg : Ctx name := motive_ctx JP HU0 (v 2).
Lemma Gfg_ok : ok_ctx name T Gfg. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Lemma T5v_ok : ok_ty name T Gfg (T5 (v 2) (v 3) (v 4)). Proof. apply (T5_ty Gfg Gfg_ok); var_. Qed.
Lemma T5_refl f : subst_ty (at_refl n_cell JP HU0 (v 2) (T5 (v 2) (v 3) (v 4))) (list_sub [v 0; v 1; f]) = T5 f f (rfU f).
Proof.
  unfold at_refl. rewrite (proj1 Syntax.assoc) by exact (ty_scope name T _ _ T5v_ok).
  assert (e : compose (sub_extend (sub_extend (ids (len JP)) (v 2)) (refl_ n_cell HU0 (v 2))) (list_sub [v 0; v 1; f]) = se5 f f (rfU f)) by reflexivity.
  rewrite e. apply T5_sub.
Qed.
Section Out.
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Theorem ofJ_ok f g p : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G p (eqv HU0 f g) -> ok_tm name T G (ofJ f g p) (T5 f g p).
Proof.
  intros df dg dp. rewrite <- (T5_sub f g p). unfold ofJ.
  assert (w3 : ok_ty name T JP HU0) by (apply (HU_ty JP); var_). assert (a3 : ok_tm name T JP (v 2) HU0) by var_.
  refine (ind_rule JP HU0 (v 2) (T5 (v 2) (v 3) (v 4)) JP_ok w3 a3 eq_refl T5v_ok eq_refl eq_refl G (list_sub [v 0; v 1; f]) _ g p (s3_ok G d0 d1 f df) _ dg dp).
  rewrite T5_refl. pose proof (by_ok G wG d0 d1 f f (rfU f) df df (rfU_ok G d0 d1 f df)) as x. unfold T5. unfold good in x.
  assert (s5 : ok_sub name T G (list_sub [U0; v 1; f; f; pf (by_ f f (rfU f))]) ofD).
  { unfold list_sub, ofD, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact (U0_ok G d0)|exact d1|exact df|exact x]]). constructor. }
  exact (Kernel.kernel_subst _ _ ofD G _ _ _ (fst ofD_ok) s5 (snd ofD_ok)).
Qed.
End Out.
(* α respects ≡ in each of its two cells: k is the place that moves, c the other cell *)
Definition agk (k : bool) f g a c := if k then ag f g c a else ag f g a c.
Definition oth (k : bool) := if k then 0 else 1. Definition thi_ (k : bool) := if k then 1 else 0.
Definition Pk k : Ctx name := ctx_of [star; star; HU0; HU0; aTT (oth k) (v 2) (v 3); aTT (thi_ k) (v 2) (v 3)].
Definition Ck k f g c a a' := eqv (eqv HU0 f g) (agk k f g a c) (agk k f g a' c).
Definition Ckv k := Ck k (v 2) (v 3) (v 4) (v 5) (v 6).
Definition Mk k : Ctx name := motive_ctx (Pk k) (aTT (thi_ k) (v 2) (v 3)) (v 5).
Lemma Pk_ok k : ok_ctx name T (Pk k). Proof. apply closed_sound. destruct k; vm_compute; reflexivity. Qed.
Lemma Mk_ok k : ok_ctx name T (Mk k). Proof. apply closed_sound. destruct k; vm_compute; reflexivity. Qed.
Section Cong.
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Lemma agk_ok k f g a c : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G a (aTT (thi_ k) f g) -> ok_tm name T G c (aTT (oth k) f g) -> ok_tm name T G (agk k f g a c) (eqv HU0 f g).
Proof. intros. destruct k; now apply ag_ok. Qed.
Lemma Ck_sub k f g c a a' q : subst_ty (Ckv k) (list_sub [v 0; v 1; f; g; c; a; a'; q]) = Ck k f g c a a'.
Proof.
  unfold Ckv, Ck. destruct k; cbn [agk]; cbn [subst_ty]; rewrite !ag_sub; reflexivity.
Qed.
Lemma Ck_ty k f g c a a' : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G c (aTT (oth k) f g) -> ok_tm name T G a (aTT (thi_ k) f g) -> ok_tm name T G a' (aTT (thi_ k) f g) -> ok_ty name T G (Ck k f g c a a').
Proof. intros. refine (Typing.ok_eqv _ _ G _ _ _ (Typing.ok_eqv _ _ G _ _ _ (HU_ty G d0 d1) _ _) _ _); auto using agk_ok. Qed.
End Cong.
Lemma Ckv_ok k : ok_ty name T (Mk k) (Ckv k). Proof. apply Ck_ty; try var_; destruct k; var_. Qed.
Lemma Ck_refl k f g c a : subst_ty (at_refl n_cell (Pk k) (aTT (thi_ k) (v 2) (v 3)) (v 5) (Ckv k)) (list_sub [v 0; v 1; f; g; c; a]) = Ck k f g c a a.
Proof.
  unfold at_refl. rewrite (proj1 Syntax.assoc) by (exact (ty_scope name T _ _ (Ckv_ok k))).
  assert (e : compose (sub_extend (sub_extend (ids (len (Pk k))) (v 5)) (refl_ n_cell (aTT (thi_ k) (v 2) (v 3)) (v 5))) (list_sub [v 0; v 1; f; g; c; a]) =
    list_sub [v 0; v 1; f; g; c; a; a; subst_tm (refl_ n_cell (aTT (thi_ k) (v 2) (v 3)) (v 5)) (list_sub [v 0; v 1; f; g; c; a])]) by reflexivity.
  rewrite e. apply Ck_sub.
Qed.
Definition cong_ k f g c a a' q := InductionEvery.J n_cell (Pk k) (aTT (thi_ k) (v 2) (v 3)) (v 5) (Ckv k) (list_sub [v 0; v 1; f; g; c; a]) (rfU_ f g (agk k f g a c)) a' q.
Section Cong2.
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Theorem cong_ok k f g c a a' q : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G c (aTT (oth k) f g) -> ok_tm name T G a (aTT (thi_ k) f g) -> ok_tm name T G a' (aTT (thi_ k) f g) ->
  ok_tm name T G q (eqv (aTT (thi_ k) f g) a a') -> ok_tm name T G (cong_ k f g c a a' q) (Ck k f g c a a').
Proof.
  intros df dg dc da da' dq. rewrite <- (Ck_sub k f g c a a' q). unfold cong_.
  assert (s6 : ok_sub name T G (list_sub [v 0; v 1; f; g; c; a]) (Pk k)).
  { unfold list_sub, Pk, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact d0|exact d1|exact df|exact dg|exact dc|exact da]]). constructor. }
  assert (dv : ok_tm name T (Pk k) (v 5) (aTT (thi_ k) (v 2) (v 3))) by (destruct k; var_).
  assert (dt : ok_ty name T (Pk k) (aTT (thi_ k) (v 2) (v 3))) by exact (typed_type name T _ _ _ (Pk_ok k) dv).
  refine (ind_rule (Pk k) (aTT (thi_ k) (v 2) (v 3)) (v 5) (Ckv k) (Pk_ok k) dt dv eq_refl (Ckv_ok k) eq_refl eq_refl G _ _ a' q s6 _ da' dq).
  rewrite Ck_refl. exact (rfU__ok G wG d0 d1 f g _ df dg (agk_ok G d0 d1 k f g a c df dg da dc)).
Qed.
End Cong2.
End Alpha.
(* 3. The theorem *)
Definition fnD : list (Ty name) := let x k := eqvv 0 1 (v 2) (v 3) k in let E_ := eqvv 0 1 (v 2) (v 2) 6 in let ty := eqv (ob 0 1) (v 2) (v 3) in
  [star; star; ob 0 1; ob 0 1; ty; ty; eq_ty E_; ty; ty; ty; eqv ty (v 4) (pf (path (turn E_) [x 7])); eqv ty (v 5) (pf (path (turn E_) [x 9])); eqv ty (v 7) (v 8); eqv ty (v 8) (v 9)].
Definition cgE : list (Tm name) -> Tm name := fun args => let e := eqvv 0 1 (v 2) (v 3) 4 in let x k := eqvv 0 1 (v 2) (v 5) k in
  under [star; star; ob 0 1; ob 0 1; eq_ty e; ob 0 1; eq_ty (x 6); eq_ty (x 6); eqv (eq_ty (x 6)) (v 6) (v 7)] (eqv (ob 0 1) (v 3) (v 5)) (pf (path (turn e) [x 6])) (pf (path (turn e) [x 7])) args.
Definition fnT : Tm name := let x k := eqvv 0 1 (v 2) (v 3) k in let E_ := eqvv 0 1 (v 2) (v 2) 6 in let w k := path (turn E_) [x k] in let a := x 4 in let b := x 5 in
  ctr (v 10) (ctr (cgE [v 0; v 1; v 2; v 2; v 6; v 3; v 7; v 9; ctr (v 12) (v 13) (x 7) (x 8) (x 9)]) (csy b (w 9) (v 11)) (w 7) (w 9) b) a (w 7) b.
Definition fnC := ctx_of fnD.
Lemma fn_ok : ok_ctx name T fnC * ok_tm name T fnC fnT (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)). Proof. split; [apply closed_sound|apply ctm_sound]; vm_compute; reflexivity. Qed.
Section Two.
Context (al : Tm name) (dal : ok_tm name T Gab al (eqv HU0 (v 2) (v 3))).
Definition two_ f g p p' q0 q1 := let a k := pto k f g in
  sub_ fnT [U0; v 1; f; g; p; p'; ag al f f (pto 0 f f (rfU f)) (pto 1 f f (rfU f)); ag al f g (a 0 p) (a 1 p); ag al f g (a 0 p') (a 1 p); ag al f g (a 0 p') (a 1 p'); ofJ al f g p; ofJ al f g p';
    cong_ al false f g (a 1 p) (a 0 p) (a 0 p') q0; cong_ al true f g (a 0 p') (a 1 p) (a 1 p') q1].
Context (G : Ctx name) (wG : ok_ctx name T G) (d0 : ok_tm name T G (v 0) star) (d1 : ok_tm name T G (v 1) star).
Theorem two_ok f g p p' q0 q1 : ok_tm name T G f HU0 -> ok_tm name T G g HU0 -> ok_tm name T G p (eqv HU0 f g) -> ok_tm name T G p' (eqv HU0 f g) ->
  ok_tm name T G q0 (eqv (aTT 0 f g) (pto 0 f g p) (pto 0 f g p')) -> ok_tm name T G q1 (eqv (aTT 1 f g) (pto 1 f g p) (pto 1 f g p')) -> ok_tm name T G (two_ f g p p' q0 q1) (eqv (eqv HU0 f g) p p').
Proof.
  intros df dg dp dp' dq0 dq1. assert (l0 : 0 < 2) by lia. assert (l1 : 1 < 2) by lia.
  pose proof (pt_ok_ G wG d0 0 f g p l0 dp) as a0. pose proof (pt_ok_ G wG d0 1 f g p l1 dp) as a1. pose proof (pt_ok_ G wG d0 0 f g p' l0 dp') as b0. pose proof (pt_ok_ G wG d0 1 f g p' l1 dp') as b1.
  pose proof (by_ok al dal G wG d0 d1 f f (rfU f) df df (rfU_ok G d0 d1 f df)) as e.
  pose proof (ag_ok al dal G d0 d1 f g _ _ df dg a0 a1) as x. pose proof (ag_ok al dal G d0 d1 f g _ _ df dg b0 a1) as y. pose proof (ag_ok al dal G d0 d1 f g _ _ df dg b0 b1) as z.
  pose proof (ofJ_ok al dal G wG d0 d1 f g p df dg dp) as t0. pose proof (ofJ_ok al dal G wG d0 d1 f g p' df dg dp') as t1.
  pose proof (cong_ok al dal G wG d0 d1 false f g _ _ _ q0 df dg a1 a0 b0 dq0) as c0. pose proof (cong_ok al dal G wG d0 d1 true f g _ _ _ q1 df dg b0 a1 b1 dq1) as c1.
  unfold good in e. unfold two_. refine (Kernel.kernel_subst _ _ fnC G _ _ _ (fst fn_ok) _ (snd fn_ok)).
  unfold list_sub, fnC, fnD, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|first [exact (U0_ok G d0)|exact d1|exact df|exact dg|exact dp|exact dp'|exact e|exact x|exact y|exact z|exact t0|exact t1|exact c0|exact c1]]). constructor.
Qed.
End Two.
Print Assumptions two_ok.
(* 4. As one closed term over A, X, F, G, P, P′ and the two cells *)
Definition TT : Ctx name := ctx_of [star; star; HU0; HU0; eqv HU0 (v 2) (v 3); eqv HU0 (v 2) (v 3); eqv (aTT 0 (v 2) (v 3)) (pto 0 (v 2) (v 3) (v 4)) (pto 0 (v 2) (v 3) (v 5)); eqv (aTT 1 (v 2) (v 3)) (pto 1 (v 2) (v 3) (v 4)) (pto 1 (v 2) (v 3) (v 5))].
Lemma TT_ok : ok_ctx name T TT. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Definition twoT := two_ alU (v 2) (v 3) (v 4) (v 5) (v 6) (v 7).
Theorem cells_by_points : ok_tm name T TT twoT (eqv (eqv HU0 (v 2) (v 3)) (v 4) (v 5)).
Proof. pose proof TT_ok as w. apply (two_ok alU alU_ok TT w); var_. Qed.
Print Assumptions cells_by_points.
