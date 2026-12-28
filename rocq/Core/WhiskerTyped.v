(* The whiskering h ◃ c of a cell c of any dimension by a map h is well typed.

   [wlvl true dirs k] (Core/Structures.v) builds h ◃ – level by level, over w x : ⋆, h : w → x, y : ⋆ and the pairs of
   parallel cells below c. dirs says for each level whether it is → or ≡, and no → comes after a ≡. A level of → is one
   coherence, and here its side condition comes from WhiskerGray.v. A level of ≡ is induction on ≡ and has none.
     [level]        for every such dirs and every k: the type of h ◃ c is a type, and h ◃ c is of that type;
     [whiskN_typed] so h ◃ c is typed at any arguments, in any context.
   This is for a source that is one object. A list source ⟪T₁ … Tₙ⟫ ([lwhisk]) is not here.
   T is any table that has the rows of the coherence rule and its side conditions, such as the kernel's. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax GraySupport WhiskerGray PastingCheck.
From CaTTExp Require Core.StructuresNatural.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.ContractInduction Core.InductionEvery Core.Contract Core.ContractDeep Core.Brep Core.Structures Core.StructuresSubst.
Import ListNotations.
Module N := Core.StructuresNatural.
Module W := CaTTExp.WhiskerGray.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).
Definition grows (E F : Ctx K) := forall i A, lookup E i = Some A -> lookup F i = Some A.
Lemma grown_ty E F A : ok_ctx E -> grows E F -> ok_ty E A -> ok_ty F A.
Proof. intros w g d. pose proof (ty_subst K T E F _ (ids_into K T E F g w) (ctx_scope K T _ w) A d) as h. now rewrite (proj1 (subst_ids _)) in h. Qed.
Lemma ids_sb n : sb (map v (seq 0 n)) = ids n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app. unfold sb in *. rewrite fold_left_app, IH. reflexivity. Qed.
Lemma ids_keep n (s : Sub K) : (forall i, i < n -> sub_lookup s i = v i) -> compose (ids n) s = ids n.
Proof. induction n as [|n IH]; intros h; [reflexivity|]. cbn [ids compose subst_tm]. rewrite IH, h by (intros; auto with arith). reflexivity. Qed.

(* 1. The contexts of the levels *)
Section Dirs.
Context (dirs : list bool) (up : upright dirs = true).
Local Notation B j := (@wtys K true dirs j).
Definition Q j : Ctx K := cx (wpre true ++ flat_map (fun j => [B j; B j]) (seq 0 j)).
Lemma Q_S j : Q (S j) = extend (extend (Q j) (B j)) (B j).
Proof. unfold Q. rewrite seq_S, flat_map_app, app_assoc. cbn [flat_map Nat.add app]. apply N.cx_snoc2. Qed.
Lemma Q_len j : len (Q j) = 4 + 2 * j. Proof. induction j as [|j IH]; [reflexivity|]. rewrite Q_S. cbn [len]. lia. Qed.
Lemma tys_firstn j i : i <= j -> wtys true (firstn j dirs) i = B i.
Proof.
  induction i as [|i IH]; intros l; [reflexivity|]. cbn [wtys]. rewrite IH by lia. f_equal.
  clear -l. revert j l. generalize dirs. induction i as [|i IH]; intros [|d ds] [|j] l; cbn; auto; try lia. apply IH. lia.
Qed.
Lemma ctx_firstn j : j <= length dirs -> wctx true (firstn j dirs) = extend (Q j) (B j).
Proof.
  intros l. unfold wctx, Q. rewrite length_firstn, Nat.min_l by exact l. rewrite app_assoc, N.cx_snoc, tys_firstn by reflexivity. f_equal. f_equal. f_equal.
  assert (h : forall k, k <= j -> flat_map (fun i => [wtys true (firstn j dirs) i; wtys true (firstn j dirs) i]) (seq 0 k) = flat_map (fun i => [B i; B i]) (seq 0 k)).
  { induction k as [|k IH]; intros lk; [reflexivity|]. rewrite seq_S, !flat_map_app, IH by lia. cbn [flat_map Nat.add]. now rewrite tys_firstn by lia. }
  now apply h.
Qed.
Definition Rl j := fst (wlvl cell true dirs j).
Definition Wl j := snd (wlvl cell true dirs j).
Local Notation low j := (v (4 + 2 * j)). Local Notation high j := (v (5 + 2 * j)).
Lemma R_S j : Rl (S j) = rel (nth j dirs true) (Rl j) (Wl j (low j)) (Wl j (high j)).
Proof. unfold Rl, Wl. cbn [wlvl]. destruct (wlvl cell true dirs j) as [R W]. now destruct (nth j dirs true). Qed.
Lemma W_arrow j t : S j <= length dirs -> nth j dirs true = true -> Wl (S j) t = coh (extend (Q (S j)) (B (S j))) (Rl (S j)) (sub_extend (ids (6 + 2 * j)) t).
Proof.
  intros l d. rewrite R_S. unfold Rl, Wl. cbn [wlvl]. destruct (wlvl cell true dirs j) as [R W]. rewrite d. cbn [fst snd rel]. unfold wcoh. rewrite ctx_firstn by exact l. f_equal.
  rewrite length_firstn, Nat.min_l by exact l. rewrite app_assoc. change ([v 0; v 1; v 2; v 3] ++ map v (seq 4 (2 * S j))) with (map v (seq 0 (4 + 2 * S j))).
  unfold sb. rewrite fold_left_app. fold (sb (map v (seq 0 (4 + 2 * S j)))). rewrite ids_sb. cbn [fold_left]. now replace (4 + 2 * S j) with (6 + 2 * j) by lia.
Qed.
Lemma W_eqv j t : S j <= length dirs -> nth j dirs true = false -> Wl (S j) t =
  ind cell (extend (Q j) (B j)) (B j) (low j) (Rl (S j)) false (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (high j)) t) (refl_ cell (Rl j) (Wl j (low j)))).
Proof. intros l d. rewrite R_S. unfold Rl, Wl. cbn [wlvl]. destruct (wlvl cell true dirs j) as [R W]. rewrite d. cbn [fst snd rel]. now rewrite ctx_firstn by lia. Qed.
Lemma low_at j : lookup (Q (S j)) (4 + 2 * j) = Some (B j).
Proof. rewrite Q_S, <- (Q_len j). apply lookup_wk, lookup_last. Qed.
Lemma high_at j : lookup (Q (S j)) (5 + 2 * j) = Some (B j).
Proof. rewrite Q_S. change (5 + 2 * j) with (S (4 + 2 * j)). rewrite <- (Q_len j). apply (lookup_last (extend (Q j) (B j))). Qed.
Lemma Q_grows j : grows (Q j) (Q (S j)). Proof. intros i A h. rewrite Q_S. now apply lookup_wk, lookup_wk. Qed.

(* 2. The supports, at levels of → *)
Record plain_level j : Prop := {
  p_all : all_arrows (Rl j) = true;
  p_B : pure_ty (B j) = true /\ plain_ty (B j) = W.wd_ty j;
  p_Q : pure_ctx (extend (Q j) (B j)) = true /\ plain_ctx (extend (Q j) (B j)) = W.wd j;
  p_R : pure_ty (Rl j) = true /\ W.over_wy (plain_ty (Rl j)) /\ CaTTExp.Syntax.dim _ (plain_ty (Rl j)) = S j /\ GraySupport.type_support (plain_ty (Rl j)) = W.below j;
  p_W : forall i, pure_tm (Wl j (v i)) = true /\ GraySupport.top_support (plain_tm (Wl j (v i))) = [[2; i]] }.
Lemma plain_ids n : plain_sub (@ids K n) = CaTTExp.Syntax.id_sub_n _ n. Proof. induction n as [|n IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma pure_ids n : pure_sub (@ids K n) = true. Proof. induction n as [|n IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma plain_levels j : j <= length dirs -> (forall i, i < j -> nth i dirs true = true) -> plain_level j.
Proof.
  induction j as [|j IH]; intros l all.
  - split; repeat split; reflexivity.
  - specialize (IH ltac:(lia) ltac:(intros; apply all; lia)). destruct IH as [a [b1 b2] [q1 q2] (r1 & r2 & r3 & r4) w]. pose proof (all j ltac:(lia)) as d.
    destruct (w (4 + 2 * j)) as [wl1 wl2], (w (5 + 2 * j)) as [wh1 wh2].
    assert (B' : B (S j) = arr (B j) (low j) (high j)) by (cbn [wtys]; now rewrite d).
    assert (pB : pure_ty (B (S j)) = true /\ plain_ty (B (S j)) = W.wd_ty (S j)) by (rewrite B'; cbn [pure_ty pure_tm plain_ty plain_tm W.wd_ty]; rewrite b1, b2; now split).
    assert (pQ : pure_ctx (extend (Q (S j)) (B (S j))) = true /\ plain_ctx (extend (Q (S j)) (B (S j))) = W.wd (S j)).
    { rewrite Q_S. cbn [pure_ctx plain_ctx] in *. rewrite q1, b1, (proj1 pB), q2, b2, (proj2 pB). split; [reflexivity|]. cbn [W.wd W.wd_ty]. unfold StrictHomIndex.add_pair. rewrite W.wd_len. reflexivity. }
    assert (R' : Rl (S j) = arr (Rl j) (Wl j (low j)) (Wl j (high j))) by (rewrite R_S, d; reflexivity).
    assert (ns : match plain_ty (Rl j) with CaTTExp.Syntax.star => False | _ => True end) by (unfold W.over_wy in r2; now destruct (plain_ty (Rl j))).
    split; [rewrite R'; exact a|exact pB|exact pQ| |].
    + rewrite R'. cbn [pure_ty plain_ty]. rewrite r1, wl1, wh1. split; [reflexivity|]. cbn [CaTTExp.Syntax.dim]. rewrite r3. split; [|split; [reflexivity|]].
      * unfold W.over_wy in *. cbn [GraySupport.endpoints]. now destruct (plain_ty (Rl j)).
      * cbn [GraySupport.type_support W.below]. rewrite <- r4, wl2, wh2. now destruct (plain_ty (Rl j)).
    + intros i. rewrite W_arrow by (exact l || exact d). split.
      * cbn [pure_tm pure_sub]. now rewrite pure_ids.
      * cbn [plain_tm]. rewrite (proj2 pQ), R'. cbn [plain_ty plain_sub plain_tm].
        rewrite W.whisker_top by (exact r4 || exact wl2 || (rewrite r2; discriminate)). rewrite plain_ids. cbn [GraySupport.sub_tops]. unfold GraySupport.image_support. cbn [flat_map GraySupport.image_tuple].
        rewrite app_nth1 by (rewrite DesUnits.tops_length; lia). rewrite DesUnits.tops_ids by lia. rewrite app_nth2 by (rewrite DesUnits.tops_length; lia). rewrite DesUnits.tops_length. replace (4 + 2 * S j - (6 + 2 * j)) with 0 by lia. reflexivity.
Qed.

(* 3. The levels are typed *)
Lemma fix_ty n s (A : Ty K) : (forall i, i < n -> sub_lookup s i = v i) -> ty_in n A = true -> subst_ty A s = A.
Proof. intros h i. rewrite (proj1 (agree_in n s (ids n) ltac:(intros; rewrite ids_lookup; auto)) A i). apply (subst_ids n). Qed.
Lemma ind_subst P C a A s r : subst_tm (ind cell P C a A false s) r = ind cell P C a A false (compose s r).
Proof. unfold ind, via. now destruct (contraction cell _ _) as [[[? ?] ?]|]. Qed.
Lemma ids_ok (E F : Ctx K) n : ok_ctx E -> grows E F -> len E = n -> ok_sub F (ids n) E. Proof. intros w g <-. now apply ids_into. Qed.
Lemma R_scope j : j <= length dirs -> ty_in (4 + 2 * j) (Rl j) = true. Proof. intros l. exact (proj1 (wlvl_scope cell true dirs j l)). Qed.
Lemma B_scope j : ty_in (4 + 2 * j) (B j) = true. Proof. apply N.wtys_in. Qed.
Record typed_level j : Type := {
  t_Q : ok_ctx (Q j); t_B : ok_ty (Q j) (B j); t_R : ok_ty (Q j) (Rl j); t_last : last_gaps (B j) = true /\ last_gaps (Rl j) = true;
  t_W : forall D t, ok_ctx D -> grows (Q j) D -> ok_tm D t (B j) -> ok_tm D (Wl j t) (Rl j);
  t_subst : forall t s, (forall i, i < 4 + 2 * j -> sub_lookup s i = v i) -> subst_tm (Wl j t) s = Wl j (subst_tm t s) }.
Lemma pure_has (A : Ty K) : pure_ty A = true -> has_arrows A = true. Proof. destruct A as [|? ? ? []|]; cbn; auto; discriminate. Qed.
Lemma rel_ok G d A a b : (d = true -> has_arrows A = true) -> ok_ty G A -> ok_tm G a A -> ok_tm G b A -> ok_ty G (rel d A a b).
Proof. intros h o p q. destruct d; constructor; auto. Qed.
Lemma level_zero : typed_level 0.
Proof.
  assert (q : ok_ctx (Q 0)) by (repeat constructor).
  split; [exact q|repeat constructor|repeat constructor|now split| |].
  - intros D t w g dt. change (Wl 0 t) with (@comp K (v 0) (v 1) (v 2) (v 3) t). unfold comp, composition.
    match goal with |- ok_tm D (coh ?E ?A ?s) _ => change (ok_tm D (coh E A s) (subst_ty A s)) end. destruct sides as (s1 & s2 & s3).
    constructor; [now rewrite s1|reflexivity|reflexivity|now rewrite s2, s3|repeat constructor|repeat constructor|].
    repeat (constructor; [|first [apply ok_var; apply g; reflexivity|exact dt]]). constructor.
  - intros t s h. change (Wl 0) with (@comp K (v 0) (v 1) (v 2) (v 3)). unfold comp, composition. cbn [subst_tm compose]. now rewrite !h by lia.
Qed.
Lemma level_step j : S j <= length dirs -> typed_level j -> typed_level (S j).
Proof.
  intros l [q b r [lb lr] w sw]. set (d := nth j dirs true).
  assert (qB : ok_ctx (extend (Q j) (B j))) by now constructor.
  assert (q' : ok_ctx (Q (S j))) by (rewrite Q_S; constructor; [exact qB|now apply wk_ty]).
  assert (lo : ok_tm (Q (S j)) (low j) (B j)) by (constructor; apply low_at). assert (hi : ok_tm (Q (S j)) (high j) (B j)) by (constructor; apply high_at).
  assert (all : d = true -> forall i, i < j -> nth i dirs true = true) by (intros e i ij; exact (N.upright_before dirs i j up ij ltac:(lia) e)).
  assert (pl : d = true -> plain_level j) by (intros e; apply plain_levels; [lia|now apply all]).
  assert (b' : ok_ty (Q (S j)) (B (S j))).
  { change (B (S j)) with (rel d (B j) (low j) (high j)). apply rel_ok; auto; [intros e; apply pure_has, (p_B _ (pl e))|exact (grown_ty _ _ _ q (Q_grows j) b)]. }
  assert (r' : ok_ty (Q (S j)) (Rl (S j))).
  { rewrite R_S. fold d. apply rel_ok; [intros e; apply pure_has, (p_R _ (pl e))|exact (grown_ty _ _ _ q (Q_grows j) r)|apply w; auto using Q_grows..]. }
  assert (l' : last_gaps (B (S j)) = true /\ last_gaps (Rl (S j)) = true).
  { rewrite R_S. change (B (S j)) with (rel d (B j) (low j) (high j)). fold d. unfold rel. destruct d; cbn [last_gaps]; now rewrite lb, lr. }
  assert (len' : len (Q (S j)) = 6 + 2 * j) by (rewrite Q_len; lia).
  pose proof (R_scope (S j) l) as iR. replace (4 + 2 * S j) with (6 + 2 * j) in iR by lia. pose proof (B_scope (S j)) as iB. replace (4 + 2 * S j) with (6 + 2 * j) in iB by lia.
  split; auto.
  - intros D t wD g dt. destruct d eqn:ed.
    + rewrite W_arrow by assumption. set (s := sub_extend (ids (6 + 2 * j)) t).
      assert (fs : forall i, i < 6 + 2 * j -> sub_lookup s i = v i).
      { intros i ii. unfold s. cbn [sub_lookup]. rewrite ids_len. destruct (Nat.eqb_spec i (6 + 2 * j)); [lia|apply ids_lookup]. }
      rewrite <- (fix_ty _ s _ fs iR) at 2. rewrite R_S. fold d. rewrite ed. cbn [rel]. destruct sides as (s1 & s2 & s3).
      pose proof (plain_levels (S j) l ltac:(intros i ii; destruct (Nat.eq_dec i j) as [->|]; [exact ed|apply all; auto; lia])) as [_ _ [p1 p2] (p3 & _) _].
      destruct (pl eq_refl) as [_ _ _ (_ & e1 & e2 & e3) tops]. rewrite R_S in p3. fold d in p3. rewrite ed in p3.
      constructor.
      * rewrite s1. unfold is_pasting. rewrite p2. apply PastingCheck.check_pasting_complete, W.wd_pasting.
      * exact p1.
      * exact p3.
      * rewrite s2, s3. unfold gray_coherence, gray_operation. rewrite p2. apply W.whisker_side; auto; apply tops.
      * now constructor.
      * apply wk_ty; [exact q'|]. rewrite R_S in r'. fold d in r'. rewrite ed in r'. exact r'.
      * constructor; [exact (ids_ok _ _ _ q' g len')|]. rewrite <- len'. now rewrite (proj1 (subst_ids _)).
    + rewrite W_eqv by assumption. set (s := sub_extend _ (refl_ cell _ _)).
      assert (fs : forall i, i < 6 + 2 * j -> sub_lookup s i = v i).
      { intros i ii. unfold s. cbn [sub_lookup sub_len]. rewrite ids_len. destruct (Nat.eqb_spec i (S (S (5 + 2 * j)))); [lia|]. destruct (Nat.eqb_spec i (S (5 + 2 * j))); [lia|].
        destruct (Nat.eqb_spec i (5 + 2 * j)) as [->|]; [reflexivity|apply ids_lookup]. }
      rewrite <- (fix_ty _ s _ fs iR) at 2.
      set (P := extend (Q j) (B j)). assert (lP : len P = 5 + 2 * j) by (unfold P; cbn [len]; rewrite Q_len; lia).
      assert (bP : ok_ty P (B j)) by now apply wk_ty. assert (aP : ok_tm P (low j) (B j)) by (constructor; unfold P; rewrite <- (Q_len j); apply lookup_last).
      assert (sA : is_star (Rl (S j)) = false) by (rewrite R_S; fold d; now rewrite ed).
      assert (dA : ok_ty (motive_ctx P (B j) (low j)) (Rl (S j))).
      { unfold motive_ctx, P. rewrite <- Q_S. apply wk_ty; [exact q'|exact r']. }
      destruct l' as [_ lA].
      apply (ind_ok cell T rows name_refl P (B j) (low j) (Rl (S j)) qB bP aP sA dA (refl_ok cell T rows name_refl P (B j) (low j) qB bP lb aP) (pattern_any cell T rows name_refl _ _ sA dA lA) lA).
      assert (gP : grows P D) by (intros i A h; apply g; rewrite Q_S; now apply lookup_wk).
      assert (gQ : grows (Q j) D) by (intros i A h; now apply g, Q_grows).
      assert (iBj : ty_in (5 + 2 * j) (B j) = true) by (apply (proj1 (in_more (4 + 2 * j) (5 + 2 * j) ltac:(lia))), B_scope).
      assert (loD : ok_tm D (low j) (B j)) by (constructor; apply g, low_at). assert (hiD : ok_tm D (high j) (B j)) by (constructor; apply g, high_at).
      unfold ind_ctx, motive_ctx, s. constructor; [constructor; [constructor; [exact (ids_ok _ _ _ qB gP lP)|]|]|].
      * rewrite (fix_ty (5 + 2 * j)); [exact hiD|intros; apply ids_lookup|exact iBj].
      * cbn [subst_ty]. rewrite (fix_ty (5 + 2 * j) _ _) by (exact iBj || (intros i ii; cbn [sub_lookup]; rewrite ids_len; destruct (Nat.eqb_spec i (5 + 2 * j)); [lia|apply ids_lookup])).
        rewrite lP. cbn [subst_tm sub_lookup]. rewrite ids_len, Nat.eqb_refl. destruct (Nat.eqb_spec (4 + 2 * j) (5 + 2 * j)); [lia|]. rewrite ids_lookup.
        change (B (S j)) with (rel d (B j) (low j) (high j)) in dt. rewrite ed in dt. exact dt.
      * assert (e : subst_ty (Rl (S j)) (start cell P (B j) (low j)) = eqv (Rl j) (Wl j (low j)) (Wl j (low j))).
        { rewrite R_S. fold d. rewrite ed. cbn [rel subst_ty]. set (z := start cell P (B j) (low j)).
          assert (fz : forall i, i < 4 + 2 * j -> sub_lookup z i = v i).
          { intros i ii. unfold z, start. cbn [sub_lookup sub_len]. rewrite ids_len, lP. destruct (Nat.eqb_spec i (S (5 + 2 * j))); [lia|]. destruct (Nat.eqb_spec i (5 + 2 * j)); [lia|apply ids_lookup]. }
          rewrite (fix_ty _ z _ fz (R_scope j ltac:(lia))), !sw by exact fz. f_equal; f_equal; unfold z, start; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len, lP;
            [destruct (Nat.eqb_spec (4 + 2 * j) (S (5 + 2 * j))); [lia|]; destruct (Nat.eqb_spec (4 + 2 * j) (5 + 2 * j)); [lia|apply ids_lookup]
            |destruct (Nat.eqb_spec (5 + 2 * j) (S (5 + 2 * j))); [lia|]; now rewrite Nat.eqb_refl]. }
        rewrite e, (fix_ty (6 + 2 * j)).
        -- apply (refl_ok cell T rows name_refl); [exact wD|exact (grown_ty _ _ _ q gQ r)|exact lr|now apply w].
        -- intros i ii. cbn [sub_lookup sub_len]. rewrite ids_len. destruct (Nat.eqb_spec i (S (5 + 2 * j))); [lia|]. destruct (Nat.eqb_spec i (5 + 2 * j)) as [->|]; [reflexivity|apply ids_lookup].
        -- rewrite R_S in iR. fold d in iR. rewrite ed in iR. cbn [rel ty_in] in *. apply andb_true_iff in iR as [i1 i2]. apply andb_true_iff in i2 as [i2 _]. now rewrite i1, i2.
  - intros t s h. assert (h' : forall i, i < 6 + 2 * j -> sub_lookup s i = v i) by (intros; apply h; lia). destruct d eqn:ed.
    + rewrite !W_arrow by assumption. cbn [subst_tm compose]. now rewrite ids_keep.
    + rewrite !W_eqv by assumption. rewrite ind_subst. cbn [compose subst_tm]. rewrite ids_keep, h' by (intros; try apply h'; lia).
      rewrite refl_subst by exact (typed_lists T _ _ r). rewrite (fix_ty (4 + 2 * j) s _), sw by (try (apply R_scope; lia); intros; apply h'; lia). cbn [subst_tm]. now rewrite h' by lia.
Qed.
Theorem level j : j <= length dirs -> typed_level j.
Proof. induction j as [|j IH]; intros l; [exact level_zero|]. apply level_step; [exact l|apply IH; lia]. Qed.
End Dirs.

(* 4. At arguments. ds are the levels below a cell between maps x → y, lowest first (Core/Structures.v, [tower]) *)
Implicit Types (ds : list (bool * Tm K * Tm K)).
Fixpoint tow_ (B : Ty K) ds : Ty K := match ds with [] => B | (d, a, b) :: ds => tow_ (rel d B a b) ds end.
Definition tow x y ds : Ty K := tow_ (arr star x y) ds.
Lemma tow_snoc x y ds d a b : tow x y (ds ++ [(d, a, b)]) = rel d (tow x y ds) a b.
Proof. unfold tow. generalize (arr star x y). induction ds as [|[[d' a'] b'] ds IH]; intros B; [reflexivity|]. apply IH. Qed.
Lemma tower_tow (A : Ty K) : forall ds Sr Tg, tower A = Some (ds, Sr, Tg) -> A = tow Sr Tg ds.
Proof.
  induction A as [|B IH u w [|g]|B IH u w]; intros ds Sr Tg h; [discriminate| |rewrite N.tower_gap in h; discriminate|].
  - assert (B = star \/ B <> star) as [->|nb] by (destruct B; [now left|right; discriminate..]); [now injection h as <- <- <-|].
    rewrite N.tower_arr_ in h by exact nb. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- <- <-. now rewrite tow_snoc, <- (IH _ _ _ eq_refl).
  - cbn [tower] in h. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- <- <-. now rewrite tow_snoc, <- (IH _ _ _ eq_refl).
Qed.
Lemma wtys_more (l l' : list bool) j : j <= length l -> @wtys K true (l ++ l') j = wtys true l j.
Proof. induction j as [|j IH]; intros h; [reflexivity|]. cbn [wtys]. rewrite IH by lia. now rewrite app_nth1 by lia. Qed.
Lemma Q_more (l l' : list bool) j : j <= S (length l) -> Q (l ++ l') j = Q l j.
Proof. induction j as [|j IH]; intros h; [reflexivity|]. rewrite !Q_S, IH, wtys_more by lia. reflexivity. Qed.
Lemma wlvl_more (l l' : list bool) j : j <= length l -> wlvl cell true (l ++ l') j = wlvl cell true l j.
Proof.
  induction j as [|j IH]; intros h; [reflexivity|]. cbn [wlvl]. rewrite IH, wtys_more, app_nth1, !firstn_app by lia.
  replace (S j - length l) with 0 by lia. replace (j - length l) with 0 by lia. cbn [firstn]. now rewrite !app_nil_r.
Qed.
Lemma dirs_snoc ds d a b : dirs_of (ds ++ [(d, a, b)]) = dirs_of ds ++ [d]. Proof. unfold dirs_of. now rewrite map_app. Qed.
Lemma ends_snoc ds d (a b : Tm K) : ends_of (ds ++ [(d, a, b)]) = ends_of ds ++ [(a, b)]. Proof. unfold ends_of. now rewrite map_app. Qed.
Lemma dirs_length ds : length (dirs_of ds) = length ds. Proof. apply length_map. Qed.
Section Arguments.
Context (w x h y : Tm K).
Definition points ds : list (Tm K) := [w; x; h; y] ++ flat_map (fun '(a, b) => [a; b]) (ends_of ds).
Lemma points_snoc ds d a b : points (ds ++ [(d, a, b)]) = (points ds ++ [a]) ++ [b].
Proof. unfold points. rewrite ends_snoc, flat_map_app, <- !app_assoc. reflexivity. Qed.
Lemma points_length ds : length (points ds) = 4 + 2 * length ds.
Proof. unfold points. rewrite length_app, pairs_length. unfold ends_of. now rewrite length_map. Qed.
Lemma sb_snoc (l : list (Tm K)) t : sb (l ++ [t]) = sub_extend (sb l) t. Proof. unfold sb. now rewrite fold_left_app. Qed.
Definition result_ ds : Ty K := subst_ty (Rl (dirs_of ds) (length ds)) (sb (points ds)).
Definition act ds c : Tm K := whiskN cell (dirs_of ds) w x h y (ends_of ds) c.
Lemma act_eq ds c : act ds c = subst_tm (Wl (dirs_of ds) (length ds) (v (4 + 2 * length ds))) (sb (points ds ++ [c])).
Proof. unfold act, whiskN, whisk_at. rewrite dirs_length. unfold points. now rewrite <- app_assoc. Qed.
Lemma tys_points ds : subst_ty (wtys true (dirs_of ds) (length ds)) (sb (points ds)) = tow x y ds.
Proof.
  induction ds as [|[[d a] b] ds IH] using rev_ind; [reflexivity|]. rewrite tow_snoc, <- IH, dirs_snoc, length_app, Nat.add_1_r. cbn [wtys].
  rewrite wtys_more by now rewrite dirs_length. rewrite app_nth2, dirs_length, Nat.sub_diag by (rewrite dirs_length; lia). cbn [nth].
  assert (i : ty_in (length (points ds)) (@wtys K true (dirs_of ds) (length ds)) = true) by (rewrite points_length; apply B_scope).
  assert (e1 : subst_ty (wtys true (dirs_of ds) (length ds)) (sb (points (ds ++ [(d, a, b)]))) = subst_ty (wtys true (dirs_of ds) (length ds)) (sb (points ds))).
  { rewrite points_snoc, !sb_snoc, !(proj1 unused); try reflexivity; cbn [sub_len]; rewrite ?N.sb_len; [exact i|exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ i)]. }
  assert (e2 : sub_lookup (sb (points (ds ++ [(d, a, b)]))) (4 + 2 * length ds) = a /\ sub_lookup (sb (points (ds ++ [(d, a, b)]))) (5 + 2 * length ds) = b).
  { rewrite points_snoc, !sb_snoc. cbn [sub_lookup sub_len]. rewrite N.sb_len, points_length. split.
    - destruct (Nat.eqb_spec (4 + 2 * length ds) (S (4 + 2 * length ds))); [lia|]. now rewrite Nat.eqb_refl.
    - now rewrite Nat.eqb_refl. }
  destruct e2 as [ea eb]. unfold rel. destruct d; cbn [subst_ty subst_tm]; now rewrite e1, ea, eb.
Qed.
Lemma result_snoc ds d a b : upright (dirs_of ds) = true -> result_ (ds ++ [(d, a, b)]) = rel d (result_ ds) (act ds a) (act ds b).
Proof.
  intros up. set (n := length ds). assert (ln : n <= length (dirs_of ds)) by (rewrite dirs_length; reflexivity).
  destruct (level (dirs_of ds) up n ln) as [_ _ _ _ _ sw]. pose proof (R_scope (dirs_of ds) n ln) as iR.
  destruct (wlvl_scope cell true (dirs_of ds) n ln) as [_ iW]. fold (Wl (dirs_of ds) n) in iW.
  unfold result_. rewrite dirs_snoc, length_app, Nat.add_1_r. fold n. rewrite R_S. unfold Rl, Wl. rewrite wlvl_more by exact ln. fold (Rl (dirs_of ds) n) (Wl (dirs_of ds) n).
  rewrite app_nth2, dirs_length by (rewrite dirs_length; unfold n; lia). unfold n at 1. rewrite Nat.sub_diag. cbn [nth]. rewrite !act_eq. fold n.
  assert (L : sub_len (sb (points ds)) = 4 + 2 * n) by now rewrite N.sb_len, points_length.
  assert (e1 : subst_ty (Rl (dirs_of ds) n) (sb (points (ds ++ [(d, a, b)]))) = subst_ty (Rl (dirs_of ds) n) (sb (points ds))).
  { rewrite points_snoc, !sb_snoc, !(proj1 unused); try reflexivity; cbn [sub_len]; rewrite L; [exact iR|exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ iR)]. }
  assert (e2 : subst_tm (Wl (dirs_of ds) n (v (4 + 2 * n))) (sb (points (ds ++ [(d, a, b)]))) = subst_tm (Wl (dirs_of ds) n (v (4 + 2 * n))) (sb (points ds ++ [a]))).
  { rewrite points_snoc, !sb_snoc. apply (proj1 (proj2 unused)). cbn [sub_len]. rewrite L. apply iW; [lia|apply Nat.ltb_lt; lia]. }
  assert (e3 : subst_tm (Wl (dirs_of ds) n (v (5 + 2 * n))) (sb (points (ds ++ [(d, a, b)]))) = subst_tm (Wl (dirs_of ds) n (v (4 + 2 * n))) (sb (points ds ++ [b]))).
  { assert (m : Wl (dirs_of ds) n (v (5 + 2 * n)) = subst_tm (Wl (dirs_of ds) n (v (4 + 2 * n))) (sub_extend (ids (4 + 2 * n)) (v (5 + 2 * n)))).
    { rewrite sw.
      - cbn [subst_tm sub_lookup]. now rewrite ids_len, Nat.eqb_refl.
      - intros i ii. cbn [sub_lookup]. rewrite ids_len. destruct (Nat.eqb_spec i (4 + 2 * n)); [lia|apply ids_lookup]. }
    rewrite m, (proj1 (proj2 assoc)) by (cbn [sub_len]; rewrite ids_len; apply iW; [lia|apply Nat.ltb_lt; lia]). f_equal. rewrite points_snoc, !sb_snoc. cbn [compose subst_tm]. f_equal.
    - rewrite (proj2 (proj2 unused)) by (cbn [sub_len]; rewrite L; apply ids_in; lia). rewrite (proj2 (proj2 unused)) by (rewrite L; apply ids_in; lia). rewrite <- L. apply compose_ids.
    - cbn [sub_lookup sub_len]. rewrite L. now rewrite Nat.eqb_refl. }
  unfold rel. destruct d; cbn [subst_ty]; now rewrite e1, e2, e3.
Qed.
Lemma upright_more (l l' : list bool) : upright (l ++ l') = true -> upright l = true.
Proof. induction l as [|d l IH]; [reflexivity|]. cbn [app upright]. destruct d; [exact IH|]. rewrite forallb_app. now intros [-> _] %andb_true_iff. Qed.
(* [ctype] builds the type level by level; it is the type above *)
Lemma tower_result rest : forall ds, upright (dirs_of (ds ++ rest)) = true -> wtower cell w x (Some h) y ds rest (result_ ds) (act ds) = result_ (ds ++ rest).
Proof.
  induction rest as [|[[d a] b] rest IH]; intros ds up; [now rewrite app_nil_r|]. cbn [wtower].
  replace (ds ++ (d, a, b) :: rest) with ((ds ++ [(d, a, b)]) ++ rest) in * by now rewrite <- app_assoc.
  rewrite <- IH by exact up. rewrite result_snoc; [reflexivity|]. rewrite <- app_assoc in up. unfold dirs_of in up. rewrite map_app in up. exact (upright_more _ _ up).
Qed.
Lemma tower_start ds : upright (dirs_of ds) = true -> wtower cell w x (Some h) y [] ds (arr star w y) (pre w x (Some h) y) = result_ ds.
Proof. intros up. exact (tower_result ds [] up). Qed.
(* The arguments are a point of the context of the levels *)
Lemma points_ok G ds : ok_ctx G -> ok_tm G w star -> ok_tm G h (arr star w x) -> ok_ty G (tow x y ds) -> upright (dirs_of ds) = true -> ok_sub G (sb (points ds)) (Q (dirs_of ds) (length ds)).
Proof.
  intros wG dw dh. rewrite <- (rev_involutive ds). induction (rev ds) as [|[[d a] b] l IH]; cbn [rev]; [|clear ds; set (ds := rev l) in *]; intros dA up.
  - unfold tow in dA. cbn [tow_] in dA. assert (xy : (ok_tm G x star * ok_tm G y star)%type) by (inversion dA; auto). destruct xy. repeat (constructor; [|assumption]). constructor.
  - rewrite tow_snoc in dA. rewrite dirs_snoc in up |- *. specialize (IH ltac:(unfold rel in dA; destruct d; inversion dA; assumption) (upright_more _ _ up)).
    assert (ab : (ok_tm G a (tow x y ds) * ok_tm G b (tow x y ds))%type) by (unfold rel in dA; destruct d; inversion dA; auto). destruct ab as [da db].
    rewrite length_app, Nat.add_1_r, Q_S, points_snoc, !sb_snoc, wtys_more, Q_more by (rewrite dirs_length; auto).
    assert (i : ty_in (sub_len (sb (points ds))) (@wtys K true (dirs_of ds) (length ds)) = true) by (rewrite N.sb_len, points_length; apply B_scope).
    constructor; [constructor; [exact IH|now rewrite tys_points]|]. rewrite (proj1 unused), tys_points by exact i. exact db.
Qed.
Theorem whiskN_typed G ds : ok_ctx G -> ok_tm G w star -> ok_tm G h (arr star w x) -> ok_ty G (tow x y ds) -> upright (dirs_of ds) = true ->
  ok_ty G (wtower cell w x (Some h) y [] ds (arr star w y) (pre w x (Some h) y)) *
  (forall c, ok_tm G c (tow x y ds) -> ok_tm G (whiskN cell (dirs_of ds) w x h y (ends_of ds) c) (wtower cell w x (Some h) y [] ds (arr star w y) (pre w x (Some h) y))).
Proof.
  intros wG dw dh dA up. rewrite tower_start by exact up. pose proof (points_ok G ds wG dw dh dA up) as p.
  assert (ln : length ds <= length (dirs_of ds)) by now rewrite dirs_length. destruct (level (dirs_of ds) up (length ds) ln) as [q b r _ wt _].
  split; [exact (ty_subst K T _ _ _ p (ctx_scope K T _ q) _ r)|]. intros c dc. change (ok_tm G (act ds c) (result_ ds)). rewrite act_eq, sb_snoc.
  assert (qB : ok_ctx (extend (Q (dirs_of ds) (length ds)) (wtys true (dirs_of ds) (length ds)))) by now constructor.
  assert (p' : ok_sub G (sub_extend (sb (points ds)) c) (extend (Q (dirs_of ds) (length ds)) (wtys true (dirs_of ds) (length ds)))) by (constructor; [exact p|now rewrite tys_points]).
  assert (t : ok_tm (extend (Q (dirs_of ds) (length ds)) (wtys true (dirs_of ds) (length ds))) (Wl (dirs_of ds) (length ds) (v (4 + 2 * length ds))) (Rl (dirs_of ds) (length ds))).
  { apply wt; [exact qB|intros i A f; now apply lookup_wk|]. constructor. rewrite <- (Q_len (dirs_of ds)). apply lookup_last. }
  pose proof (tm_subst K T _ _ _ p' (ctx_scope K T _ qB) _ _ t) as m. rewrite (proj1 unused) in m; [exact m|]. rewrite N.sb_len, points_length. exact (R_scope _ _ ln).
Qed.
End Arguments.
End Typed.
Print Assumptions whiskN_typed.
