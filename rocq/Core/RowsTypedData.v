(* The kernel's rows for a first signature that shows data (Core/StructuresGrpd.v, [grpd_rows]) are well typed, for every
   signature without list sources: (form), (gen), (lift) at a carrier and at any other entry, (unit) and (unit-β). A last
   signature shows no data, and (nat) has no row at such an index, so these are all the rows there.

   E = E₀ ++ D, with D the data. A morphism has components only at the entries of E₀, so it is a morphism of E₀ whose two
   points come from points of E ([ends_over_d]). Core/MorphismTyped.v, used at E₀, therefore gives the types of the
   components. What is new is that the generic structure υ gives its own data, over all of E ([gen_part_d]), and that the rows
   compute the component types from E while the induction has them from E₀ ([ent_cell_d], by [comp_ty_prefix]).

   As in Core/RowsTyped.v what is left to check at a use is that E is well formed, the premises of the frame, and that the
   displayed type C is a type. Kernel: [kernel_data_typed]. By [all_rows], this
   theorem and those of Core/RowsTyped.v take in every row that the kernel has for a structure. Examples: Core/RowsTypedExamples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax GraySupport PastingCheck.
From CaTTExp Require Core.StructuresNatural Core.BrepNatural Core.Desc Core.LastEntries.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.ContractInduction Core.Contract Core.ContractDeep Core.Brep Core.Telescope Core.Multimap Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresSubst Core.StructuresPrefix Core.WhiskerTyped Core.Kernel Core.KernelDual Core.GrpdNatural Core.MorphismTyped Core.RowsTyped.
Import ListNotations.
Module N := Core.StructuresNatural.
Module TS := CaTTExp.Core.Subst.

Section Data.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (mm : Multimap.mm_name -> K) (T : table K).
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation same := (same_name K T).
Hypothesis rule : forall b ix r, st_rows st cell same mm b ix = Some r -> term_rows K T (st b) ix = Some r.
Hypothesis drule : forall b ix r, grpd_rows st cell same mm b ix = Some r -> term_rows K T (st b) ix = Some r.
Let sound := same_name_sound K T.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).
Context (q : nat) (E0 D : Ctx K).
Local Notation E := (app_ctx E0 D). Local Notation E_ j := (Brep.take j E). Local Notation n := (len E). Local Notation n0 := (len E0).
Hypothesis wE : ok_ctx E. Hypothesis sg : any_signature st same mm q E0 = true. Hypothesis act : all_act st cell mm T q E0.
Hypothesis okd : data_ok st cell same mm true q E0 D = true.
Hypothesis plain : forall j, n0 <= j -> lookup E j <> Some star.
Local Notation Ty0 := (comp_ty st cell same mm q E0). Local Notation mor0 := (mor st cell mm T q E0).
Local Notation sx := (d_ctx E0 [] (d_ctx D [] d_nil)).
Local Notation gs := (gen_sub st true q sx E). Local Notation gen := (gen_term st true q sx E).
Local Notation lift := (fun k => at_head st s_lift true q k sx (ids n)). Local Notation lcell := (fun k => at_head st s_lift_cell true q k sx (ids n)).
Local Notation u := (@uh K E q). Local Notation U k := (at_head st s_form true q k sx (ids q)).

Lemma n_is : n = n0 + len D. Proof. apply LastEntries.len_app. Qed.
Lemma q0 : q <= n0. Proof. unfold any_signature in sg. apply andb_true_iff in sg as [l _]. now apply Nat.leb_le. Qed.
Lemma qn : q <= n. Proof. pose proof q0. pose proof n_is. lia. Qed.
Lemma take_E0 : E_ n0 = E0.
Proof.
  clear. induction D as [|D' IH A]; cbn [app_ctx]; [now apply N.take_all|]. pose proof (LastEntries.len_app E0 D'). cbn [Brep.take len].
  destruct (Nat.leb_spec (S (len (app_ctx E0 D'))) (len E0)); [lia|exact IH].
Qed.
Lemma wE0 : ok_ctx E0. Proof. rewrite <- take_E0. exact (wEj T E wE n0). Qed.
Lemma low_entry k : k < n0 -> lookup E k = lookup E0 k. Proof. apply LastEntries.lookup_app. Qed.
Lemma good_at0 j : q <= j <= n0 -> good st cell mm T q E0 j. Proof. exact (good_all st cell mm T sides (nat_rule st cell mm T rule) q E0 wE0 sg act j). Qed.
Lemma star_low k : lookup E k = Some star -> k < n0. Proof. intros l. destruct (Nat.lt_ge_cases k n0) as [h|h]; [exact h|destruct (plain k h l)]. Qed.
Lemma star_dec_ (A : Ty K) : {A = star} + {A <> star}. Proof. destruct A; [now left|right; discriminate..]. Qed.
Lemma E_id_d : ok_sub E (ids n) E. Proof. apply ids_into; [intros i A h; exact h|exact wE]. Qed.

(* 1. The generic structure: its carriers, operations and cells, and its data *)
Lemma gen_look_d k : q <= k < n -> sub_lookup gs k = gen k.
Proof. intros l. unfold gen_sub. replace k with (sub_len (@ids K q) + (k - q)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. f_equal. lia. Qed.
Lemma gen_low_d k : k < q -> sub_lookup gs k = v k.
Proof. intros l. unfold gen_sub. rewrite look_old by (rewrite ids_len; lia). apply ids_lookup. Qed.
Lemma gen_part_d m : m <= n - q -> ok_sub (E_ q) (fold_left (fun s j => sub_extend s (gen j)) (seq q m) (ids q)) (E_ (q + m)).
Proof.
  pose proof qn as qE. induction m as [|m IH]; intros l; [rewrite Nat.add_0_r; apply (more_entries T E wE); lia|]. specialize (IH ltac:(lia)). rewrite seq_S, fold_left_app. cbn [fold_left].
  set (p := fold_left _ (seq q m) (ids q)) in *. set (k := q + m) in *. replace (q + S m) with (S k) by (unfold k; lia).
  destruct (lookup E k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E k ltac:(unfold k; lia) lk)]. rewrite (Core.Desc.take_next _ _ _ lk). constructor; [exact IH|].
  pose proof (entry_ty T E wE k A lk) as dA. pose proof (ty_subst K T _ _ _ IH (ctx_scope K T _ (wEj T E wE k)) _ dA) as dB.
  assert (qk : Nat.leb q k = true) by (apply Nat.leb_le; unfold k; lia).
  destruct (star_dec_ A) as [->|ns].
  - unfold gen_term. rewrite lk. cbn [subst_ty]. unfold at_head. change star with (subst_ty (@star K) (ids q)).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] (E_ q) star)).
    + apply drule. unfold grpd_rows. cbn [s_kind s_first s_q s_i]. rewrite okd. cbv zeta. unfold sort_entry. now rewrite <- low_entry, lk, qk by now apply star_low.
    + constructor; [constructor; [apply (wEj T E wE)|constructor]|constructor; [now constructor|constructor]].
    + apply (more_entries T E wE); lia.
  - assert (e : subst_ty A p = subst_ty A gs).
    { assert (low_ : forall i, i < k -> sub_lookup p i = sub_lookup gs i).
      { intros i il. unfold gen_sub. replace (n - q) with (m + (n - q - m)) by lia. rewrite seq_app, fold_left_app. fold p. rewrite look_old; [reflexivity|].
        unfold p. rewrite N.fold_sub_len, ids_len, length_seq. exact il. }
      exact (proj1 (agree_in k _ _ low_) A (entry_in T E wE k A lk)). }
    replace (gen k) with (at_head st s_gen true q k sx (ids q)) by (unfold gen_term; rewrite lk; now destruct A). unfold at_head. rewrite <- (proj1 (subst_ids q) (subst_ty A p)).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] (E_ q) (subst_ty A p))).
    + apply drule. unfold grpd_rows. cbn [s_kind s_first s_q s_i]. rewrite okd. cbv zeta. rewrite lk. unfold op_entry. rewrite lk, qk, <- e. now destruct A.
    + constructor; [constructor; [apply (wEj T E wE)|exact dB]|constructor; [now constructor|constructor]].
    + apply (more_entries T E wE); lia.
Qed.
Lemma gen_point_d : ok_sub (E_ q) gs E.
Proof. pose proof (gen_part_d (n - q) (le_n _)) as h. pose proof qn. replace (q + (n - q)) with n in h by lia. now rewrite (N.take_all n E) in h by lia. Qed.
Lemma gen_in_E_d : ok_sub E gs E.
Proof. eapply sub_grown; [exact (wEj T E wE q)|apply grows_take|exact gen_point_d|exact wE]. Qed.

(* 2. Morphisms from the generic structure to τ: morphisms of E₀ *)
Local Notation src0 := (compose (ids n0) gs).
Lemma low0 s : ok_sub E s E -> ok_sub E (compose (ids n0) s) (Brep.take n0 E0).
Proof.
  intros d. pose proof n_is. rewrite (N.take_all n0 E0) by lia. pose proof (first_sub T E wE E n s n0 ltac:(rewrite (N.take_all n E) by lia; exact d) ltac:(lia) ltac:(lia)) as h.
  now rewrite take_E0 in h.
Qed.
Lemma low_ids : compose (ids n0) (ids n) = @ids K n0.
Proof.
  pose proof n_is. apply sub_ext; [now rewrite Core.Syntax.compose_len, !ids_len|]. intros i l. rewrite ids_len in l. now rewrite first_look, !ids_lookup by exact l.
Qed.
Lemma Ty_src k A hm hc : q <= k -> lookup E0 k = Some A -> Ty0 k A src0 (ids n0) hm hc = Ty0 k A gs (ids n0) hm hc.
Proof. intros qk lk. pose proof (lookup_below _ _ _ lk). apply (Ty_agree st cell mm T q E0 wE0); auto. intros i l. apply first_look. lia. Qed.
Lemma ends_over_d F j hm hc : ok_ctx F -> grows E F -> q <= j <= n0 ->
  (forall k, q <= k < j -> lookup E0 k = Some star -> ok_tm F (hm k) (arr star (U k) (v k))) ->
  (forall k A, q <= k < j -> lookup E0 k = Some A -> A <> star -> ok_tm F (hc k) (Ty0 k A gs (ids n0) hm hc)) -> mor0 F n0 j src0 (ids n0) hm hc.
Proof.
  intros wF gF l a b. pose proof n_is. assert (w' : ok_ctx (Brep.take n0 E0)) by (rewrite N.take_all by lia; exact wE0). constructor; auto; try lia.
  - apply (sub_grown T E F); auto. apply low0, gen_in_E_d.
  - apply (sub_grown T E F); auto. rewrite <- low_ids. apply low0, E_id_d.
  - intros i il. rewrite first_look by lia. now apply gen_low_d.
  - intros i il. apply ids_lookup.
  - intros k kl lk. rewrite first_look, gen_look_d, ids_lookup by lia. unfold gen_term. rewrite low_entry, lk by lia. now apply a.
  - intros k A kl lk ns. rewrite Ty_src by (auto; lia). now apply b.
Qed.
Lemma step_typed_d F k A hm hc : ok_ctx F -> q <= k -> lookup E0 k = Some A -> A <> star -> mor0 F n0 k src0 (ids n0) hm hc -> ok_ty F (Ty0 k A gs (ids n0) hm hc).
Proof.
  intros wF qk lk ns m. pose proof (lookup_below _ _ _ lk). rewrite <- Ty_src by assumption. apply (comp_typed st cell mm T sides (nat_rule st cell mm T rule) q E0 wE0 sg F n0 k A src0 (ids n0) hm hc wF lk ns); auto.
  - apply good_at0. lia. - apply act; auto. intros j l. apply good_at0. lia.
Qed.
Lemma star_ty_d F k : ok_ctx F -> grows E F -> q <= k -> lookup E0 k = Some star -> ok_ty F (arr star (U k) (v k)).
Proof.
  intros wF gF qk lk. pose proof (lookup_below _ _ _ lk) as b. pose proof n_is. assert (lE : lookup E k = Some star) by now rewrite low_entry.
  assert (e : U k = sub_lookup gs k) by (rewrite gen_look_d by lia; unfold gen_term; now rewrite lE).
  constructor; [reflexivity|constructor| |constructor; now apply gF]. rewrite e. exact (var_subst K T E F _ (sub_grown T E F _ _ wE gF gen_in_E_d wE) (ctx_scope K T _ wE) k star lE).
Qed.

(* 3. The lift *)
Lemma lift_mor_d j : q <= j <= n0 -> mor0 E n0 j src0 (ids n0) lift lcell.
Proof.
  assert (h : forall i, i <= n0 - q -> mor0 E n0 (q + i) src0 (ids n0) lift lcell); [|intros l; specialize (h (j - q) ltac:(lia)); now replace (q + (j - q)) with j in h by lia].
  pose proof q0 as qE. induction i as [|i IH]; intros l; [apply ends_over_d; auto; try lia; [intros ? ? x; exact x|intros; exfalso; lia..]|]. specialize (IH ltac:(lia)). set (k := q + i) in *.
  replace (q + S i) with (S k) by (unfold k; lia). apply ends_over_d; auto; try (unfold k in *; lia); [intros ? ? x; exact x| |].
  - intros k' kl lk. destruct (Nat.eq_dec k' k) as [->|ne].
    + pose proof (star_ty_d E k wE (fun _ _ x => x) ltac:(lia) lk) as d. set (R := arr star _ _) in *. change (ok_tm E (former (st (mk_st s_lift true q k)) sx (ids n)) R). rewrite <- (proj1 (subst_ids n) R).
      apply (ok_former K T _ _ _ (mk_row [is_ctx E] E R)); [|constructor; [constructor; [exact wE|exact d]|constructor; [now constructor|constructor]]|exact E_id_d].
      apply drule. unfold grpd_rows. cbn [s_kind s_first s_q s_i]. rewrite okd. cbv zeta. unfold sort_entry. rewrite lk, (proj2 (Nat.leb_le q k)) by (unfold k; lia). reflexivity.
    + pose proof (m_hm _ _ _ _ _ _ _ _ _ _ _ _ _ IH k' ltac:(lia) lk) as h. rewrite first_look, gen_look_d, ids_lookup in h by (pose proof n_is; lia). unfold gen_term in h. now rewrite low_entry, lk in h by lia.
  - intros k' A kl lk ns. destruct (Nat.eq_dec k' k) as [->|ne]; [|rewrite <- Ty_src by (auto; lia); apply (m_hc _ _ _ _ _ _ _ _ _ _ _ _ _ IH); [lia|exact lk|exact ns]].
    pose proof (step_typed_d E k A lift lcell wE ltac:(unfold k; lia) lk ns IH) as d. set (R := Ty0 k A gs (ids n0) lift lcell) in *. change (ok_tm E (former (st (mk_st s_lift_cell true q k)) sx (ids n)) R). rewrite <- (proj1 (subst_ids n) R).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] E R)); [|constructor; [constructor; [exact wE|exact d]|constructor; [now constructor|constructor]]|exact E_id_d].
    apply drule. unfold grpd_rows. cbn [s_kind s_first s_q s_i]. rewrite okd. cbv zeta. rewrite lk. unfold op_entry. rewrite lk, (proj2 (Nat.leb_le q k)) by (unfold k; lia). unfold R. destruct A; [contradiction|reflexivity..].
Qed.

(* 4. Γ, τ, h and the point [τ] of it *)
Definition ent_d k : Ty K := match lookup E k with
    | Some star => arr star (U k) (v k)
    | Some A => comp_ty st cell same mm q E k A gs (ids n) u u
    | None => star end.
Definition dctx_part m : Ctx K := fold_left (fun G k => extend G (ent_d k)) (seq q m) E.
Lemma ucx_d_all : ucx_d st cell same mm true q sx E n0 = dctx_part (n0 - q). Proof. reflexivity. Qed.
Lemma dpart_exts m : exts E (dctx_part m). Proof. apply exts_fold. now exists []. Qed.
Lemma ent_look_d m i : i < m -> lookup (dctx_part m) (n + i) = Some (ent_d (q + i)). Proof. intros l. unfold dctx_part. now rewrite ctx_new. Qed.
Lemma ent_star_d k : lookup E0 k = Some star -> ent_d k = arr star (U k) (v k).
Proof. intros lk. unfold ent_d. now rewrite low_entry, lk by exact (lookup_below _ _ _ lk). Qed.
Lemma ent_cell_d k A : q <= k -> lookup E0 k = Some A -> A <> star -> ent_d k = Ty0 k A gs (ids n0) u u.
Proof.
  intros qk lk ns. pose proof (lookup_below _ _ _ lk) as b. pose proof n_is. assert (lE : lookup E k = Some A) by now rewrite low_entry.
  transitivity (comp_ty st cell same mm q E k A gs (ids n) u u); [unfold ent_d; rewrite lE; destruct A; [contradiction|reflexivity..]|].
  rewrite (Ty_same st cell mm T q E wE n0 k A gs gs (ids n) (ids n0) u u u u) by (auto; try lia; intros i il; now rewrite !ids_lookup). now rewrite take_E0.
Qed.
Lemma part_ok_d m : m <= n0 - q -> ok_ctx (dctx_part m) * mor0 (dctx_part m) n0 (q + m) src0 (ids n0) u u.
Proof.
  pose proof q0 as qE. assert (mo : forall m, m <= n0 - q -> ok_ctx (dctx_part m) -> mor0 (dctx_part m) n0 (q + m) src0 (ids n0) u u).
  { intros i l w. apply ends_over_d; auto; try lia; [apply exts_grows, dpart_exts|..].
    - intros k kl lk. constructor. rewrite ent_look_d by lia. f_equal. replace (q + (k - q)) with k by lia. now apply ent_star_d.
    - intros k A kl lk ns. constructor. rewrite ent_look_d by lia. f_equal. replace (q + (k - q)) with k by lia. apply ent_cell_d; auto; lia. }
  intros l. assert (w : ok_ctx (dctx_part m)); [|split; [exact w|now apply mo]]. induction m as [|m IH]; [exact wE|]. specialize (IH ltac:(lia)). pose proof (mo m ltac:(lia) IH) as gm.
  replace (dctx_part (S m)) with (extend (dctx_part m) (ent_d (q + m))) by (unfold dctx_part; now rewrite seq_S, fold_left_app). constructor; [exact IH|].
  set (k := q + m) in *. destruct (lookup E0 k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E0 k ltac:(unfold k; lia) lk)]. destruct (star_dec_ A) as [->|ns].
  - rewrite ent_star_d by exact lk. apply star_ty_d; [exact IH|apply exts_grows, dpart_exts|unfold k; lia|exact lk].
  - rewrite (ent_cell_d k A) by (auto; unfold k; lia). apply step_typed_d; auto. unfold k. lia.
Qed.
Lemma ucx_ok_d : ok_ctx (ucx_d st cell same mm true q sx E n0). Proof. exact (fst (part_ok_d (n0 - q) (le_n _))). Qed.
Lemma lift_low_d i : i < n -> sub_lookup (lift_sub_d st true q sx E n0) i = v i.
Proof. intros l. unfold lift_sub_d. cbv zeta. rewrite look_old by (rewrite ids_len; exact l). apply ids_lookup. Qed.
Theorem lift_point_d : ok_sub E (lift_sub_d st true q sx E n0) (ucx_d st cell same mm true q sx E n0).
Proof.
  rewrite ucx_d_all. unfold lift_sub_d. cbv zeta. set (f := fun k => match lookup E k with Some star => lift k | _ => lcell k end).
  assert (h : forall m, m <= n0 - q -> ok_sub E (fold_left (fun s k => sub_extend s (f k)) (seq q m) (ids n)) (dctx_part m)); [|exact (h _ (le_n _))].
  pose proof q0 as qE. pose proof n_is as nn. pose proof (lift_mor_d n0 ltac:(lia)) as lm. induction m as [|m IH]; intros l; [exact E_id_d|]. specialize (IH ltac:(lia)).
  replace (dctx_part (S m)) with (extend (dctx_part m) (ent_d (q + m))) by (unfold dctx_part; now rewrite seq_S, fold_left_app). rewrite seq_S, fold_left_app. cbn [fold_left].
  set (p := fold_left _ (seq q m) (ids n)) in *. constructor; [exact IH|]. set (k := q + m) in *.
  assert (pl : forall i, i < n -> sub_lookup p i = v i) by (intros i il; unfold p; rewrite look_old by (rewrite ids_len; exact il); apply ids_lookup).
  assert (pu : forall i, q <= i < k -> subst_tm (u i) p = f i).
  { intros i il. unfold uh. cbn [subst_tm]. replace n with (sub_len (@ids K n)) at 1 by apply ids_len. unfold p. rewrite look_new by (unfold k in il; lia). f_equal. lia. }
  assert (fix_ : forall i, i < n -> sub_lookup (compose gs p) i = sub_lookup gs i).
  { intros i il. pose proof (TS.sub_scope _ _ _ _ _ gen_in_E_d) as [si ls]. rewrite lookup_compose by lia. apply (proj1 (proj2 fixes)). intros j ij. apply pl.
    pose proof (lookup_scope gs n i si ltac:(lia)) as h. apply (proj1 (proj2 (vars_below (K := K)))) in h. rewrite Forall_forall in h. now apply h. }
  assert (kn : k < n0) by (unfold k; lia). assert (qk : q <= k) by (unfold k; lia). destruct (lookup E0 k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E0 k kn lk)]. destruct (star_dec_ A) as [->|ns].
  - assert (lE : lookup E k = Some star) by now rewrite low_entry. assert (e : U k = sub_lookup gs k) by (rewrite gen_look_d by lia; unfold gen_term; now rewrite lE).
    rewrite ent_star_d by exact lk. cbn [subst_ty subst_tm]. rewrite e, pl by lia. rewrite <- lookup_compose by (rewrite (sub_length _ _ _ _ gen_in_E_d); lia). rewrite fix_ by lia.
    unfold f. rewrite lE. pose proof (m_hm _ _ _ _ _ _ _ _ _ _ _ _ _ lm k ltac:(lia) lk) as h. now rewrite first_look, ids_lookup in h by lia.
  - rewrite (ent_cell_d k A) by auto. replace (f k) with (lcell k) by (unfold f; rewrite low_entry, lk by exact kn; now destruct A).
    rewrite (comp_ty_subst st cell same mm sound q k E0 A gs (ids n0) u u (ctx_scope K T _ wE0) qk (entry_in T E0 wE0 k A lk) ltac:(rewrite (sub_length _ _ _ _ gen_in_E_d); lia) ltac:(rewrite ids_len; exact kn)
      p f f (fun i il => pl i ltac:(lia)) pu pu).
    rewrite (Ty_agree st cell mm T q E0 wE0 k A (compose gs p) src0 (compose (ids n0) p) (ids n0) f lift f lcell qk lk); [apply (m_hc _ _ _ _ _ _ _ _ _ _ _ _ _ lm); [lia|exact lk|exact ns]|..].
    + intros i il. rewrite fix_, first_look by lia. reflexivity.
    + intros i il. rewrite first_look, pl, ids_lookup by lia. reflexivity.
    + intros i il e. unfold f. now rewrite low_entry, e by lia.
    + intros i il e. unfold f. rewrite low_entry by lia. destruct (lookup E0 i) as [[| |]|]; congruence.
Qed.

(* 5. The rows *)
Theorem data_rows_typed k i rest r : (forall g d, rest <> d_sub g d) -> grpd_rows st cell same mm (mk_st k true q i) (d_ctx E0 [] (d_ctx D [] rest)) = Some r ->
  (forall G g prem C, framed q E rest = Some (G, g, prem, C) -> ok_all K T prem * ok_ty (instantiate G (sub_len g) g (ucx_d st cell same mm true q sx E n0)) C) -> typed_row T r.
Proof.
  intros nd found dC. pose proof n_is as nn.
  assert (en : forall b : bool, Nat.leb q i && b = true -> q <= i) by (intros b h; apply andb_true_iff in h as [h _]; now apply Nat.leb_le).
  assert (units : k = s_unit \/ k = s_unit_beta -> typed_row T r).
  { intros kk.
    assert (e : i = 0 /\ exists G g prem C, framed q E rest = Some (G, g, prem, C)).
    { unfold grpd_rows in found. destruct rest; [| | | |destruct (nd s rest eq_refl)]; destruct kk as [->| ->]; cbn [s_kind s_first s_q s_i] in found; rewrite okd in found; cbv zeta in found;
        match type of found with context [framed q E ?x] => destruct (framed q E x) as [[[[G g] prem] C]|] end; try discriminate; (destruct (Nat.eqb_spec i 0) as [->|]; [split; [reflexivity|now exists G, g, prem, C]|discriminate]). }
    destruct e as [-> e].
    assert (all : forall G g prem C, framed q E rest = Some (G, g, prem, C) -> typed_row T r); [|clear -e all; destruct (framed q E rest) as [[[[G g] prem] C]|]; [exact (all G g prem C eq_refl)|exfalso; destruct e as (? & ? & ? & ? & e); discriminate]].
    intros G g prem C fr. destruct (dC G g prem C fr) as [dp dC'].
    assert (row : grpd_rows st cell same mm (mk_st s_unit true q 0) (d_ctx E0 [] (d_ctx D [] rest)) = Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx_d st cell same mm true q sx E n0)) (subst_ty C (place E G g (lift_sub_d st true q sx E n0)))) C)).
    { unfold grpd_rows. destruct rest; [| | | |destruct (nd s rest eq_refl)]; cbn [s_kind s_first s_q s_i]; rewrite okd; cbv zeta; rewrite fr; reflexivity. }
    assert (kk' : {k = s_unit} + {k = s_unit_beta}) by (clear -kk; destruct k; first [now left|now right|exfalso; destruct kk; discriminate]). destruct kk' as [->| ->].
    - rewrite row in found. injection found as <-. exact (rule_typed T q E wE qn _ _ ucx_ok_d (dpart_exts _) lift_point_d lift_low_d rest G g prem C fr dp dC').
    - assert (found' : Some r = Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) (subst_ty C (place E G g (lift_sub_d st true q sx E n0))))
        (eqv (subst_ty C (place E G g (lift_sub_d st true q sx E n0))) (former (st (mk_st s_unit true q 0)) (d_ctx E0 [] (d_ctx D [] rest)) (sub_extend (place E G g (lift_sub_d st true q sx E n0)) (v (len G + (n - sub_len g))))) (v (len G + (n - sub_len g)))))).
      { rewrite <- found. unfold grpd_rows. destruct rest; [| | | |destruct (nd s rest eq_refl)]; cbn [s_kind s_first s_q s_i]; rewrite okd; cbv zeta; rewrite fr; reflexivity. }
      injection found' as ->. exact (rule_beta_typed T q E wE qn _ _ (st (mk_st s_unit true q 0)) ucx_ok_d (dpart_exts _) lift_point_d lift_low_d rest G g prem C fr dp _ dC' (drule _ _ _ row)). }
  destruct k; try (apply units; auto; fail); clear units; unfold grpd_rows in found; destruct rest; try (destruct (nd s rest eq_refl); fail);
    cbn [s_kind s_first s_q s_i] in found; rewrite okd in found; cbv zeta in found; try discriminate.
  - destruct (sort_entry q E0 i); [|discriminate]. injection found as <-. split; [apply (wEj T E wE)|constructor].
  - destruct (lookup E i) as [A|] eqn:lk; [|discriminate]. destruct (op_entry q E i); [|discriminate]. injection found as <-. split; [apply (wEj T E wE)|]. cbn [arity result].
    pose proof (grown_ty T _ _ _ (wEj T E wE i) (grows_take E i) (entry_ty T E wE i A lk)) as dA. exact (ty_subst K T _ _ _ gen_point_d (ctx_scope K T _ wE) _ dA).
  - destruct (sort_entry q E0 i) eqn:se; [|discriminate]. injection found as <-. unfold sort_entry in se. destruct (lookup E0 i) as [[| |]|] eqn:lk; rewrite ?andb_false_r in se; try discriminate.
    split; [exact wE|]. cbn [arity result]. exact (star_ty_d E i wE (fun _ _ x => x) (en _ se) lk).
  - destruct (lookup E0 i) as [A|] eqn:lk; [|discriminate]. destruct (op_entry q E0 i) eqn:se; [|discriminate]. injection found as <-. split; [exact wE|]. cbn [arity result].
    unfold op_entry in se. rewrite lk in se. pose proof (en _ se) as qi. pose proof (lookup_below _ _ _ lk) as b.
    assert (ns : A <> star) by (intros ->; rewrite andb_false_r in se; discriminate).
    exact (step_typed_d E i A lift lcell wE qi lk ns (lift_mor_d i ltac:(lia))).
Qed.
End Data.

(* 6. The kernel *)
Section KernelData.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation T := (kernel eq_name eq_sound).
Local Abbreviation same := (same_head eq_name).
Local Abbreviation mm := (Kernel.multimap (N := N)).
(* At an index with data E₀, D. When rest starts with a substitution, the index is a frame D → E₀ of a signature E₀ without
   data, which Core/RowsTyped.v treats *)
Theorem kernel_data_typed q E0 D first k i rest r : ok_ctx H T (app_ctx E0 D) -> no_lists eq_name q E0 = true -> (forall g d, rest <> d_sub g d) ->
  term_rows H T (structure (mk_st k first q i)) (d_ctx E0 [] (d_ctx D [] rest)) = Some r ->
  (forall G g prem C, framed q (app_ctx E0 D) rest = Some (G, g, prem, C) ->
    ok_all H T prem * ok_ty H T (instantiate G (sub_len g) g (ucx_d structure Kernel.rule same mm first q (d_ctx E0 [] (d_ctx D [] d_nil)) (app_ctx E0 D) (len E0))) C) -> typed_row T r.
Proof.
  intros wE nl nd found dC. change (grpd_rows structure Kernel.rule same mm (mk_st k first q i) (d_ctx E0 [] (d_ctx D [] rest)) = Some r) in found.
  assert (ok : data_ok structure Kernel.rule same mm first q E0 D = true).
  { destruct (data_ok structure Kernel.rule same mm first q E0 D) eqn:o; [reflexivity|exfalso]. unfold grpd_rows in found. cbn [s_first s_q] in found. rewrite o in found. destruct rest; try discriminate. exact (nd _ _ eq_refl). }
  destruct first; [|now rewrite no_last_data in ok].
  assert (sg : any_signature structure same mm q E0 = true).
  { pose proof ok as o. unfold data_ok in o. rewrite !andb_true_iff in o. destruct o as (_ & _ & un & _). apply (N.signature_any structure Kernel.rule same mm true), unbased_signature, un. }
  assert (w0 : ok_ctx H T E0) by (rewrite <- (take_E0 E0 D); exact (wEj T _ wE _)).
  apply (data_rows_typed structure Kernel.rule mm T (kernel_sides eq_name eq_sound) (kernel_plain eq_name eq_sound) (fun b ix r h => h) q E0 D wE sg (kernel_act eq_name eq_sound eq_refl_ q E0 w0 nl sg) ok) with (k := k) (i := i) (rest := rest); auto.
  intros j l e. discriminate (data_entry eq_name eq_sound true q E0 D j star ok l e).
Qed.
(* Every row that the kernel has for a structure is in [kernel_data_typed] here or in one of the three theorems of Core/RowsTyped.v.
   So only what [no_lists] refuses is left out *)
Definition covered k (first : bool) i (ix : Data H) : Prop :=
  (exists E, ix = d_ctx E [] d_nil /\ (k = s_form \/ k = s_gen \/ k = s_lift \/ k = s_lift_cell)) \/
  (exists E rest, ix = d_ctx E [] rest /\ (k = s_unit \/ k = s_unit_beta) /\ i = 0) \/
  (exists E rest, ix = d_ctx E [] rest /\ (k = s_nat \/ k = s_nat_beta) /\ i = 0 /\ first = true).
Lemma all_plain k first q i ix r : st_rows structure Kernel.rule same mm (mk_st k first q i) ix = Some r -> covered k first i ix.
Proof.
  intros h. unfold st_rows in h. cbn [s_kind s_first s_q s_i] in h. cbv zeta in h. unfold covered.
  destruct k; try (unfold structure_sig in h; destruct ix as [|E [|? ?] [| | | |]| | |]; try discriminate h; left; exists E; split; [reflexivity|auto]).
  all: destruct ix as [|E [|? ?] rest| | |]; try discriminate h; right.
  1,4: left; exists E, rest; split; [reflexivity|split; [auto|]]; unfold structure_sig in h; destruct i; [reflexivity|exfalso]; cbn [Nat.eqb] in h; repeat (match type of h with context [match ?x with _ => _ end] => destruct x end; try discriminate h).
  all: right; exists E, rest; destruct (framed q E rest) as [[[[G g] p] C]|]; try discriminate h;
    destruct (any_signature structure same mm q E && _) eqn:b in h; try discriminate h; rewrite !andb_true_iff in b; destruct b as (_ & _ & e & f); apply Nat.eqb_eq in e; subst; repeat split; auto.
Qed.
Theorem all_rows k first q i ix r : term_rows H T (structure (mk_st k first q i)) ix = Some r ->
  (exists E0 D rest, ix = d_ctx E0 [] (d_ctx D [] rest) /\ (forall g d, rest <> d_sub g d) /\ first = true /\ k <> s_nat /\ k <> s_nat_beta) \/
  (st_rows structure Kernel.rule same mm (mk_st k first q i) ix = Some r /\ covered k first i ix).
Proof.
  intros h. change (grpd_rows structure Kernel.rule same mm (mk_st k first q i) ix = Some r) in h. destruct (shows_data ix) eqn:s.
  - left. destruct ix as [|E0 [|? ?] [|D [|? ?] rest| | |]| | |]; try discriminate s. exists E0, D, rest. split; [reflexivity|].
    assert (nd : forall g d, rest <> d_sub g d) by (intros g d ->; discriminate s). split; [exact nd|].
    unfold grpd_rows in h. cbn [s_kind s_first s_q s_i] in h. destruct first.
    + split; [reflexivity|]. destruct rest; try (destruct (nd _ _ eq_refl)); destruct (data_ok _ _ _ _ _ _ _ _); try discriminate h; cbv zeta in h; split; intros ->; discriminate h.
    + rewrite no_last_data in h. destruct rest; try discriminate h. destruct (nd _ _ eq_refl).
  - right. rewrite grpd_plain in h by exact s. split; [exact h|]. exact (all_plain _ _ _ _ _ _ h).
Qed.
End KernelData.
Print Assumptions kernel_data_typed.
Print Assumptions all_rows.
