(* The signatures of Core/CarrierData.v at every k and j are signatures of
   Core/Structures.v: the k-globe (Eglobe k) and its parallel pairs (Epar j) are
   last signatures over one parameter, with rows for (form), (gen) at every cell and
   (lift). Core/GrpdNatural.v uses this to show that the data of every grade are
   fixed by unfolding definitions. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData.
Import ListNotations.

Section Rows.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).

Lemma lookup_none (G : Ctx K) i : len G <= i -> lookup G i = None.
Proof. induction G as [|G IH A]; cbn [len lookup]; intros h; [reflexivity|]. destruct (Nat.eqb_spec i (len G)); [lia|]. apply IH; lia. Qed.
Lemma lookup_fold (As : list (Ty K)) (G : Ctx K) i : lookup (fold_left extend As G) i = if Nat.ltb i (len G) then lookup G i else nth_error As (i - len G).
Proof.
  revert G. induction As as [|A As IH]; intros G; cbn [fold_left].
  - destruct (Nat.ltb_spec i (len G)); [reflexivity|]. rewrite lookup_none by exact H. now destruct (i - len G).
  - rewrite IH. cbn [len lookup]. destruct (Nat.ltb_spec i (S (len G))), (Nat.ltb_spec i (len G)), (Nat.eqb_spec i (len G)); try lia; try reflexivity.
    + subst. now rewrite Nat.sub_diag.
    + replace (i - len G) with (S (i - S (len G))) by lia. reflexivity.
Qed.
Lemma lookup_cxs (As : list (Ty K)) i : lookup (cxs As) i = nth_error As i.
Proof. unfold cxs. rewrite lookup_fold. cbn [len]. now rewrite Nat.sub_0_r. Qed.
Lemma len_fold (As : list (Ty K)) (G : Ctx K) : len (fold_left extend As G) = len G + length As.
Proof. revert G. induction As as [|A As IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma len_cxs As : len (@cxs K As) = length As. Proof. unfold cxs. now rewrite len_fold. Qed.
Lemma gpre_len j : length (@gpre K j) = 2 + 2 * j.
Proof. unfold gpre. rewrite length_app. cbn [length]. induction j as [|j IH]; [reflexivity|]. rewrite seq_S, flat_map_app, length_app. cbn in *. lia. Qed.
Lemma in_gpre j A : In A (@gpre K j) -> A = star \/ exists p, A = ghom p.
Proof. unfold gpre. intros [<-|[<-|h]]; [now left|now left|]. apply in_flat_map in h as (i & _ & [<-|[<-|[]]]); right; eauto. Qed.

(* Every ghom p is a cell over W → A, with all its levels of → *)
Lemma tower_ghom p : tower (@ghom K p) = Some (map (fun i => (true, var (2 + 2 * i), var (3 + 2 * i))) (seq 0 p), var 1, var 0).
Proof.
  induction p as [|p IH]; [reflexivity|]. change (ghom (S p)) with (@arrg K (ghom p) (var (2 + 2 * p)) (var (3 + 2 * p)) 0).
  assert (e : tower (@arrg K (ghom p) (var (2 + 2 * p)) (var (3 + 2 * p)) 0) = option_map (fun '(ds, Sr, Tg) => (ds ++ [(true, var (2 + 2 * p), var (3 + 2 * p))], Sr, Tg)) (tower (ghom p)))
    by (destruct p; reflexivity).
  rewrite e, IH. cbn [option_map]. now rewrite seq_S, map_app.
Qed.
Lemma upright_true l : upright (map (fun _ : nat => true) l) = true. Proof. induction l; cbn; auto. Qed.
Lemma classify1 (E : Ctx K) : lookup E 1 = Some star -> classify st same mm 1 E (var 1) = Some (p_sort 1).
Proof. intros l. unfold classify, sort_at. rewrite l. reflexivity. Qed.
Lemma ends01 (E : Ctx K) : lookup E 1 = Some star -> ends_ok st same mm false 1 E (var 1) (var 0) = true.
Proof. intros l. unfold ends_ok. rewrite (classify1 E l). reflexivity. Qed.
Lemma cshape_arr (B : Ty K) t u : cshape_of (arr B t u) = match tower (arr B t u) with
  | Some ([], Sr, Tg) => Some (c_op Sr Tg) | Some (ds, Sr, Tg) => if upright (map (fun '(d, _, _) => d) ds) then Some (c_cells ds Sr Tg) else None | None => None end.
Proof. reflexivity. Qed.
Lemma entry_ghom (E : Ctx K) p : lookup E 1 = Some star -> entry_ok st same mm false 1 E (ghom p) = true.
Proof.
  intros l. assert (ns : exists B t u, @ghom K p = arr B t u) by (destruct p; do 3 eexists; reflexivity). destruct ns as (B & t & u & e).
  unfold entry_ok. rewrite e, cshape_arr, <- e, tower_ghom. destruct p as [|p].
  - cbn [seq map]. unfold op_ends_ok. rewrite (classify1 E l). now apply ends01.
  - assert (up : upright (map (fun '(d, _, _) => d) (map (fun i => (true, @var K (2 + 2 * i), @var K (3 + 2 * i))) (seq 0 (S p)))) = true) by (rewrite map_map; exact (upright_true _)).
    rewrite up. cbn [seq map]. unfold cell_source_ok, op_ends_ok. rewrite (classify1 E l). now apply ends01.
Qed.
Lemma sig_of As : (forall A, In A As -> A = star \/ exists p, A = ghom p) -> 2 <= length As -> nth_error As 1 = Some star ->
  unbased st same mm false 1 (cxs As) = true.
Proof.
  intros all two one. unfold unbased. rewrite len_cxs. apply andb_true_iff. split; [apply Nat.leb_le; lia|].
  apply forallb_forall. intros j hj. apply in_seq in hj. rewrite lookup_cxs.
  destruct (nth_error As j) as [A|] eqn:e; [|apply nth_error_None in e; lia].
  destruct (all A (nth_error_In _ _ e)) as [->|[p ->]]; [reflexivity|]. apply entry_ghom. now rewrite lookup_cxs.
Qed.
Lemma globe_sig k : unbased st same mm false 1 (@Eglobe K k) = true.
Proof.
  apply sig_of; [|rewrite length_app, gpre_len; cbn; lia|reflexivity].
  intros A h. apply in_app_or in h as [h|[<-|[]]]; [exact (in_gpre k A h)|right; eauto].
Qed.
Lemma par_sig j : unbased st same mm false 1 (@Epar K j) = true.
Proof. apply sig_of; [apply in_gpre|rewrite gpre_len; lia|reflexivity]. Qed.
Lemma take_len n (G : Ctx K) : n <= len G -> len (take n G) = n.
Proof.
  induction G as [|G IH A]; cbn [len take]; intros h; [lia|]. destruct (Nat.leb_spec (S (len G)) n); cbn [len]; [lia|]. apply IH. lia.
Qed.
Local Notation rows := (st_rows st cell same mm).
Local Notation ix E := (d_ctx E [] d_nil).
(* The rows, and the lengths of their arities *)
Lemma globe_len k : len (@Eglobe K k) = 3 + 2 * k. Proof. unfold Eglobe. rewrite len_cxs, length_app, gpre_len. cbn. lia. Qed.
Lemma par_len j : len (@Epar K j) = 2 + 2 * j. Proof. unfold Epar. now rewrite len_cxs, gpre_len. Qed.
Lemma globe_form k : exists r, rows (mk_st s_form false 1 1) (ix (Eglobe k)) = Some r /\ len (arity r) = 1.
Proof.
  eexists. split.
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. unfold structure_sig. rewrite (unbased_signature st cell same mm _ _ _ (globe_sig _)). unfold sort_entry. unfold Eglobe. rewrite lookup_cxs. reflexivity.
  - cbn [arity mk_row]; apply take_len; try unfold Eglobe; rewrite len_cxs, length_app, gpre_len; cbn; lia.
Qed.
Lemma upper_ghom (rest : list (Ty K)) j i A : 2 <= i -> (forall B, In B rest -> exists p, B = ghom p) -> nth_error (gpre j ++ rest) i = Some A -> exists p, A = ghom p.
Proof.
  intros h hr e. unfold gpre in e. rewrite <- app_assoc in e. rewrite nth_error_app2 in e by (cbn; lia).
  apply nth_error_In in e. apply in_app_or in e as [e|e]; [|now apply hr]. apply in_flat_map in e as (p & _ & [<-|[<-|[]]]); eauto.
Qed.
Lemma globe_gen k i : 2 <= i <= 2 + 2 * k -> exists r, rows (mk_st s_gen false 1 i) (ix (Eglobe k)) = Some r /\ len (arity r) = 1.
Proof.
  intros h. assert (l : exists p, lookup (@Eglobe K k) i = Some (ghom p)).
  { unfold Eglobe. rewrite lookup_cxs. destruct (nth_error (gpre k ++ [ghom k]) i) as [A|] eqn:e.
    - destruct (upper_ghom [ghom k] k i A ltac:(lia) ltac:(intros B [<-|[]]; eauto) e) as [p ->]. eauto.
    - apply nth_error_None in e. rewrite length_app, gpre_len in e. cbn in e. lia. }
  destruct l as [p l]. assert (ns : exists B t u, @ghom K p = arr B t u) by (destruct p; do 3 eexists; reflexivity). destruct ns as (B & t & u & e).
  eexists. unfold st_rows. cbn [s_kind s_first s_q s_i]. unfold structure_sig. rewrite (unbased_signature st cell same mm _ _ _ (globe_sig _)). rewrite l.
  unfold op_entry. rewrite l. rewrite e.
  replace (Nat.leb 1 i) with true by (symmetry; apply Nat.leb_le; lia). cbn [andb]. split; [reflexivity|]. cbn [arity mk_row].
  apply take_len. rewrite globe_len. lia.
Qed.
Lemma par_form j : exists r, rows (mk_st s_form false 1 1) (ix (Epar j)) = Some r /\ len (arity r) = 1.
Proof.
  eexists. split.
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. unfold structure_sig. rewrite (unbased_signature st cell same mm _ _ _ (par_sig _)). unfold sort_entry. unfold Epar. rewrite lookup_cxs. reflexivity.
  - cbn [arity mk_row]; apply take_len; try unfold Epar; rewrite len_cxs, gpre_len; lia.
Qed.
Lemma par_lift j : exists r, rows (mk_st s_lift false 1 1) (ix (Epar j)) = Some r /\ len (arity r) = 2 + 2 * j.
Proof.
  eexists. split.
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. unfold structure_sig. rewrite (unbased_signature st cell same mm _ _ _ (par_sig _)). unfold sort_entry. unfold Epar. rewrite lookup_cxs. reflexivity.
  - cbn [arity mk_row]; try unfold Epar; rewrite len_cxs, gpre_len; lia.
Qed.
End Rows.

(* The grade of a datum is read back from its first entry: so the rows of
   Core/StructuresGrpd.v, which read the grade with grade_of and then compare
   the pair with the computed datum, accept every datum (review of PR 3906). *)
Section Grade.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Lemma dim_ghom p s : dim (subst_ty (ghom (K:=K) p) s) = S p.
Proof. induction p as [|p IH]; cbn; [reflexivity|]. cbn in IH. now rewrite IH. Qed.
Lemma datum_grade g X l : grade_of (hd star (datum st cell g X l)) = Some g.
Proof.
  destruct g as [j|[|[|n]]]; [|reflexivity|reflexivity|].
  - cbn [datum grpd_k hd grade_of]. unfold hom_at. now rewrite dim_ghom.
  - cbn [datum]. unfold trunc_n. destruct (dparts st n X) as [[[W b] ev] H]. cbn [hd].
    unfold Pj, lh, at_head. cbn [grade_of]. rewrite par_len.
    replace (2 + 2 * (n + 2)) with (S (S (2 * S (S n)))) by lia. cbn [Nat.eqb].
    rewrite Nat.sub_succ, Nat.sub_succ, Nat.sub_0_r, Nat.div2_double. reflexivity.
Qed.
End Grade.
