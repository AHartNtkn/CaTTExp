(* refl at middle towers in the kernel (S127 (i)): the coherence of refl over the
   disk of a tower of cells in a middle gap of a map, in every dimension. The input
   word accepts it (Core/MiddleTowers.v, refl_word); here the rest of the row. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Subst Core.Cells Core.Contract Core.ContractRun Core.ContractInduction Core.Multimap Core.PlanarTree Core.Kernel Core.MiddleTowers.
Import ListNotations.
Import PlanarTree.Generic.

Section Spheres.
Context {K : Type} (mm : mm_name -> K).
Variables (n g : nat).
Hypothesis two : 2 <= n.
Hypothesis middle : 2 <= g.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g).
Lemma sub_of_seq m : sub_of (seq 0 m) = @ids K m.
Proof. induction m as [|m IH]; [reflexivity|]. unfold sub_of in *. rewrite seq_S, rev_app_distr. cbn [rev app sub_rev ids]. now rewrite IH. Qed.
Lemma objlist_seq : objlist mm (seq 0 n) = former (mm (mm_list (n - 2))) d_nil (ids n).
Proof. unfold objlist. destruct n as [|[|m]]; [lia|lia|]. cbn [seq length]. rewrite length_seq, <- sub_of_seq. reflexivity. Qed.
Lemma sphere_arrg mid (C : Ty K) c1 c2 h t u g0 : sphere_at mid (arrg (arrg C c1 c2 h) t u g0) =
  let '(P, G, s) := sphere_at (match g0 with S (S _) => true | _ => mid end) (arrg C c1 c2 h) in
  (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g0, sub_extend (sub_extend s t) u).
Proof. destruct mid; reflexivity. Qed.
Lemma sphere_tA k : sphere_at true (tA k) = (vctx n (tl_ k), tA k, ids (S n + 2 * k)).
Proof.
  induction k as [|k IH].
  - change (tA 0) with (arr star (objlist mm (seq 0 n)) (var (K := K) n)). rewrite objlist_seq. cbn [sphere_at]. rewrite ids_len.
    unfold vctx. cbn [tl_ MiddleTowers.tl_ twr fst]. rewrite app_nil_r. rewrite Nat.mul_0_r, Nat.add_0_r. reflexivity.
  - rewrite (tA_S mm n g middle). destruct (tA_form mm n g middle k) as (C & t & u & h & e). rewrite e, sphere_arrg, <- e.
    replace (match g with S (S _) => true | _ => true end) with true by now destruct g as [|[|]].
    rewrite IH. cbn zeta. unfold vctx. rewrite tl_S, !app_assoc, !fold_left_app. cbn [fold_left]. rewrite !MiddleTowers.len_fold, repeat_length, (tl_len mm n g middle).
    cbn [len]. replace (S n + 2 * S k) with (S (S (S n + 2 * k))) by lia. replace (0 + S n + 2 * k) with (S n + 2 * k) by lia. reflexivity.
Qed.
Lemma sphere_false k : 1 <= k -> sphere (tA k) = (vctx n (tl_ k), tA k, ids (S n + 2 * k)).
Proof.
  intros l. destruct k as [|k]; [lia|]. rewrite <- sphere_tA. rewrite (tA_S mm n g middle). destruct (tA_form mm n g middle k) as (C & t & u & h & e). rewrite e, !sphere_arrg.
  clear e. destruct g as [|[|g']]; [lia|lia|reflexivity].
Qed.
Lemma poles_tA k : 1 <= k -> poles (tA k) = vctx n (tl_ k). Proof. intros l. unfold poles. now rewrite sphere_false. Qed.
Lemma generic_tA k : 1 <= k -> generic (tA k) = tA k. Proof. intros l. unfold generic. now rewrite sphere_false. Qed.
Lemma boundary_tA k : 1 <= k -> boundary (tA k) = ids (S n + 2 * k). Proof. intros l. unfold boundary. now rewrite sphere_false. Qed.
Lemma poles_len_tA k : 1 <= k -> len (poles (tA k)) = S n + 2 * k.
Proof. intros l. rewrite poles_tA by exact l. rewrite vctx_len, (tl_len mm n g middle). reflexivity. Qed.
Definition dk k := vctx n (tl_ k ++ [tA k]).
Lemma dk_len k : len (dk k) = S (S n + 2 * k).
Proof. unfold dk. rewrite vctx_len, length_app, (tl_len mm n g middle). cbn. lia. Qed.
Lemma disk_tA k : 1 <= k -> disk (tA k) = dk k.
Proof. intros l. unfold disk, dk, vctx. rewrite poles_tA, generic_tA by exact l. unfold vctx. now rewrite app_assoc, (fold_left_app _ (repeat star (S n) ++ tl_ k) [tA k]). Qed.
Lemma tl_in k B : In B (tl_ k ++ [tA k]) -> exists j, B = tA j.
Proof.
  induction k as [|k IH]; intros i; [destruct i as [<-|[]]; now exists 0|]. rewrite tl_S, <- app_assoc in i. apply in_app_or in i as [i|[<-|[<-|[<-|[]]]]].
  - apply IH. apply in_or_app. now left.
  - now exists k.
  - now exists k.
  - now exists (S k).
Qed.
Lemma dk_lookup k c B : lookup (dk k) c = Some B -> B = star \/ exists j, B = tA j.
Proof.
  unfold dk, vctx. rewrite MiddleTowers.lookup_fold. cbn [len]. destruct (Nat.ltb_spec c 0); [lia|]. intros e. apply nth_error_In in e. apply in_app_or in e as [e|e].
  - left. now apply repeat_spec in e.
  - right. now apply (tl_in k).
Qed.
Lemma dk_pure k : 1 <= k -> pure_ctx (dk k) = false.
Proof.
  intros l. unfold dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left pure_ctx]. destruct k as [|k]; [lia|]. rewrite (tA_S mm n g middle).
  destruct g as [|[|g']]; [lia|lia|]. cbn [pure_ty]. apply andb_false_r.
Qed.
Lemma refl_at_S (r : nat) (cell : coh_name -> K) B u : refl_at cell (S r) B u =
  coherence cell (refl_at cell r) (extend (poles B) (generic B)) (eqv (generic B) (var (len (poles B))) (var (len (poles B)))) (sub_extend (boundary B) u).
Proof. reflexivity. Qed.
Lemma dk_contract (r : Ty K -> Tm K -> Tm K) chosen k : contract r chosen (dk k) = Some (dk k, ids (len (dk k)), ids (len (dk k))).
Proof.
  apply contract_nothing. intros c lc. destruct (to_go _ (dk k) _ c) eqn:t; [|reflexivity]. apply to_go_ok in t as (_ & _ & B & a & b & e).
  destruct (dk_lookup k c _ e) as [d|[j d]]; [discriminate|]. destruct (tA_form mm n g middle j) as (C & t' & u' & h & e'). congruence.
Qed.
Lemma dk_full (cell : coh_name -> K) k : 1 <= k -> full_contraction cell (dk k) = Some (dk k, ids (len (dk k)), ids (len (dk k))).
Proof. intros l. unfold full_contraction, contraction. rewrite dk_contract. cbn [option_map]. unfold arranged. now rewrite (dk_pure k l), orb_true_r. Qed.
Theorem refl_tA (cell : coh_name -> K) k : 1 <= k ->
  refl_ cell (generic (tA k)) (top (tA k)) = former (cell plain_name) (index (dk k) (reflT mm n g k) (dk k) (reflT mm n g k) (ids (len (dk k)))) (ids (len (dk k))).
Proof.
  intros l. unfold top. rewrite (poles_len_tA k l), (generic_tA k l). unfold Contract.refl_. rewrite refl_at_S, (poles_len_tA k l), (poles_tA k l), (generic_tA k l), (boundary_tA k l).
  change (extend (vctx n (tl_ k)) (tA k)) with (fold_left extend [tA k] (vctx n (tl_ k))). unfold vctx. rewrite <- fold_left_app, <- app_assoc. fold (vctx n (tl_ k ++ [tA k])). fold (dk k).
  unfold coherence. rewrite dk_contract.
  cbn [option_map]. unfold arranged. rewrite (dk_pure k l), orb_true_r. rewrite (proj1 (subst_ids _)), dk_len. reflexivity.
Qed.
End Spheres.

(* In the kernel *)
Section InKernel.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Local Abbreviation K := (head N).
Local Abbreviation T := (kernel eqn eqs).
Local Abbreviation mm := (@multimap N).
Local Abbreviation vw := (@as_multimap N).
Local Abbreviation R := (@rule N).
Variables (n g : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis middle : 2 <= g.
Lemma two : 2 <= n.
Proof. unfold gap_valid in valid. apply orb_true_iff in valid as [v|v]; [apply Nat.leb_le in v; lia|apply Nat.ltb_lt in v; lia]. Qed.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g).
Local Abbreviation dk := (dk mm n g).

Lemma stars_vctx : vctx n (K := K) [] = stars (S n).
Proof.
  unfold vctx. rewrite app_nil_r. enough (e : forall a m, fold_left extend (repeat (@star K) m) (stars a) = stars (a + m)) by exact (e 0 (S n)).
  intros a m. revert a. induction m as [|m IH]; intros a; [now rewrite Nat.add_0_r|]. cbn [repeat fold_left]. change (extend (stars a) star) with (@stars K (S a)). rewrite IH. f_equal. lia.
Qed.
Lemma seq_stars G m : (forall v, v < m -> lookup G v = Some star) -> Forall (fun v => lookup G v = Some (@star K)) (seq 0 m).
Proof. intros h. apply Forall_forall. intros v i. apply in_seq in i. apply h. lia. Qed.
Lemma vctx_star l v : v < S n -> lookup (vctx n (K := K) l) v = Some star.
Proof.
  intros lv. unfold vctx. rewrite MiddleTowers.lookup_fold. cbn [len]. destruct (Nat.ltb_spec v 0); [lia|].
  rewrite nth_error_app1 by (rewrite repeat_length; lia). apply nth_error_repeat. lia.
Qed.
Lemma lookup_fold_below (G : Ctx K) l2 v : v < len G -> lookup (fold_left extend l2 G) v = lookup G v.
Proof.
  revert G. induction l2 as [|A l2 IH]; intros G lv; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn; lia). now apply lookup_extend_below.
Qed.
Lemma lookup_tail l1 l2 v : v < len (vctx n (K := K) l1) -> lookup (vctx n (l1 ++ l2)) v = lookup (vctx n l1) v.
Proof. unfold vctx. rewrite app_assoc, (fold_left_app _ (repeat star (S n) ++ l1) l2). apply lookup_fold_below. Qed.
Lemma width_seq : mm_width vw (objlist mm (seq 0 n)) = n.
Proof. pose proof two as t. destruct n as [|[|m]]; [lia|lia|]. cbn [seq objlist length]. rewrite length_seq. cbn. lia. Qed.
Lemma gap_tA k : gap_ok (width K T) (tA k) g = true.
Proof.
  destruct k as [|k].
  - cbn [Typing.width kernel]. change (tA 0) with (arr star (objlist mm (seq 0 n)) (var (K := K) n)). cbn [gap_ok]. rewrite width_seq.
    unfold gap_valid in valid. apply orb_true_iff in valid as [v|v]; [apply Nat.leb_le in v; lia|apply Nat.ltb_lt in v; apply Nat.leb_le; lia].
  - rewrite (tA_S mm n g middle). destruct (tA_form mm n g middle k) as (C & t & u & h & e). rewrite e. cbn [gap_ok]. apply Nat.eqb_refl.
Qed.
Lemma tower_typed k : ok_ctx _ T (vctx n (tl_ k)) * ok_ty _ T (vctx n (tl_ k)) (tA k).
Proof.
  induction k as [|k [c a]].
  - change (vctx n (tl_ 0)) with (vctx n (K := K) []). rewrite stars_vctx. split; [apply stars_ctx|]. apply (hom_typed T mm (fun _ _ => eq_refl)).
    + pose proof two. destruct n; [lia|discriminate].
    + apply seq_stars. intros v lv. rewrite <- stars_vctx. apply vctx_star. lia.
    + rewrite <- stars_vctx. apply vctx_star. lia.
  - assert (ev : vctx n (tl_ (S k)) = extend (extend (vctx n (tl_ k)) (tA k)) (tA k)).
    { rewrite (tl_S mm n g). unfold vctx. now rewrite app_assoc, fold_left_app. }
    rewrite ev. pose proof (vctx_len n (tl_ k)) as lc. rewrite (tl_len mm n g middle) in lc.
    assert (c1 : ok_ctx _ T (extend (vctx n (tl_ k)) (tA k))) by now constructor.
    split; [constructor; [exact c1|now apply wk_ty]|].
    set (G2 := extend (extend (vctx n (tl_ k)) (tA k)) (tA k)).
    assert (w : ok_ty _ T G2 (tA k)) by (apply wk_ty; [exact c1|apply wk_ty; assumption]).
    assert (v1 : lookup G2 (S n + 2 * k) = Some (tA k)) by (rewrite <- lc; apply lookup_wk, lookup_last).
    assert (v2 : lookup G2 (S (S n + 2 * k)) = Some (tA k)).
    { replace (S (S n + 2 * k)) with (len (extend (vctx n (tl_ k)) (tA k))) by (cbn [len]; lia). apply lookup_last. }
    rewrite (tA_S mm n g middle). pose proof (gap_tA k) as gt. clearbody G2. revert gt w v1 v2. generalize (tA k). generalize middle. destruct g as [|g']; [lia|]. intros _ B gt w v1 v2.
    apply ok_gap; [exact gt|exact w|now constructor|now constructor].
Qed.
Lemma dk_typed k : ok_ctx _ T (dk k).
Proof.
  destruct (tower_typed k) as [c a]. unfold MiddleTowersKernel.dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left]. now constructor.
Qed.
Local Abbreviation mty := (mixed_ty_with R (same_head eqn) in_patterns).
Local Abbreviation mctx := (mixed_ctx_with R (same_head eqn) in_patterns).
Lemma mixed_rev l : mixed_sub_with R (same_head eqn) in_patterns (sub_rev (K := K) l) = true.
Proof. induction l as [|v l IH]; [reflexivity|]. cbn [sub_rev mixed_sub_with mixed_tm_with]. now rewrite IH. Qed.
Lemma mixed_objlist vs : mixed_tm_with R (same_head eqn) in_patterns (objlist mm vs) = true.
Proof. destruct vs as [|v [|w vs]]; [reflexivity|reflexivity|]. unfold objlist. cbn [mixed_tm_with]. apply mixed_rev. Qed.
Lemma mixed_tA j : mty (tA j) = true.
Proof.
  induction j as [|j IH].
  - change (tA 0) with (arr star (objlist mm (seq 0 n)) (var (K := K) n)). cbn [mixed_ty_with mixed_tm_with]. now rewrite mixed_objlist.
  - rewrite (tA_S mm n g middle). cbn [mixed_ty_with mixed_tm_with]. now rewrite IH.
Qed.
Lemma mixed_fold G l : mctx (fold_left extend l G) = mctx G && forallb mty l.
Proof. revert G. induction l as [|A l IH]; intros G; [now rewrite andb_true_r|]. cbn [fold_left forallb]. rewrite IH. cbn [mixed_ctx_with]. now rewrite andb_assoc. Qed.
Lemma mixed_dk k : mctx (dk k) = true.
Proof.
  unfold MiddleTowersKernel.dk, vctx. rewrite mixed_fold. apply forallb_forall. intros B i. apply in_app_or in i as [i|i].
  - apply repeat_spec in i. now subst.
  - destruct (tl_in mm n g k B i) as [j ->]. apply mixed_tA.
Qed.
Lemma classic_dk k : 1 <= k -> classic R (same_head eqn) (dk k) (reflT mm n g k) = false.
Proof.
  intros l. unfold classic. apply andb_false_iff. right. unfold reflT. destruct k as [|k]; [lia|]. rewrite (tA_S mm n g middle).
  generalize middle. destruct g as [|[|g']]; [lia|lia|]. intros _. reflexivity.
Qed.
Lemma accept_dk k : 1 <= k -> accept eqn (dk k) (reflT mm n g k) = true.
Proof.
  intros l. unfold accept, tree_accept. rewrite (classic_dk k l). apply orb_true_iff. right. cbn [negb andb]. pose proof (refl_word vw mm (fun _ => eq_refl) R (same_head eqn) n g valid middle k l) as w.
  unfold MiddleTowersKernel.dk. unfold reflT in *. unfold tree_side. rewrite w. apply orb_true_r.
Qed.
Lemma top_lookup k : lookup (dk k) (S n + 2 * k) = Some (tA k).
Proof.
  unfold MiddleTowersKernel.dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left]. pose proof (vctx_len n (tl_ k)) as lc. rewrite (tl_len mm n g middle) in lc.
  unfold vctx in lc. rewrite <- lc. apply lookup_last.
Qed.
Theorem refl_good_tA k : 1 <= k -> refl_good R T (tA k).
Proof.
  intros l. unfold refl_good. rewrite (refl_tA mm n g two middle R k l), (disk_tA mm n g two middle k l).
  assert (ty : ok_ty _ T (dk k) (reflT mm n g k)).
  { apply eqv_ok; [apply dk_typed|..]; constructor; apply top_lookup. }
  assert (ids_ok : ok_sub _ T (dk k) (ids (len (dk k))) (dk k)) by (apply ids_into; [now intros|apply dk_typed]).
  apply (by_row T (dk k) _ _ {| premises := [is_sub (dk k) (ids (len (dk k))) (dk k)]; arity := dk k; result := reflT mm n g k |}).
  - cbn [term_rows kernel kernel_rows]. pose proof (plain_row_with R (same_head eqn) (same_head_refl eqn eqr) in_patterns (accept eqn) (dk k) (reflT mm n g k) _ _ _ (dk_full mm n g two middle R k l)) as e.
    rewrite (proj1 (subst_ids _)) in e. rewrite e, mixed_dk, (accept_dk k l). assert (mr : mty (reflT mm n g k) = true) by (unfold reflT; cbn [mixed_ty_with mixed_tm_with]; now rewrite mixed_tA). now rewrite mr.
  - exact ty.
  - apply dk_typed.
  - repeat constructor; [apply dk_typed|exact ids_ok].
  - exact ids_ok.
  - unfold reflT, top. rewrite (proj1 (subst_ids _)), (generic_tA mm n g two middle k l), (poles_len_tA mm n g two middle k l). reflexivity.
Qed.
End InKernel.
