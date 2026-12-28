(* refl at middle towers in the kernel (S127 (i)): the coherence of refl over the
   disk of a tower of cells in a middle gap of a map, in every dimension. The input
   word accepts it (Core/MiddleTowers.v, refl_word); here the rest of the row. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Subst Core.Cells Core.Side Core.Contract Core.ContractRun Core.ContractInduction Core.Multimap Core.PlanarTree Core.Kernel Core.Definitions Core.ContractDeep Core.InductionEvery Core.MiddleTowers Core.MiddleGaps.
Import ListNotations.
Import PlanarTree.Generic.

Lemma low1 {g : nat} : 2 <= g -> 1 <= g. Proof. lia. Qed.

Section Disk.
Context {K : Type} (mm : mm_name -> K).
Variables (n g : nat).
Hypothesis first : 1 <= g.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g).
Lemma sub_of_seq m : sub_of (seq 0 m) = @ids K m.
Proof. induction m as [|m IH]; [reflexivity|]. unfold sub_of in *. rewrite seq_S, rev_app_distr. cbn [rev app sub_rev ids]. now rewrite IH. Qed.
Lemma sphere_arrg mid (C : Ty K) c1 c2 h t u g0 : sphere_at mid (arrg (arrg C c1 c2 h) t u g0) =
  let '(P, G, s) := sphere_at (match g0 with S (S _) => true | _ => mid end) (arrg C c1 c2 h) in
  (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g0, sub_extend (sub_extend s t) u).
Proof. destruct mid; reflexivity. Qed.
Definition dk k := vctx n (tl_ k ++ [tA k]).
Lemma dk_len k : len (dk k) = S (S n + 2 * k).
Proof. unfold dk. rewrite vctx_len, length_app, (tl_len mm n g first). cbn. lia. Qed.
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
  intros l. unfold dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left pure_ctx]. destruct k as [|k]; [lia|]. rewrite (tA_S mm n g first).
  destruct g as [|g']; [lia|]. cbn [pure_ty]. apply andb_false_r.
Qed.
Lemma refl_at_S (r : nat) (cell : coh_name -> K) B u : refl_at cell (S r) B u =
  coherence cell (refl_at cell r) (extend (poles B) (generic B)) (eqv (generic B) (var (len (poles B))) (var (len (poles B)))) (sub_extend (boundary B) u).
Proof. reflexivity. Qed.
Lemma dk_contract (r : Ty K -> Tm K -> Tm K) chosen k : contract r chosen (dk k) = Some (dk k, ids (len (dk k)), ids (len (dk k))).
Proof.
  apply contract_nothing. intros c lc. destruct (to_go _ (dk k) _ c) eqn:t; [|reflexivity]. apply to_go_ok in t as (_ & _ & B & a & b & e).
  destruct (dk_lookup k c _ e) as [d|[j d]]; [discriminate|]. destruct (tA_form mm n g first j) as (C & t' & u' & h & e'). congruence.
Qed.
Lemma dk_full (cell : coh_name -> K) k : 1 <= k -> full_contraction cell (dk k) = Some (dk k, ids (len (dk k)), ids (len (dk k))).
Proof. intros l. unfold full_contraction, contraction. rewrite dk_contract. cbn [option_map]. unfold arranged. now rewrite (dk_pure k l), orb_true_r. Qed.
End Disk.

Section Spheres.
Context {K : Type} (mm : mm_name -> K).
Variables (n g : nat).
Hypothesis two : 2 <= n.
Hypothesis first : 1 <= g.
Hypothesis middle : 2 <= g.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g).
Local Abbreviation dk := (dk mm n g).
Lemma objlist_seq : objlist mm (seq 0 n) = former (mm (mm_list (n - 2))) d_nil (ids n).
Proof. unfold objlist. destruct n as [|[|m]]; [lia|lia|]. cbn [seq length]. rewrite length_seq, <- sub_of_seq. reflexivity. Qed.
Lemma sphere_tA k : sphere_at true (tA k) = (vctx n (tl_ k), tA k, ids (S n + 2 * k)).
Proof.
  induction k as [|k IH].
  - change (tA 0) with (arr star (objlist mm (seq 0 n)) (var (K := K) n)). rewrite objlist_seq. cbn [sphere_at]. rewrite ids_len.
    unfold vctx. cbn [tl_ MiddleTowers.tl_ twr fst]. rewrite app_nil_r. rewrite Nat.mul_0_r, Nat.add_0_r. reflexivity.
  - rewrite (tA_S mm n g first). destruct (tA_form mm n g first k) as (C & t & u & h & e). rewrite e, sphere_arrg, <- e.
    replace (match g with S (S _) => true | _ => true end) with true by now destruct g as [|[|]].
    rewrite IH. cbn zeta. unfold vctx. rewrite tl_S, !app_assoc, !fold_left_app. cbn [fold_left]. rewrite !MiddleTowers.len_fold, repeat_length, (tl_len mm n g first).
    cbn [len]. replace (S n + 2 * S k) with (S (S (S n + 2 * k))) by lia. replace (0 + S n + 2 * k) with (S n + 2 * k) by lia. reflexivity.
Qed.
Lemma sphere_false k : 1 <= k -> sphere (tA k) = (vctx n (tl_ k), tA k, ids (S n + 2 * k)).
Proof.
  intros l. destruct k as [|k]; [lia|]. rewrite <- sphere_tA. rewrite (tA_S mm n g first). destruct (tA_form mm n g first k) as (C & t & u & h & e). rewrite e, !sphere_arrg.
  clear e. destruct g as [|[|g']]; [lia|lia|reflexivity].
Qed.
Lemma poles_tA k : 1 <= k -> poles (tA k) = vctx n (tl_ k). Proof. intros l. unfold poles. now rewrite sphere_false. Qed.
Lemma generic_tA k : 1 <= k -> generic (tA k) = tA k. Proof. intros l. unfold generic. now rewrite sphere_false. Qed.
Lemma boundary_tA k : 1 <= k -> boundary (tA k) = ids (S n + 2 * k). Proof. intros l. unfold boundary. now rewrite sphere_false. Qed.
Lemma poles_len_tA k : 1 <= k -> len (poles (tA k)) = S n + 2 * k.
Proof. intros l. rewrite poles_tA by exact l. rewrite vctx_len, (tl_len mm n g first). reflexivity. Qed.
Lemma disk_tA k : 1 <= k -> disk (tA k) = dk k.
Proof. intros l. unfold disk, dk, vctx. rewrite poles_tA, generic_tA by exact l. unfold vctx. now rewrite app_assoc, (fold_left_app _ (repeat star (S n) ++ tl_ k) [tA k]). Qed.
Theorem refl_tA (cell : coh_name -> K) k : 1 <= k ->
  refl_ cell (generic (tA k)) (top (tA k)) = former (cell plain_name) (index (dk k) (reflT mm n g k) (dk k) (reflT mm n g k) (ids (len (dk k)))) (ids (len (dk k))).
Proof.
  intros l. unfold top. rewrite (poles_len_tA k l), (generic_tA k l). unfold Contract.refl_. rewrite refl_at_S, (poles_len_tA k l), (poles_tA k l), (generic_tA k l), (boundary_tA k l).
  change (extend (vctx n (tl_ k)) (tA k)) with (fold_left extend [tA k] (vctx n (tl_ k))). unfold vctx. rewrite <- fold_left_app, <- app_assoc. fold (vctx n (tl_ k ++ [tA k])). fold (MiddleTowersKernel.dk mm n g k).
  unfold coherence. rewrite (dk_contract mm n g first).
  cbn [option_map]. unfold arranged. rewrite (dk_pure mm n g first k l), orb_true_r. rewrite (proj1 (subst_ids _)), (dk_len mm n g first). reflexivity.
Qed.
End Spheres.

(* The first gap: the generic type reads the source as one object, so a tower of cells
   in the first gap has the tower of a map with one input as its generic type *)
Section First.
Context {K : Type} (mm : mm_name -> K).
Local Abbreviation tA := (tA mm 1 1). Local Abbreviation tl_ := (tl_ mm 1 1).
Local Abbreviation dk := (dk mm 1 1).
Lemma sphere1 k : sphere (tA k) = (vctx 1 (tl_ k), tA k, ids (S 1 + 2 * k)).
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite (tA_S mm 1 1 (le_n 1)). destruct (tA_form mm 1 1 (le_n 1) k) as (C & t & u & h & e). rewrite e, sphere_arrg, <- e.
  change (match 1 with S (S _) => true | _ => false end) with false.
  rewrite IH. cbn zeta. unfold vctx. rewrite tl_S, !app_assoc, !fold_left_app. cbn [fold_left]. rewrite !MiddleTowers.len_fold, repeat_length, (tl_len mm 1 1 (le_n 1)).
  cbn [len]. replace (S 1 + 2 * S k) with (S (S (S 1 + 2 * k))) by lia. replace (0 + S 1 + 2 * k) with (S 1 + 2 * k) by lia. reflexivity.
Qed.
Lemma poles1 k : poles (tA k) = vctx 1 (tl_ k). Proof. unfold poles. now rewrite sphere1. Qed.
Lemma generic1 k : generic (tA k) = tA k. Proof. unfold generic. now rewrite sphere1. Qed.
Lemma boundary1 k : boundary (tA k) = ids (S 1 + 2 * k). Proof. unfold boundary. now rewrite sphere1. Qed.
Lemma poles_len1 k : len (poles (tA k)) = S 1 + 2 * k.
Proof. rewrite poles1, vctx_len, (tl_len mm 1 1 (le_n 1)). reflexivity. Qed.
Lemma disk1 k : disk (tA k) = dk k.
Proof. unfold disk, MiddleTowersKernel.dk, vctx. rewrite poles1, generic1. unfold vctx. now rewrite app_assoc, (fold_left_app _ (repeat star (S 1) ++ tl_ k) [tA k]). Qed.
Theorem refl_tA1 (cell : coh_name -> K) k : 1 <= k ->
  refl_ cell (generic (tA k)) (top (tA k)) = former (cell plain_name) (index (dk k) (reflT mm 1 1 k) (dk k) (reflT mm 1 1 k) (ids (len (dk k)))) (ids (len (dk k))).
Proof.
  intros l. unfold top. rewrite poles_len1, generic1. unfold Contract.refl_. rewrite refl_at_S, poles_len1, poles1, generic1, boundary1.
  change (extend (vctx 1 (tl_ k)) (tA k)) with (fold_left extend [tA k] (vctx 1 (tl_ k))). unfold vctx. rewrite <- fold_left_app, <- app_assoc. fold (vctx 1 (tl_ k ++ [tA k])). fold (MiddleTowersKernel.dk mm 1 1 k).
  unfold coherence. rewrite (dk_contract mm 1 1 (le_n 1)).
  cbn [option_map]. unfold arranged. rewrite (dk_pure mm 1 1 (le_n 1) k l), orb_true_r. rewrite (proj1 (subst_ids _)), (dk_len mm 1 1 (le_n 1)). reflexivity.
Qed.
End First.

(* In the kernel *)
Section InKernel.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
Local Abbreviation K := (head N).
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Lemma no_def_rule c : defs (@rule N c) = None.
Proof. destruct (rule_has_row eqn eqs c) as (ix & r & f). exact (proj1 apart _ _ _ f). Qed.
Lemma no_def_mm p : defs (@multimap N p) = None.
Proof.
  destruct p as [m| |a b c]; [refine (proj1 apart (multimap (mm_list m)) d_nil {| premises := []; arity := stars (S (S m)); result := star |} eq_refl)
    |refine (proj1 apart (multimap mm_nil) d_nil {| premises := []; arity := empty; result := star |} eq_refl)
    |refine (proj1 apart (multimap (mm_psub a b c)) d_nil {| premises := []; arity := psub_arity (@multimap N) a b c; result := psub_result (@multimap N) a b c |} eq_refl)].
Qed.
Lemma has_mm p ix : term_rows K T (@multimap N p) ix = mm_rows (@multimap N) p ix.
Proof. cbn [term_rows with_definitions]. now rewrite no_def_mm. Qed.
Local Abbreviation mm := (@multimap N).
Local Abbreviation vw := (@as_multimap N).
Local Abbreviation R := (@rule N).
Lemma width_seq m : 2 <= m -> mm_width vw (objlist mm (seq 0 m)) = m.
Proof. intros t. destruct m as [|[|m]]; [lia|lia|]. cbn [seq objlist length]. rewrite length_seq. cbn. lia. Qed.
Variables (n g : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis first : 1 <= g.
Hypothesis one : 1 <= n.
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
Lemma gap_tA k : gap_ok (width K T) (tA k) g = true.
Proof.
  destruct k as [|k].
  - cbn [Typing.width with_definitions kernel]. change (tA 0) with (arr star (objlist mm (seq 0 n)) (var (K := K) n)). cbn [gap_ok]. apply Nat.leb_le.
    pose proof (Nat.le_max_l 1 (mm_width vw (objlist mm (seq 0 n)))). destruct (Nat.le_gt_cases g 1) as [g1|g2]; [lia|].
    unfold gap_valid in valid. apply orb_true_iff in valid as [v|v]; [apply Nat.leb_le in v; lia|apply Nat.ltb_lt in v]. rewrite width_seq by lia. lia.
  - rewrite (tA_S mm n g first). destruct (tA_form mm n g first k) as (C & t & u & h & e). rewrite e. cbn [gap_ok]. apply Nat.eqb_refl.
Qed.
Lemma tower_typed k : ok_ctx _ T (vctx n (tl_ k)) * ok_ty _ T (vctx n (tl_ k)) (tA k).
Proof.
  induction k as [|k [c a]].
  - change (vctx n (tl_ 0)) with (vctx n (K := K) []). rewrite stars_vctx. split; [apply stars_ctx|]. apply (hom_typed T mm has_mm).
    + destruct n; [lia|discriminate].
    + apply seq_stars. intros v lv. rewrite <- stars_vctx. apply vctx_star. lia.
    + rewrite <- stars_vctx. apply vctx_star. lia.
  - assert (ev : vctx n (tl_ (S k)) = extend (extend (vctx n (tl_ k)) (tA k)) (tA k)).
    { rewrite (tl_S mm n g). unfold vctx. now rewrite app_assoc, fold_left_app. }
    rewrite ev. pose proof (vctx_len n (tl_ k)) as lc. rewrite (tl_len mm n g first) in lc.
    assert (c1 : ok_ctx _ T (extend (vctx n (tl_ k)) (tA k))) by now constructor.
    split; [constructor; [exact c1|now apply wk_ty]|].
    set (G2 := extend (extend (vctx n (tl_ k)) (tA k)) (tA k)).
    assert (w : ok_ty _ T G2 (tA k)) by (apply wk_ty; [exact c1|apply wk_ty; assumption]).
    assert (v1 : lookup G2 (S n + 2 * k) = Some (tA k)) by (rewrite <- lc; apply lookup_wk, lookup_last).
    assert (v2 : lookup G2 (S (S n + 2 * k)) = Some (tA k)).
    { replace (S (S n + 2 * k)) with (len (extend (vctx n (tl_ k)) (tA k))) by (cbn [len]; lia). apply lookup_last. }
    rewrite (tA_S mm n g first). pose proof (gap_tA k) as gt. clearbody G2. revert gt w v1 v2. generalize (tA k). generalize first. destruct g as [|g']; [lia|]. intros _ B gt w v1 v2.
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
  - rewrite (tA_S mm n g first). cbn [mixed_ty_with mixed_tm_with]. now rewrite IH.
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
  intros l. unfold classic. apply andb_false_iff. right. unfold reflT. destruct k as [|k]; [lia|]. rewrite (tA_S mm n g first).
  generalize first. destruct g as [|g']; [lia|]. intros _. reflexivity.
Qed.
Lemma accept_dk k : 1 <= k -> accept eqn (dk k) (reflT mm n g k) = true.
Proof.
  intros l. unfold accept, tree_accept. rewrite (classic_dk k l). apply orb_true_iff. right. cbn [negb andb]. pose proof (refl_word vw mm (fun _ => eq_refl) R (same_head eqn) n g valid first k l) as w.
  unfold MiddleTowersKernel.dk. unfold reflT in *. unfold tree_side. rewrite w. apply orb_true_r.
Qed.
Lemma top_lookup k : lookup (dk k) (S n + 2 * k) = Some (tA k).
Proof.
  unfold MiddleTowersKernel.dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left]. pose proof (vctx_len n (tl_ k)) as lc. rewrite (tl_len mm n g first) in lc.
  unfold vctx in lc. rewrite <- lc. apply lookup_last.
Qed.
(* refl's coherence over the disk of the tower is typed *)
Theorem refl_former_ok k : 1 <= k ->
  ok_tm _ T (dk k) (former (R plain_name) (index (dk k) (reflT mm n g k) (dk k) (reflT mm n g k) (ids (len (dk k)))) (ids (len (dk k)))) (reflT mm n g k).
Proof.
  intros l.
  assert (ty : ok_ty _ T (dk k) (reflT mm n g k)).
  { apply eqv_ok; [apply dk_typed|..]; constructor; apply top_lookup. }
  assert (ids_ok : ok_sub _ T (dk k) (ids (len (dk k))) (dk k)) by (apply ids_into; [now intros|apply dk_typed]).
  apply (by_row T (dk k) _ _ {| premises := [is_sub (dk k) (ids (len (dk k))) (dk k)]; arity := dk k; result := reflT mm n g k |}).
  - cbn [term_rows with_definitions]. rewrite no_def_rule. cbn [term_rows kernel kernel_rows]. pose proof (plain_row_with R (same_head eqn) (same_head_refl eqn eqr) in_patterns (accept eqn) (dk k) (reflT mm n g k) _ _ _ (dk_full mm n g first R k l)) as e.
    rewrite (proj1 (subst_ids _)) in e. rewrite e, mixed_dk, (accept_dk k l). assert (mr : mty (reflT mm n g k) = true) by (unfold reflT; cbn [mixed_ty_with mixed_tm_with]; now rewrite mixed_tA). now rewrite mr.
  - exact ty.
  - apply dk_typed.
  - repeat constructor; [apply dk_typed|exact ids_ok].
  - exact ids_ok.
  - apply (proj1 (subst_ids _)).
Qed.
(* |c| at gap g over the tower: the coherence over Θ, y : B, c : top ≡ y of type
   top →_g y, with Θ the disk of the tower and B its generic cell *)
Definition aD k := motive_ctx (dk k) (tA k) (var (S n + 2 * k)).
Definition aT k := arrg (tA k) (var (S n + 2 * k)) (var (S (S n + 2 * k))) g.
Lemma dk_lenK k : len (dk k) = S (S n + 2 * k). Proof. exact (dk_len mm n g first k). Qed.
Lemma tA_dk k : ok_ty _ T (dk k) (tA k).
Proof. destruct (tower_typed k) as [c a]. unfold MiddleTowersKernel.dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left]. now apply wk_ty. Qed.
Lemma top_dk k : ok_tm _ T (dk k) (var (S n + 2 * k)) (tA k). Proof. constructor. apply top_lookup. Qed.
Section Arrow.
Variable k : nat.
Hypothesis rk : ok_tm _ T (dk k) (refl_ R (tA k) (var (S n + 2 * k))) (eqv (tA k) (var (S n + 2 * k)) (var (S n + 2 * k))).
Local Abbreviation m := (S n + 2 * k).
Local Abbreviation st := (start R (dk k) (tA k) (var m)).
Lemma arrow_contracted : contraction R all (aD k) = Some (dk k, st, ids (len (dk k))).
Proof.
  pose proof (dk_typed k) as w. apply contraction_motive.
  - exact (ctx_scope K T _ w).
  - exact (ty_scope K T _ _ (tA_dk k)).
  - exact (tm_scope K T _ _ _ (top_dk k)).
  - exact (tm_scope K T _ _ _ rk).
  - split; [|split; [destruct (tA_form mm n g first k) as (C & t & u & h & e); now rewrite e|split; reflexivity]].
    intros c lc. destruct (lookup (dk k) c) as [B|] eqn:e; [|reflexivity]. destruct (dk_lookup mm n g first k c B e) as [->|[j ->]]; [reflexivity|].
    destruct (tA_form mm n g first j) as (C & t & u & h & e'). now rewrite e'.
Qed.
(* the disk is kept as it is: from k = 1 on it is not pure; at k = 0 it is one map, a
   former (not pure) for n ≠ 1 and the pasting context x, y, f : x → y for n = 1 *)
Lemma dk_kept : is_pasting (dk k) || negb (pure_ctx (dk k)) = true.
Proof.
  destruct k as [|k']; [|rewrite (dk_pure mm n g first (S k') ltac:(lia)); apply orb_true_r].
  destruct n as [|[|n']]; [lia|reflexivity|]. apply orb_true_iff. right. unfold MiddleTowersKernel.dk, vctx. rewrite fold_left_app.
  cbn [tl_ twr fst snd app fold_left pure_ctx]. change (MiddleTowers.tA mm (S (S n')) g 0) with (arrg star (objlist mm (seq 0 (S (S n')))) (var (S (S n'))) 0). cbn [seq objlist pure_ty pure_tm]. now rewrite andb_false_r.
Qed.
Lemma arrow_full : full_contraction R (aD k) = Some (dk k, st, ids (len (dk k))).
Proof. unfold full_contraction. rewrite arrow_contracted. cbn [option_map]. unfold arranged. now rewrite dk_kept. Qed.
Lemma arrow_at_disk : subst_ty (aT k) st = unitT mm n g k.
Proof.
  pose proof (ty_scope K T _ _ (tA_dk k)) as inside. rewrite dk_lenK in inside.
  unfold aT, unitT, top_, start. cbn [subst_ty]. rewrite dk_lenK.
  rewrite !(proj1 unused); [|cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more (S m) _ _) _ inside); lia..].
  rewrite (proj1 (subst_ids _)). cbn [subst_tm]. f_equal.
  - rewrite !sub_before by (cbn [sub_len]; rewrite ids_len; lia). apply ids_lookup.
  - rewrite sub_before by (cbn [sub_len]; rewrite ids_len; lia). apply sub_last, ids_len.
Qed.
Lemma unit_classic : classic R (same_head eqn) (dk k) (unitT mm n g k) = false.
Proof.
  unfold classic. apply andb_false_iff. right. unfold unitT. generalize first. destruct g as [|g']; [lia|]. intros _. reflexivity.
Qed.
Lemma unit_accept : accept eqn (dk k) (unitT mm n g k) = true.
Proof.
  unfold accept, tree_accept. rewrite unit_classic. apply orb_true_iff. right. cbn [negb andb].
  destruct k as [|k'].
  - (* a unit at a map: the operation case at the map, over its own tree *)
    pose proof (op_one vw mm (fun _ => eq_refl) n) as w. unfold MiddleTowersKernel.dk, unitT. cbn [tl_ tA twr fst snd app].
    generalize first. destruct g as [|g']; [lia|]. intros _. unfold hom_n, mm_hom in *. unfold tree_side, coh_case. cbn [maps_under]. now rewrite w.
  - pose proof (unit_word vw mm (fun _ => eq_refl) R (same_head eqn) n g valid first (S k') ltac:(lia)) as w. unfold MiddleTowersKernel.dk.
    revert w. unfold unitT. destruct (tA_form mm n g first (S k')) as (C & t & u & h & e). rewrite e. intros w.
    generalize first. destruct g as [|g']; [lia|]. intros _. unfold tree_side. rewrite w. now rewrite !orb_true_r.
Qed.
Lemma aD_ok : ok_ctx _ T (aD k). Proof. apply motive_ok; [apply dk_typed|apply tA_dk|apply top_dk]. Qed.
Lemma aT_ok : ok_ty _ T (aD k) (aT k).
Proof.
  pose proof aD_ok as w. unfold aD, motive_ctx in *. inversion w as [|? ? w1 t1]; subst. inversion w1 as [|? ? w0 t0]; subst.
  unfold aT. rewrite dk_lenK. pose proof (gap_tA k) as gt. assert (wB : ok_ty _ T (extend (extend (dk k) (tA k)) (eqv (tA k) (var m) (var (S m)))) (tA k)).
  { apply wk_ty; [exact w1|]. apply wk_ty; [exact w0|apply tA_dk]. }
  assert (v1 : lookup (extend (extend (dk k) (tA k)) (eqv (tA k) (var m) (var (S m)))) m = Some (tA k)).
  { apply lookup_wk, lookup_wk. apply top_lookup. }
  assert (v2 : lookup (extend (extend (dk k) (tA k)) (eqv (tA k) (var m) (var (S m)))) (S m) = Some (tA k)).
  { apply lookup_wk. rewrite <- dk_lenK. apply lookup_last. }
  revert gt wB v1 v2. generalize (tA k). generalize first. destruct g as [|g']; [lia|]. intros _ B gt wB v1 v2.
  apply ok_gap; [exact gt|exact wB|now constructor|now constructor].
Qed.
Lemma arrow_row : term_rows K T (R plain_name) (index (aD k) (aT k) (dk k) (unitT mm n g k) (ids (len (dk k)))) =
  Some {| premises := [is_sub (dk k) st (aD k)]; arity := aD k; result := aT k |}.
Proof.
  cbn [term_rows with_definitions]. rewrite no_def_rule. cbn [term_rows kernel kernel_rows]. rewrite <- arrow_at_disk.
  rewrite (plain_row_with R (same_head eqn) (same_head_refl eqn eqr) in_patterns (accept eqn) (aD k) (aT k) _ _ _ arrow_full).
  rewrite arrow_at_disk, unit_accept, mixed_dk.
  assert (mA : mty (tA k) = true) by apply mixed_tA.
  assert (mD : mctx (aD k) = true) by (unfold aD, motive_ctx; cbn [mixed_ctx_with mixed_ty_with mixed_tm_with]; now rewrite mixed_dk, mA).
  assert (mT : mty (aT k) = true) by (unfold aT; cbn [mixed_ty_with mixed_tm_with]; now rewrite mA).
  now rewrite mD, mT.
Qed.
Theorem arrow_tower G s a b c : ok_sub _ T G s (vctx n (tl_ k)) -> ok_tm _ T G a (subst_ty (tA k) s) -> ok_tm _ T G b (subst_ty (tA k) s) ->
  ok_tm _ T G c (eqv (subst_ty (tA k) s) a b) ->
  ok_tm _ T G (coh_ R (aD k) (aT k) (sub_extend (sub_extend (sub_extend s a) b) c)) (arrg (subst_ty (tA k) s) a b g).
Proof.
  intros ds da db dc. pose proof (sub_length _ _ _ _ ds) as L. rewrite vctx_len, (tl_len mm n g first) in L.
  pose proof (ty_scope K T _ _ (snd (tower_typed k))) as inside. rewrite vctx_len, (tl_len mm n g first) in inside.
  assert (off : forall r t, m <= sub_len r -> subst_ty (tA k) (sub_extend r t) = subst_ty (tA k) r).
  { intros r t le. apply unused. exact (proj1 (in_more _ _ le) _ inside). }
  unfold coh_, coherence. change (option_map arranged (contract (refl_ R) all (aD k))) with (full_contraction R (aD k)). rewrite arrow_full. cbn zeta.
  rewrite arrow_at_disk.
  replace (arrg (subst_ty (tA k) s) a b g) with (subst_ty (aT k) (sub_extend (sub_extend (sub_extend s a) b) c)).
  - apply (by_row T G _ _ _ _ _ arrow_row); cbn [arity result premises].
    + exact aT_ok.
    + exact aD_ok.
    + apply ok_and; [|constructor]. apply ok_is_sub; [apply dk_typed|]. apply start_ok; [apply dk_typed|apply tA_dk|apply top_dk|exact rk].
    + unfold aD, motive_ctx, MiddleTowersKernel.dk, vctx. rewrite app_assoc, fold_left_app. cbn [fold_left]. fold (vctx n (tl_ k)).
      repeat (apply ok_snoc; [|]); try exact ds; cbn [subst_ty subst_tm]; rewrite ?off by (cbn [sub_len]; lia).
      all: try assumption.
      cbn [len]. rewrite vctx_len, (tl_len mm n g first). rewrite sub_before by (cbn [sub_len]; lia). rewrite !sub_last by (cbn [sub_len]; lia). exact dc.
    + reflexivity.
  - unfold aT. cbn [subst_ty subst_tm]. rewrite !off by (cbn [sub_len]; lia).
    rewrite (sub_before (sub_extend (sub_extend s a) b) c m), (sub_before (sub_extend s a) b m), (sub_last s a m L) by (cbn [sub_len]; lia).
    rewrite (sub_before (sub_extend (sub_extend s a) b) c (S m)), (sub_last (sub_extend s a) b (S m)) by (cbn [sub_len]; lia). reflexivity.
Qed.
End Arrow.
End InKernel.

Section MiddleGood.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Variables (n g : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis middle : 2 <= g.
Lemma two : 2 <= n.
Proof. unfold gap_valid in valid. apply orb_true_iff in valid as [v|v]; [apply Nat.leb_le in v; lia|apply Nat.ltb_lt in v; lia]. Qed.
Theorem refl_good_tA k : 1 <= k -> refl_good (@rule N) T (tA (@multimap N) n g k).
Proof.
  intros l. unfold refl_good. rewrite (refl_tA _ n g two (low1 middle) middle _ k l), (disk_tA _ n g two (low1 middle) middle k l).
  unfold top. rewrite (generic_tA _ n g two (low1 middle) middle k l), (poles_len_tA _ n g two (low1 middle) middle k l).
  exact (refl_former_ok eqn eqs eqr defs apart n g valid (low1 middle) ltac:(pose proof two; lia) k l).
Qed.
End MiddleGood.

Theorem refl_good_first {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true)
  (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs) k : 1 <= k ->
  refl_good (@rule N) (with_definitions (kernel eqn eqs) defs) (tA (@multimap N) 1 1 k).
Proof.
  intros l. unfold refl_good. rewrite (refl_tA1 _ _ k l), disk1. unfold top. rewrite generic1, poles_len1.
  exact (refl_former_ok eqn eqs eqr defs apart 1 1 eq_refl (le_n 1) (le_n 1) k l).
Qed.

(* Every typed cell type of the kernel whose lowest cell is in a middle gap, with no
   ≡ level, has a middle tower as its generic type *)
Section Shapes.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
Local Abbreviation K := (head N).
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Local Abbreviation mm := (@multimap N).
Local Abbreviation R := (@rule N).

Lemma base_shape G src tgt h t u g0 : ok_ty _ T G (arrg (arrg star src tgt h) t u g0) -> 2 <= g0 ->
  {n | gap_valid n g0 = true /\ 2 <= n /\ fst (sphere (arrg (arrg star src tgt h) t u g0)) = (vctx n (tl_ mm n g0 1), tA mm n g0 1)}.
Proof.
  intros d m2. inversion d; subst; [lia|].
  match goal with H : gap_ok _ _ _ = true |- _ => rename H into gt end.
  match goal with H : ok_ty _ _ G (arrg star src tgt h) |- _ => rename H into dB end.
  inversion dB; subst; [|discriminate].
  match goal with H : ok_tm _ _ G src star |- _ => rename H into ds end.
  cbn [gap_ok Typing.width with_definitions kernel] in gt. apply Nat.leb_le in gt.
  destruct src as [i| |k ix l]; [cbn [mm_width] in gt; lia|cbn [mm_width] in gt; lia|].
  destruct ix; [|destruct k; cbn [mm_width] in gt; lia..].
  destruct k; cbn [mm_width as_multimap] in gt; try lia. match goal with |- context [former (multimap ?m0) _ _] => destruct m0 as [m| |] end; cbn [mm_width as_multimap] in gt; try lia.
  inversion ds; subst.
  match goal with H : term_rows _ _ _ _ = Some _ |- _ => rename H into found end.
  match goal with H : ok_sub _ _ G l _ |- _ => rename H into dl end.
  rewrite (has_mm eqn eqs defs apart) in found. cbn [mm_rows] in found. injection found as <-. cbn [arity] in dl.
  pose proof (sub_length _ _ _ _ dl) as L. change (len (extend (extend (stars m) star) star)) with (len (@Multimap.stars K (S (S m)))) in L. rewrite Multimap.stars_len in L.
  exists (S (S m)). split; [|split; [lia|]].
  { unfold gap_valid. apply orb_true_iff. right. apply Nat.ltb_lt. lia. }
  cbn [result subst_ty]. destruct g as [|g']; [lia|].
  assert (two : 2 <= S (S m)) by lia.
  transitivity (fst (sphere (tA mm (S (S m)) (S (S g')) 1))); [|rewrite (sphere_false mm (S (S m)) _ two (low1 m2) m2 1); [reflexivity|lia]].
  rewrite (tA_S mm (S (S m)) _ (low1 m2) 0). change (tA mm (S (S m)) (S (S g')) 0) with (arr star (objlist mm (seq 0 (S (S m)))) (var (K := K) (S (S m)))).
  rewrite (objlist_seq mm (S (S m)) _ two (low1 m2) m2). cbn [sphere_at fst snd]. rewrite L, ids_len. replace (S (S m) - 2) with m by lia. reflexivity.
Qed.
(* kernel_wide (MiddleGaps.v) with definitions *)
Lemma wide : wide_lists T.
Proof.
  split.
  - intros k ix r l found w. cbn [Typing.width with_definitions kernel mm_width] in w.
    destruct ix; [|destruct k; lia..]. destruct k; cbn [as_multimap] in w; try lia.
    lazymatch goal with x : mm_name |- _ => destruct x as [m| |] end; try lia.
    rewrite (has_mm eqn eqs defs apart) in found. cbn [mm_rows] in found. injection found as <-. cbn [arity].
    change (@Multimap.stars K (S (S m)) = fold_left extend (repeat star (len (@Multimap.stars K (S (S m))))) empty). now rewrite Multimap.stars_len, stars_fold.
  - intros k ix l _. apply le_n.
Qed.

Fixpoint cells_only (A : Ty K) : bool := match A with star => true | arrg B _ _ _ => cells_only B | eqv _ _ _ => false end.
Definition top_gap (A : Ty K) : nat := match A with arrg _ _ _ g => g | _ => 0 end.
Lemma vctx_step n0 l (B : Ty K) : vctx n0 (l ++ [B; B]) = extend (extend (vctx n0 l) B) B.
Proof. unfold vctx. now rewrite app_assoc, fold_left_app. Qed.
Theorem mid_shape G A : ok_ty _ T G A -> cells_only A = true -> low_gaps A = false ->
  {n & {g & {k | gap_valid n g = true /\ 2 <= n /\ 2 <= g /\ 1 <= k /\ top_gap A = g /\ fst (sphere A) = (vctx n (tl_ mm n g k), tA mm n g k)}}}.
Proof.
  induction A as [|B IH t u g0|B IH t u]; intros d co lg; [discriminate| |discriminate].
  cbn [cells_only] in co. destruct B as [|C c1 c2 h|C c1 c2]; [|..|discriminate].
  - inversion d; subst; [discriminate|]. match goal with H : gap_ok _ _ _ = true |- _ => discriminate H end.
  - assert (dB : ok_ty _ T G (arrg C c1 c2 h)) by (inversion d; subst; assumption).
    destruct (Compare_dec.le_lt_dec g0 1) as [g01|g02].
    + exfalso. cbn [low_gaps] in lg. replace (Nat.leb g0 1) with true in lg by (symmetry; now apply Nat.leb_le). cbn [andb] in lg.
      destruct (IH dB co lg) as (n & g & k & _ & _ & m2 & _ & tg & _). cbn [top_gap] in tg. subst h.
      destruct C as [|D d1 d2 h'|D d1 d2].
      * inversion dB; subst; [lia|]. match goal with H : gap_ok _ star _ = true |- _ => discriminate H end.
      * inversion d; subst.
        -- match goal with H : has_arrows _ = true |- _ => cbn [has_arrows] in H end. destruct g; [lia|discriminate].
        -- match goal with H : gap_ok _ _ _ = true |- _ => cbn [gap_ok] in H; apply Nat.eqb_eq in H end. lia.
      * discriminate.
    + destruct C as [|D d1 d2 h'|D d1 d2]; [|..|discriminate].
      * destruct (base_shape G c1 c2 h t u g0 d ltac:(lia)) as (n & v & tw & e). exists n, g0, 1. repeat split; auto; lia.
      * assert (hg : h = g0). { inversion d; subst; [lia|]. match goal with H : gap_ok _ _ _ = true |- _ => cbn [gap_ok] in H; apply Nat.eqb_eq in H end. lia. }
        subst h. assert (lB : low_gaps (arrg (arrg D d1 d2 h') c1 c2 g0) = false) by (cbn [low_gaps]; replace (Nat.leb g0 1) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
        destruct (IH dB co lB) as (n & g & k & v & tw & m2 & k1 & tg & e). cbn [top_gap] in tg. subst g.
        exists n, g0, (S k). split; [exact v|split; [exact tw|split; [exact m2|split; [lia|split; [reflexivity|]]]]].
        rewrite sphere_arrg. replace (match g0 with S (S _) => true | _ => false end) with true by (destruct g0 as [|[|]]; [lia|lia|reflexivity]).
        assert (st : sphere_at true (arrg (arrg D d1 d2 h') c1 c2 g0) = sphere (arrg (arrg D d1 d2 h') c1 c2 g0)).
        { rewrite !sphere_arrg. now destruct g0 as [|[|]]; [lia|lia|]. }
        rewrite st. destruct (sphere (arrg (arrg D d1 d2 h') c1 c2 g0)) as [[P H] s]. cbn [fst] in e. injection e as -> ->. cbn [fst].
        rewrite (tl_S mm n g0), vctx_step, (tA_S mm n g0 (low1 m2)), vctx_len, (tl_len mm n g0 (low1 m2)). reflexivity.
Qed.
(* refl at any cell whose generic cell has a typed refl: refl_typed_at (ContractInduction.v)
   with sphere_ok_wide in place of sphere_ok, so with no condition on the gaps *)
Lemma refl_typed_wide G A a : refl_good R T A -> ok_ty _ T G A -> ok_tm _ T G a A -> ok_tm _ T G (refl_ R A a) (eqv A a a).
Proof.
  intros good ty da. destruct (sphere_ok_wide T G A wide ty) as [[[wP tP] bP] back]. pose proof (sub_length _ _ _ _ bP) as L.
  assert (into : ok_sub _ T G (sub_extend (boundary A) a) (disk A)) by (constructor; [exact bP|now rewrite back]).
  assert (wD : ok_ctx _ T (disk A)) by now constructor.
  pose proof (tm_subst K T _ _ _ into (ctx_scope K T _ wD) _ _ good) as moved. rewrite refl_generic in moved by (rewrite <- L; apply compose_ids).
  cbn [subst_ty] in moved. unfold top in moved. cbn [subst_tm] in moved. rewrite (sub_last _ _ _ L) in moved.
  rewrite (proj1 unused) in moved by (rewrite L; exact (ty_scope K T _ _ tP)). now rewrite back in moved.
Qed.
(* refl at every cell of a typed cell type whose cells are in a middle gap *)
Theorem refl_middle G A a : ok_ty _ T G A -> cells_only A = true -> low_gaps A = false -> ok_tm _ T G a A -> ok_tm _ T G (refl_ R A a) (eqv A a a).
Proof.
  intros d co lg da. apply refl_typed_wide; [|exact d|exact da].
  destruct (mid_shape G A d co lg) as (n & g & k & v & tw & m2 & k1 & _ & e).
  pose proof (refl_good_tA eqn eqs eqr defs apart n g v m2 k k1) as good.
  unfold refl_good, disk, top, poles, generic in *. rewrite e. rewrite (sphere_false mm n g tw (low1 m2) m2 k k1) in good. exact good.
Qed.
(* |c| : a →_g b for c : a ≡ b at a cell type B whose cells are in the gap g ≥ 1,
   with the sphere of B read at g (as MiddleGapsJ.arrow_at) *)
Definition midg (g0 : nat) := match g0 with S (S _) => true | _ => false end.
Definition arrow_gap (g0 : nat) (B : Ty K) (a b c : Tm K) : Tm K := let '(P, G0, s) := sphere_at (midg g0) B in let n0 := len P in
  coh_ R (extend (extend (extend P G0) G0) (eqv G0 (var n0) (var (S n0)))) (arrg G0 (var n0) (var (S n0)) g0) (sub_extend (sub_extend (sub_extend s a) b) c).
(* at the last gap it is the |c| of Contract.v *)
Lemma arrow_gap_0 B a b c : arrow_gap 0 B a b c = arrow_of R B a b c.
Proof. unfold arrow_gap, arrow_of, poles, generic, boundary. cbn [midg]. now destruct (sphere B) as [[P H] s]. Qed.
Lemma arrow_shape G B a b c n g k : gap_valid n g = true -> 1 <= g -> 1 <= n -> 1 <= k ->
  ok_tm _ T (dk mm n g k) (refl_ R (tA mm n g k) (var (S n + 2 * k))) (eqv (tA mm n g k) (var (S n + 2 * k)) (var (S n + 2 * k))) ->
  top_gap B = g -> fst (sphere B) = (vctx n (tl_ mm n g k), tA mm n g k) ->
  ok_ty _ T G B -> ok_tm _ T G a B -> ok_tm _ T G b B -> ok_tm _ T G c (eqv B a b) -> ok_tm _ T G (arrow_gap g B a b c) (arrg B a b g).
Proof.
  intros v f o k1 rk tg e d da db dc.
  destruct (sphere_ok_wide T G B wide d) as [[[wP tP] bP] back].
  assert (ms : sphere_at (midg g) B = sphere B).
  { destruct B as [|C t u h|C t u]; cbn [top_gap] in tg; [lia| |lia]. subst h.
    destruct C as [|C' t' u' h'|C' t' u']; [inversion d; subst; [lia|]; match goal with H : gap_ok _ star _ = true |- _ => discriminate H end| |];
      destruct g as [|[|g']]; first [lia|reflexivity]. }
  unfold arrow_gap. rewrite ms. unfold poles, generic, boundary in *. destruct (sphere B) as [[P H] s]. cbn [fst snd] in *. injection e as -> ->.
  rewrite vctx_len, (tl_len mm n g f).
  assert (edk : dk mm n g k = extend (vctx n (tl_ mm n g k)) (tA mm n g k)) by (unfold dk, vctx; now rewrite app_assoc, fold_left_app).
  pose proof (arrow_tower eqn eqs eqr defs apart n g v f o k rk G s a b c bP) as h.
  rewrite <- back in da, db, dc. rewrite <- back. unfold aD, aT, motive_ctx in h. rewrite edk in h. cbn [len] in h. rewrite vctx_len, (tl_len mm n g f) in h. exact (h da db dc).
Qed.

(* The first gap: a typed cell type with no ≡ level, low gaps and a cell in the first
   gap has the tower of a map with one input as its generic type *)
Lemma first_base G c1 c2 h t u : ok_ty _ T G (arrg (arrg star c1 c2 h) t u 1) ->
  fst (sphere (arrg (arrg star c1 c2 h) t u 1)) = (vctx 1 (tl_ mm 1 1 1), tA mm 1 1 1).
Proof.
  intros d. inversion d; subst. match goal with H : ok_ty _ _ G (arrg star c1 c2 h) |- _ => rename H into dB end.
  inversion dB; subst; [|match goal with H : gap_ok _ star _ = true |- _ => discriminate H end].
  transitivity (fst (sphere (tA mm 1 1 1))); [|now rewrite sphere1]. reflexivity.
Qed.
Theorem first_shape G A : ok_ty _ T G A -> cells_only A = true -> low_gaps A = true -> last_gaps A = false ->
  {k | 1 <= k /\ top_gap A = 1 /\ fst (sphere A) = (vctx 1 (tl_ mm 1 1 k), tA mm 1 1 k)}.
Proof.
  induction A as [|B IH t u g0|B IH t u]; intros d co lw la; [discriminate| |discriminate].
  cbn [cells_only] in co. cbn [low_gaps] in lw. apply andb_true_iff in lw as [g01 lwB]. apply Nat.leb_le in g01.
  destruct B as [|C c1 c2 h|C c1 c2]; [|..|discriminate].
  - inversion d; subst; [discriminate|]. match goal with H : gap_ok _ _ _ = true |- _ => discriminate H end.
  - assert (dB : ok_ty _ T G (arrg C c1 c2 h)) by (inversion d; subst; assumption).
    destruct g0 as [|[|g0]]; [|..|lia].
    + exfalso. cbn [last_gaps] in la. destruct (IH dB co lwB la) as (k & _ & tg & _). cbn [top_gap] in tg. subst h.
      inversion d; subst. match goal with H : has_arrows _ = true |- _ => cbn [has_arrows] in H; discriminate H end.
    + destruct C as [|D d1 d2 h'|D d1 d2]; [|..|discriminate].
      * exists 1. split; [lia|split; [reflexivity|]]. exact (first_base G c1 c2 h t u d).
      * assert (hg : h = 1). { inversion d; subst. match goal with H : gap_ok _ _ _ = true |- _ => cbn [gap_ok] in H; apply Nat.eqb_eq in H end. lia. }
        subst h. assert (lB : last_gaps (arrg (arrg D d1 d2 h') c1 c2 1) = false) by reflexivity.
        destruct (IH dB co lwB lB) as (k & k1 & _ & e).
        exists (S k). split; [lia|split; [reflexivity|]].
        rewrite sphere_arrg. change (match 1 with S (S _) => true | _ => false end) with false.
        destruct (sphere (arrg (arrg D d1 d2 h') c1 c2 1)) as [[P H] s]. cbn [fst] in e. injection e as -> ->. cbn [fst].
        rewrite (tl_S mm 1 1), vctx_step, (tA_S mm 1 1 (le_n 1)), vctx_len, (tl_len mm 1 1 (le_n 1)). reflexivity.
Qed.
(* refl at every cell of a typed cell type whose cells are in the first gap *)
Theorem refl_first G A a : ok_ty _ T G A -> cells_only A = true -> low_gaps A = true -> last_gaps A = false -> ok_tm _ T G a A -> ok_tm _ T G (refl_ R A a) (eqv A a a).
Proof.
  intros d co lw la da. apply refl_typed_wide; [|exact d|exact da].
  destruct (first_shape G A d co lw la) as (k & k1 & _ & e).
  pose proof (refl_good_first eqn eqs eqr defs apart k k1) as good.
  unfold refl_good, disk, top, poles, generic in *. rewrite e. rewrite sphere1 in good. exact good.
Qed.

(* J along a cell c : a ≡_B y whose type B has its cells in a middle gap, into a type
   of cells A in the last gaps, with its comparison cell (InductionEvery.v, J_ok_at and
   J_comp_ok_at, with refl at a from refl_middle) *)
Lemma rows_d c ix r : coh_rows R (same_name K T) c ix = Some r -> deep_index R (same_name K T) c ix = true -> term_rows K T (R c) ix = Some r.
Proof. exact (defined_globular eqn eqs defs apart c ix r). Qed.
Lemma name_refl_d k : same_name K T k k = true. Proof. exact (same_head_refl eqn eqr k). Qed.
Theorem middle_induction P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  cells_only B = true -> low_gaps B = false -> last_gaps A = true ->
  forall G s d b c, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) -> ok_tm _ T G b (subst_ty B s) -> ok_tm _ T G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm _ T G (J R P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. intros wP dB da sA dA co lg lA. exact (J_ok_at R T rows_d name_refl_d P B a A wP dB da sA dA (refl_middle P B a dB co lg da) lA). Qed.
Theorem middle_induction_at_refl P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  cells_only B = true -> low_gaps B = false -> last_gaps A = true ->
  forall G s d, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) ->
  ok_tm _ T G (J_comp R P B a A s d) (eqv (subst_ty (at_refl R P B a A) s) (J R P B a A s d (subst_tm a s) (subst_tm (refl_ R B a) s)) d).
Proof. intros wP dB da sA dA co lg lA. exact (J_comp_ok_at R T rows_d name_refl_d P B a A wP dB da sA dA (refl_middle P B a dB co lg da) lA). Qed.
(* refl at every cell of any typed cell type with no ≡ level, in every gap: the last
   gaps by refl_ok (InductionEvery.v), the first by refl_first, the middle ones by refl_middle *)
Theorem refl_cells G A a : ok_ctx _ T G -> ok_ty _ T G A -> cells_only A = true -> ok_tm _ T G a A -> ok_tm _ T G (refl_ R A a) (eqv A a a).
Proof.
  intros w d co da. destruct (last_gaps A) eqn:la; [exact (refl_ok R T rows_d name_refl_d G A a w d la da)|].
  destruct (low_gaps A) eqn:lw; [exact (refl_first G A a d co lw la da)|exact (refl_middle G A a d co lw da)].
Qed.
Theorem cells_induction P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  cells_only B = true -> last_gaps A = true ->
  forall G s d b c, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) -> ok_tm _ T G b (subst_ty B s) -> ok_tm _ T G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm _ T G (J R P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. intros wP dB da sA dA co lA. exact (J_ok_at R T rows_d name_refl_d P B a A wP dB da sA dA (refl_cells P B a wP dB co da) lA). Qed.
Theorem cells_induction_at_refl P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  cells_only B = true -> last_gaps A = true ->
  forall G s d, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) ->
  ok_tm _ T G (J_comp R P B a A s d) (eqv (subst_ty (at_refl R P B a A) s) (J R P B a A s d (subst_tm a s) (subst_tm (refl_ R B a) s)) d).
Proof. intros wP dB da sA dA co lA. exact (J_comp_ok_at R T rows_d name_refl_d P B a A wP dB da sA dA (refl_cells P B a wP dB co da) lA). Qed.
(* |c| at every cell type with no ≡ level and its cells in a gap g ≥ 1, every dimension:
   between cells (between maps: arrow_maps below) *)
Theorem arrow_cells G B a b c : ok_ty _ T G B -> cells_only B = true -> last_gaps B = false ->
  ok_tm _ T G a B -> ok_tm _ T G b B -> ok_tm _ T G c (eqv B a b) -> ok_tm _ T G (arrow_gap (top_gap B) B a b c) (arrg B a b (top_gap B)).
Proof.
  intros d co la da db dc. destruct (low_gaps B) eqn:lw.
  - destruct (first_shape G B d co lw la) as (k & k1 & tg & e). rewrite tg.
    apply (arrow_shape G B a b c 1 1 k eq_refl (le_n 1) (le_n 1) k1); auto.
    pose proof (refl_good_first eqn eqs eqr defs apart k k1) as good. unfold refl_good, top in good. rewrite disk1, generic1, poles_len1 in good. exact good.
  - destruct (mid_shape G B d co lw) as (n & g & k & v & tw & m2 & k1 & tg & e). rewrite tg.
    apply (arrow_shape G B a b c n g k v (low1 m2) ltac:(lia) k1); auto.
    pose proof (refl_good_tA eqn eqs eqr defs apart n g v m2 k k1) as good. unfold refl_good, top in good.
    rewrite (disk_tA mm n g tw (low1 m2) m2 k k1), (generic_tA mm n g tw (low1 m2) m2 k k1), (poles_len_tA mm n g tw (low1 m2) m2 k k1) in good. exact good.
Qed.

(* |c| with the sphere of B read at g, from refl at the generic type of the tower over
   the disk: as arrow_shape, with sphere_at (midg g) in place of sphere *)
Lemma arrow_sphere G B a b c n g k : gap_valid n g = true -> 1 <= g -> 1 <= n ->
  ok_tm _ T (dk mm n g k) (refl_ R (tA mm n g k) (var (S n + 2 * k))) (eqv (tA mm n g k) (var (S n + 2 * k)) (var (S n + 2 * k))) ->
  (midg g = true -> {g' | gap_ok (width K T) B (S (S g')) = true}) ->
  fst (sphere_at (midg g) B) = (vctx n (tl_ mm n g k), tA mm n g k) ->
  ok_ty _ T G B -> ok_tm _ T G a B -> ok_tm _ T G b B -> ok_tm _ T G c (eqv B a b) -> ok_tm _ T G (arrow_gap g B a b c) (arrg B a b g).
Proof.
  intros v f o rk pm e d da db dc. pose proof (sphere_ok_at T (midg g) G B wide d pm) as h0.
  unfold arrow_gap. destruct (sphere_at (midg g) B) as [[P H] s]. destruct h0 as [[[wP tP] bP] back]. cbn [fst] in e. injection e as -> ->.
  rewrite vctx_len, (tl_len mm n g f).
  assert (edk : dk mm n g k = extend (vctx n (tl_ mm n g k)) (tA mm n g k)) by (unfold dk, vctx; now rewrite app_assoc, fold_left_app).
  pose proof (arrow_tower eqn eqs eqr defs apart n g v f o k rk G s a b c bP) as h.
  rewrite <- back in da, db, dc. rewrite <- back. unfold aD, aT, motive_ctx in h. rewrite edk in h. cbn [len] in h. rewrite vctx_len, (tl_len mm n g f) in h. exact (h da db dc).
Qed.
(* The sphere of a map type read at a gap g ≥ 1 of the cells between its maps: the map
   from n objects to one, with n = 1 at the first gap (first_base) and n ≥ 2 above it
   (base_shape) *)
Lemma map_shape G x y h a b g : ok_ty _ T G (arrg (arrg star x y h) a b g) -> 1 <= g ->
  {n | gap_valid n g = true /\ 1 <= n /\ fst (sphere_at (midg g) (arrg star x y h)) = (vctx n (tl_ mm n g 0), tA mm n g 0)}.
Proof.
  intros d f.
  assert (inner : forall n g0, 1 <= g0 -> fst (sphere (arrg (arrg star x y h) a b g0)) = (vctx n (tl_ mm n g0 1), tA mm n g0 1) ->
    fst (sphere_at (midg g0) (arrg star x y h)) = (vctx n (tl_ mm n g0 0), tA mm n g0 0)).
  { intros n g0 f0 e. rewrite sphere_arrg in e. rewrite (tl_S mm n g0), vctx_step in e.
    replace (match g0 with S (S _) => true | _ => false end) with (midg g0) in e by (destruct g0 as [|[|]]; reflexivity).
    destruct (sphere_at (midg g0) (arrg star x y h)) as [[P H] s]. cbn [fst] in *. injection e as e1 e2. now subst. }
  destruct g as [|[|g']]; [lia| |].
  - exists 1. split; [reflexivity|split; [lia|]]. apply inner; [lia|]. exact (first_base G x y h a b d).
  - destruct (base_shape G x y h a b (S (S g')) d ltac:(lia)) as (n & v & tw & e). exists n. split; [exact v|split; [lia|]]. exact (inner n (S (S g')) ltac:(lia) e).
Qed.
(* |c| : a →_g b for c : a ≡ b between maps a, b : x → y, at every gap g ≥ 1 that the
   type a →_g b allows (at g = 0 it is arrow_of): the coherence over the disk of one map,
   a unit there, accepted by the operation case at the map (MiddleTowers.op_one) *)
Theorem arrow_maps G x y h a b c g : ok_ty _ T G (arrg (arrg star x y h) a b g) -> 1 <= g ->
  ok_tm _ T G a (arrg star x y h) -> ok_tm _ T G b (arrg star x y h) -> ok_tm _ T G c (eqv (arrg star x y h) a b) ->
  ok_tm _ T G (arrow_gap g (arrg star x y h) a b c) (arrg (arrg star x y h) a b g).
Proof.
  intros d f da db dc. destruct (map_shape G x y h a b g d f) as (n & v & o & e).
  assert (dB : ok_ty _ T G (arrg star x y h)) by (inversion d; subst; assumption).
  apply (arrow_sphere G _ a b c n g 0 v f o); auto.
  - apply (refl_ok R T rows_d name_refl_d); [exact (dk_typed eqn eqs defs apart n g v f o 0)|exact (tA_dk eqn eqs defs apart n g v f o 0)|reflexivity|exact (top_dk eqn eqs defs n g f 0)].
  - intros m. destruct g as [|[|g']]; try discriminate m. exists g'. inversion d; subst. match goal with H : gap_ok _ _ _ = true |- _ => exact H end.
Qed.
End Shapes.
