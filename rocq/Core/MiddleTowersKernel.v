(* refl at middle towers in the kernel (S127 (i)): the coherence of refl over the
   disk of a tower of cells in a middle gap of a map, in every dimension. The input
   word accepts it (Core/MiddleTowers.v, refl_word); here the rest of the row. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.ContractRun Core.ContractInduction Core.Multimap Core.PlanarTree Core.Kernel Core.MiddleTowers.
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
Theorem refl_tA (cell : coh_name -> K) k : 1 <= k ->
  refl_ cell (generic (tA k)) (top (tA k)) = former (cell plain_name) (index (dk k) (reflT mm n g k) (dk k) (reflT mm n g k) (ids (len (dk k)))) (ids (len (dk k))).
Proof.
  intros l. unfold top. rewrite (poles_len_tA k l), (generic_tA k l). unfold Contract.refl_. rewrite refl_at_S, (poles_len_tA k l), (poles_tA k l), (generic_tA k l), (boundary_tA k l).
  change (extend (vctx n (tl_ k)) (tA k)) with (fold_left extend [tA k] (vctx n (tl_ k))). unfold vctx. rewrite <- fold_left_app, <- app_assoc. fold (vctx n (tl_ k ++ [tA k])). fold (dk k).
  unfold coherence. rewrite contract_nothing.
  - cbn [option_map]. unfold arranged. rewrite (dk_pure k l), orb_true_r. rewrite (proj1 (subst_ids _)), dk_len. reflexivity.
  - intros c lc. destruct (to_go _ (dk k) _ c) eqn:t; [|reflexivity]. apply to_go_ok in t as (_ & _ & B & a & b & e).
    destruct (dk_lookup k c _ e) as [d|[j d]]; [discriminate|]. destruct (tA_form mm n g middle j) as (C & t' & u' & h & e'). congruence.
Qed.
End Spheres.
