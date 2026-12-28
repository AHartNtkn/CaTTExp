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
End Spheres.
