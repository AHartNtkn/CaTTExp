(* The order of Γ₀ (Core/Contract.v) is the only one that a pasting context can have:
   if what is left of Δ is a pasting context when it is listed as xs, for any xs, then
   that is the list that the rule computes ([arranged_found]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteOrder.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Maps Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps.
Import ListNotations.
Local Notation E := Empty_set.

Section Arrange.
Context {K : Type} (cell : coh_name -> K).
Lemma plain_lookup (G : Ctx K) i : Old.lookup (plain_ctx G) i = option_map plain_ty (lookup G i).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [plain_ctx Old.lookup lookup]. rewrite plain_length. now destruct (Nat.eqb i (len G)). Qed.
Lemma ctx_ext (G H : Ctx K) : len G = len H -> (forall i, i < len G -> lookup G i = lookup H i) -> G = H.
Proof.
  revert H. induction G as [|G IH A]; intros [|H B] l e; try discriminate; [reflexivity|]. cbn [len] in *. injection l as l. f_equal.
  - apply IH; [exact l|]. intros i lt. specialize (e i ltac:(lia)). now rewrite !lookup_down in e by lia.
  - specialize (e (len G) ltac:(lia)). rewrite lookup_top in e. rewrite l, lookup_top in e. now injection e.
Qed.
Lemma context_lookup (As : list (Ty K)) x : lookup (context As) x = nth_error As x.
Proof.
  induction As as [|A As IH] using rev_ind; [now destruct x|]. rewrite context_snoc. cbn [lookup]. rewrite context_len. destruct (Nat.eqb_spec x (length As)) as [->|ne].
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite IH. destruct (Nat.lt_ge_cases x (length As)); [now rewrite nth_error_app1|]. rewrite !(proj2 (nth_error_None _ _)); [reflexivity|rewrite length_app; cbn; lia|lia].
Qed.
Lemma pure_context (As : list (Ty K)) : pure_ctx (context As) = forallb pure_ty As.
Proof. induction As as [|A As IH] using rev_ind; [reflexivity|]. rewrite context_snoc, forallb_app. cbn [pure_ctx forallb]. now rewrite IH, andb_true_r. Qed.
Lemma plain_context (As : list (Ty K)) : plain_ctx (context As) = PasteOrder.listed (map plain_ty As).
Proof. unfold PasteOrder.listed. induction As as [|A As IH] using rev_ind; [reflexivity|]. rewrite context_snoc, map_app, fold_left_app. cbn [plain_ctx map fold_left]. now rewrite IH. Qed.
Lemma plain_vars (l : list nat) : plain_sub (arguments (map (var (K := K)) l)) = PasteOrder.names l.
Proof. unfold PasteOrder.names. induction l as [|x l IH] using rev_ind; [reflexivity|]. rewrite !map_app, fold_left_app. cbn [map fold_left]. rewrite arguments_snoc. cbn [plain_sub plain_tm]. now rewrite IH. Qed.
Lemma args_inj (xs ys : list nat) : arguments (map (var (K := K)) xs) = arguments (map var ys) -> xs = ys.
Proof. intros e. apply (f_equal sub_vars) in e. now rewrite !vars_arguments in e. Qed.
(* A renaming keeps purity. *)
Lemma pure_ren (l : list nat) : let r := arguments (map (var (K := K)) l) in
  (forall A, pure_ty (subst_ty A r) = true -> pure_ty A = true) /\ (forall t, pure_tm (subst_tm t r) = true -> pure_tm t = true) /\ (forall s, pure_sub (compose s r) = true -> pure_sub s = true).
Proof.
  intros r. apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose pure_ty pure_tm pure_sub] in *; auto; rewrite ?andb_true_iff in *; intuition auto.
Qed.
Lemma index_map (f : nat -> nat) y xs : (forall x, In x xs -> f x = f y -> x = y) -> index_in (f y) (map f xs) = index_in y xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. intros h. cbn. destruct (Nat.eqb_spec x y) as [->|ne]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (f x) (f y)) as [e|_]; [destruct ne; apply h; [now left|exact e]|].
  f_equal. apply IH. intros z iz. apply h. now right.
Qed.
Lemma index_inj ys x y : In x ys -> In y ys -> index_in x ys = index_in y ys -> x = y.
Proof. intros hx hy e. apply PasteOrder.index_spec in hx as [_ hx]. apply PasteOrder.index_spec in hy as [_ hy]. now rewrite <- hx, <- hy, e. Qed.
Lemma list_nth (ys : list nat) : map (fun i => nth i ys 0) (seq 0 (length ys)) = ys.
Proof.
  induction ys as [|y ys IH] using rev_ind; [reflexivity|]. rewrite length_app, Nat.add_1_r, seq_S, map_app. cbn. rewrite app_nth2, Nat.sub_diag by lia. f_equal.
  rewrite <- IH at 2. apply map_ext_in. intros i ii. apply in_seq in ii. now rewrite app_nth1 by lia.
Qed.

Theorem arranged_found D (iD : ctx_in D = true) G k l ys xs : contraction cell all D = Some (G, k, l) -> l = arguments (map (var (K := K)) ys) ->
  NoDup xs -> incl xs ys -> length xs = length ys -> let keep := arguments (map var xs) in
  pure_ctx (laid_out D k l keep xs) = true -> is_pasting (laid_out D k l keep xs) = true -> full_contraction cell D = Some (laid_out D k l keep xs, compose k (reordering l keep), keep).
Proof.
  intros c el ndx inx lxy keep pu ps. destruct (contract_names _ _ _ _ _ _ c) as (s & ys' & _ & el' & nd & left_ & _ & eG).
  assert (ys' = ys) as -> by (apply args_inj; now rewrite <- el', el). destruct (contraction_scope cell D iD _ _ _ _ c) as [Lk sk].
  assert (iny : incl ys xs) by (apply NoDup_length_incl; [exact ndx|lia|exact inx]).
  assert (lG : len G = length ys) by (now rewrite eG, context_len, length_map).
  assert (er : reordering l keep = arguments (map var (map (fun y => index_in y xs) ys))) by (unfold keep; now rewrite el, reordering_vars, map_map).
  set (B x := subst_ty (entry D x) k) in *.
  assert (pB : forall x, In x ys -> pure_ty (B x) = true).
  { intros x h. unfold laid_out in pu. rewrite pure_context, forallb_forall in pu. specialize (pu _ (in_map _ _ _ (iny x h))). cbn beta in pu. rewrite er in pu. now apply pure_ren in pu. }
  assert (pG : pure_ctx G = true) by (rewrite eG, pure_context, forallb_forall; intros A h; apply in_map_iff in h as [x [<- h]]; auto).
  set (o := map (fun x => index_in x ys) xs).
  assert (at_ : forall x, In x ys -> Old.lookup (plain_ctx G) (index_in x ys) = Some (plain_ty (B x))).
  { intros x h. apply PasteOrder.index_spec in h as [h1 h2]. rewrite plain_lookup, eG, context_nth by (now rewrite length_map). cbn [option_map].
    rewrite (nth_indep _ star (B 0)), (map_nth B) by (now rewrite length_map). unfold PasteOrder.index_in in *. now rewrite h2. }
  assert (all_ : PasteOrder.lists_all (Old.len (plain_ctx G)) o = true).
  { unfold PasteOrder.lists_all. rewrite plain_length, lG. unfold o at 1. rewrite length_map, lxy, Nat.eqb_refl. apply forallb_forall. intros i ii. apply in_seq in ii. apply existsb_exists. exists i. split; [|apply Nat.eqb_refl].
    rewrite <- (index_nth ys i nd) by lia. apply (in_map (fun x => index_in x ys)), iny, nth_In. lia. }
  assert (same_names : map (fun i => index_in i o) (seq 0 (length ys)) = map (fun y => index_in y xs) ys).
  { rewrite <- (list_nth ys) at 2. rewrite map_map. apply map_ext_in. intros i ii. apply in_seq in ii. unfold o. rewrite <- (index_nth ys i nd) at 1 by lia.
    apply (index_map (fun x => index_in x ys)). intros x h. apply index_inj; [auto|apply nth_In; lia]. }
  assert (sorted : PasteOrder.sorted_ctx (plain_ctx G) o = plain_ctx (laid_out D k l keep xs)).
  { unfold PasteOrder.sorted_ctx, laid_out. rewrite plain_context. f_equal. unfold o at 2. rewrite !map_map. apply map_ext_in. intros x h. apply inx in h. unfold PasteOrder.entry_in. rewrite at_ by exact h.
    rewrite plain_subst by (now apply pB). f_equal. rewrite er, plain_vars. f_equal. now rewrite plain_length, lG. }
  assert (below : forall p s t, PasteOrder.edge (plain_ctx G) p = Some (s, t) -> s < Old.len (plain_ctx G) /\ t < Old.len (plain_ctx G)).
  { intros p a b e. rewrite plain_length. unfold PasteOrder.edge in e. rewrite plain_lookup in e. destruct (lookup G p) as [A|] eqn:e1; [|discriminate]. cbn [option_map] in e.
    assert (iA : ty_in (len G) A = true).
    { rewrite eG, context_lookup in e1. apply nth_error_In in e1. apply in_map_iff in e1 as [x [<- h]]. unfold B. apply left_ in h as [lx _]. apply subst_in; [|now rewrite lG, <- (length_map (var (K := K))), <- (arguments_length (map var ys)), <- el].
      rewrite Lk. unfold entry. destruct (lookup D x) as [A|] eqn:e2; [exact (lookup_scope D x A iD e2)|reflexivity]. }
    assert (pA : pure_ty A = true) by (exact (pure_lookup _ _ _ pG e1)). destruct A as [|C u v []|]; try discriminate. cbn [plain_ty pure_ty ty_in] in *. apply andb_true_iff in pA as [_ pA]. apply andb_true_iff in pA as [pa pb]. apply andb_true_iff in iA as [_ iA]. apply andb_true_iff in iA as [ia ib].
    destruct u; try discriminate. destruct v; try discriminate. cbn [plain_tm tm_in] in *. injection e as <- <-. now apply Nat.ltb_lt in ia, ib. }
  assert (can : PasteOrder.canonical no_name (plain_ctx G) = o).
  { apply PasteOrder.canonical_found; [intros []|exact below|exact all_|]. now rewrite sorted. }
  unfold full_contraction. rewrite c. cbn [option_map]. f_equal. destruct (arranged (G, k, l)) as [[G0 k0] keep'] eqn:e. destruct (arranged_ok _ _ _ _ _ _ _ _ _ c e) as [-> (_ & xs' & _ & _ & _ & ek & _ & _ & _ & _ & _ & ->)].
  assert (keep' = keep) as ->; [|unfold keep in ek; apply args_inj in ek; now subst xs'].
  unfold arranged in e. destruct (is_pasting G) eqn:pp.
  - injection e as _ _ <-. unfold keep. rewrite el. do 2 f_equal. unfold is_pasting in pp. rewrite (PasteOrder.canonical_pasting _ _ pp), plain_length, lG in can.
    rewrite <- (list_nth ys), can. unfold o. rewrite map_map. rewrite <- (map_id xs) at 2. apply map_ext_in. intros x h. now apply PasteOrder.index_spec, inx.
  - rewrite pG in e. cbn [negb orb] in e. injection e as _ _ <-. unfold keep. f_equal. rewrite can. unfold o. rewrite map_map. apply map_ext_in. intros x h. apply inx, PasteOrder.index_spec in h as [h1 h2]. rewrite el, lookup_arguments by exact h1. f_equal. exact h2.
Qed.
End Arrange.
