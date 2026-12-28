(* D and pasting contexts of dimension 1.

   D reverses the cells of dimension 2 and above, so it keeps a pasting context of objects and
   1-cells: the dual context is the same one, and no entry moves ([flat_dual]). Used for the value
   of a coherence that is read at its contraction (Core/ContractDualPlanarCases.v, S146). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Pasting PasteTree PastingCheck PasteDual.
From CaTTExp Require Import Core.Syntax Core.Pure Core.Side Core.DualCoh Core.Contract Core.ContractDual.
Import ListNotations.

(* A forest of depth one *)
Fixpoint flat (f : PasteTree.forest) : bool := match f with
  | PasteTree.leaf => true | PasteTree.br PasteTree.leaf r => flat r | _ => false end.
Lemma flat_root f : forall n, flat f = true -> PasteDual.ldual_root (PasteDual.posf f n) = PasteDual.posf f n.
Proof.
  induction f as [|c _ r IH]; intros n h; [reflexivity|]. destruct c; [|discriminate h]. cbn [PasteDual.posf PasteDual.ldual_root PasteDual.ldual_ch fst snd]. now rewrite IH.
Qed.
Lemma depths_least f : forall d e, In e (PasteTree.depths f d) -> d <= e.
Proof.
  induction f as [|c IHc r IHr]; intros d e i; [destruct i|]. cbn [PasteTree.depths] in i. destruct i as [<-|i]; [lia|]. rewrite in_app_iff in i.
  destruct i as [i|i]; [specialize (IHc _ _ i); lia|now apply IHr].
Qed.
Lemma flat_depths f d : (forall e, In e (PasteTree.depths f d) -> e <= d) -> flat f = true.
Proof.
  induction f as [|c _ r IH]; intros h; [reflexivity|]. cbn [PasteTree.depths] in h. destruct c as [|c1 c2].
  - cbn [flat]. apply IH. intros e i. apply h. right. exact i.
  - specialize (h (S d) ltac:(right; cbn [PasteTree.depths]; rewrite in_app_iff; left; now left)). lia.
Qed.
Section Flat.
Context {K : Type}.
Local Notation OCtx := (CaTTExp.Syntax.Ctx Empty_set).
Lemma flat_parse (G : OCtx) : Pasting.pasting G -> (forall e, In e (PasteTree.dims G) -> e <= 1) -> flat (PasteTree.parse G) = true.
Proof.
  intros p h. rewrite <- (PasteTree.pasting_parse G p) in h. unfold PasteTree.ctx_of in h. rewrite PasteTree.gen_dims in h.
  apply (flat_depths _ 1). intros e i. apply h, in_or_app. right. apply in_flat_map. exists e. split; [exact i|]. right. now left.
Qed.
Lemma flat_pcd (G : OCtx) : Pasting.pasting G -> flat (PasteTree.parse G) = true -> pcd G = G.
Proof. intros p f. unfold PasteDual.pcd, PasteDual.dlab. rewrite flat_root, PasteDual.erase_posf by exact f. now apply PasteTree.pasting_parse. Qed.
Lemma flat_pcq (G : OCtx) j : flat (PasteTree.parse G) = true -> pcq G j = j.
Proof.
  intros f. unfold PasteDual.pcq, PasteDual.dlab. rewrite flat_root, PasteDual.labs_posf by exact f.
  change (0 :: seq 1 (2 * PasteTree.edges (PasteTree.parse G))) with (seq 0 (S (2 * PasteTree.edges (PasteTree.parse G)))).
  destruct (Nat.lt_ge_cases j (S (2 * PasteTree.edges (PasteTree.parse G)))) as [l|l]; [now rewrite seq_nth by exact l|]. apply nth_overflow. now rewrite length_seq.
Qed.
Lemma reorder_id (q : nat -> nat) (r : Sub K) : (forall j, q j = j) -> reorder q r = r.
Proof.
  intros e. unfold reorder. enough (all : forall s n, (forall j, j < n -> sub_lookup r j = sub_lookup s j) -> sub_len s = n -> reorder_upto q r n = s) by (now apply all).
  induction s as [|s IH t]; intros n h L; cbn [sub_len] in L; subst n; [reflexivity|]. cbn [reorder_upto]. rewrite e.
  rewrite (h (sub_len s)) by lia. cbn [sub_lookup]. rewrite Nat.eqb_refl. rewrite (IH (sub_len s)); [now destruct (Nat.ltb _ _)| |reflexivity].
  intros j l. rewrite h by lia. cbn [sub_lookup]. now rewrite (proj2 (Nat.eqb_neq j (sub_len s))) by lia.
Qed.
(* A context of objects and arrows between variables *)
Definition simple (B : Ty K) : bool := match B with star => true | arrg star (var _) (var _) 0 => true | _ => false end.
Fixpoint simple_ctx (G : Ctx K) : bool := match G with empty => true | extend G B => simple_ctx G && simple B end.
Lemma simple_plain G : simple_ctx G = true -> deep_ctx G = true /\ forall e, In e (PasteTree.dims (plain_ctx G)) -> e <= 1.
Proof.
  induction G as [|G IH B]; intros h; [split; [reflexivity|intros e []]|]. cbn [simple_ctx] in h. apply andb_true_iff in h as [h b]. destruct (IH h) as [d e].
  assert (one : deep_ty B = true /\ CaTTExp.Syntax.dim Empty_set (plain_ty B) <= 1) by (destruct B as [|[| |] [| |] [| |] [|]|]; try discriminate b; cbn; split; auto).
  destruct one as [dB lB]. split; [cbn [deep_ctx]; now rewrite d, dB|]. intros i ii. cbn [plain_ctx PasteTree.dims] in ii. apply in_app_or in ii as [ii|[<-|[]]]; auto.
Qed.
Theorem flat_dual (G : Ctx K) : is_pasting G = true -> simple_ctx G = true ->
  dual_ctx G = G /\ turned G = ids (len G) /\ forall j, pcq (plain_ctx G) j = j.
Proof.
  intros p h. destruct (simple_plain G h) as [d e]. apply PastingCheck.check_pasting_sound in p; [|intros []]. pose proof (flat_parse _ p e) as f.
  unfold dual_ctx, turned. rewrite (flat_pcd _ p f). split; [exact (proj1 (proj2 (proj2 up_plain)) G d)|].
  split; [apply reorder_id; intros j; now apply flat_pcq|]. intros j. now apply flat_pcq.
Qed.
End Flat.
