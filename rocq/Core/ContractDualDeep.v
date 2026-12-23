(* D keeps the patterns that hold coherences only, at every depth
   ([pdeep], Core/ContractDeep.v). The kernel types a coherence of the first form
   by its globular row when its index is deep (`kernel_globular`), so this is
   what lets the image of such a coherence be typed there (notes/open-issues.md
   S129, step (2)). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Maps Core.DualCoh Core.Contract Core.ContractDeep Core.ContractDual Core.ContractDualSide.
Import ListNotations.
Local Ltac parts := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Section DualDeep.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis name_refl : forall k, same_name K T k k = true.
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Local Abbreviation same := (same_name K T).
Local Abbreviation dual := (dual cell T name_of terms).
Local Abbreviation D_ty := (map_ty dual). Local Abbreviation D_tm := (map_tm dual). Local Abbreviation D_ctx := (map_ctx dual).
Local Abbreviation D_sub := (map_sub dual). Local Abbreviation D_data := (map_data dual).
Local Abbreviation pty := (pdeep_ty cell same). Local Abbreviation ptm := (pdeep_tm cell same). Local Abbreviation pctx := (pdeep_ctx cell same).
Local Abbreviation psub := (pdeep_sub cell same). Local Abbreviation pdata := (pdeep_data cell same).

Lemma pdeep_reorder q (r : Sub K) : psub r = true -> psub (reorder q r) = true.
Proof.
  intros h. unfold reorder. induction (sub_len r) as [|n IH]; [reflexivity|]. cbn [reorder_upto]. rewrite pdeep_more, IH. cbn [andb].
  destruct (Nat.ltb _ _); now apply (pdeep_at cell same).
Qed.
Lemma pdeep_up_ctx G : pctx (dual_ctx G) = true.
Proof. unfold dual_ctx. apply (proj2 (proj2 (pdeep_deep cell same))). apply up_deep. Qed.
Lemma pdeep_turned G : psub (turned G) = true.
Proof. unfold turned. apply pdeep_reorder, pdeep_ids. Qed.
Lemma pdeep_general ix0 ix : pdata ix0 = true -> pdata ix = true -> pdata (general_dual ix0 ix) = true.
Proof.
  intros h0 h. unfold general_dual.
  destruct ix0 as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try exact h.
  destruct ix as [|D' ls' [| |A' [|G0' ms' [| |A0' d'| |]| | |]| |]| | |]; try exact h.
  unfold index. simpl in *. parts. rewrite pdeep_up_ctx, pdeep_reorder, (proj1 (pdeep_subst cell same)) by (auto using pdeep_turned).
  now rewrite H, H0.
Qed.

Theorem dual_pdeep : (forall A, pty A = true -> pty (D_ty A) = true) /\ (forall t, ptm t = true -> ptm (D_tm t) = true) /\
  (forall G, pctx G = true -> pctx (D_ctx G) = true) /\ (forall s, psub s = true -> psub (D_sub s) = true) /\ (forall d, pdata d = true -> pdata (D_data d) = true).
Proof.
  apply (syntax_data_ind K (fun A => pty A = true -> pty (D_ty A) = true) (fun t => ptm t = true -> ptm (D_tm t) = true) (fun G => pctx G = true -> pctx (D_ctx G) = true)
    (fun s => psub s = true -> psub (D_sub s) = true) (fun d => pdata d = true -> pdata (D_data d) = true)).
  - reflexivity.
  - intros A ? t ? u ? [|g] h; [|discriminate]. rewrite step_arr. cbn [pdeep_ty] in *. parts. destruct (back _); cbn [pdeep_ty]; rewrite !andb_true_iff; auto.
  - intros A ? t ? u ? h. rewrite step_eqv. cbn [pdeep_ty] in *. parts. destruct (back _); cbn [pdeep_ty]; rewrite !andb_true_iff; auto.
  - reflexivity.
  - intros D ? A ? s ? h. cbn [map_tm dual coh_image dual_map]. unfold coh_dual. rewrite pdeep_plain. cbn [pdeep_tm] in *. parts.
    rewrite (proj2 (proj2 (pdeep_deep cell same))), (proj1 (pdeep_deep cell same)), pdeep_reorder by (auto; apply up_deep). reflexivity.
  - intros k ix H s Hs h. rewrite step_former. change (plain_head cell same k && (pdata ix && psub s) = true) in h. apply andb_true_iff in h as [hk h]. apply andb_true_iff in h as [hi hs].
    unfold plain_head in hk. apply (same_name_sound K T) in hk. subst k.
    unfold dual_image. rewrite name_of_cell. unfold put_tm. destruct (_ && _); [|reflexivity]. apply (pdeep_subst cell same); [|auto].
    specialize (H hi). unfold plain_dual. destruct (refl_shape _ _ _).
    + destruct (D_data ix) as [|[|P B] ms d| | |]; try reflexivity. cbn [pdeep_data pdeep_ctx] in H. parts. now apply (pdeep_refl cell same name_refl).
    + destruct (arrow_shape _ _ _).
      * destruct (D_data ix) as [|[|[|[|P B] B1] B2] ms d| | |]; try reflexivity. cbn [pdeep_data pdeep_ctx] in H. parts. unfold turned_arrow. destruct (back _); now apply (pdeep_arrow_of cell same name_refl).
      * apply andb_true_iff. split; [apply name_refl|]. apply andb_true_iff. split; [now apply pdeep_general|apply pdeep_ids].
  - reflexivity.
  - intros G ? A ? h. rewrite step_ctx. cbn [pdeep_ctx] in *. parts. rewrite !andb_true_iff. auto.
  - reflexivity.
  - intros s ? t ? h. rewrite step_snoc. cbn [pdeep_sub] in *. parts. rewrite !andb_true_iff. auto.
  - reflexivity.
  - intros; cbn [map_data pdeep_data] in *. parts. rewrite !andb_true_iff. auto.
  - intros; cbn [map_data pdeep_data] in *. parts. rewrite !andb_true_iff. auto.
  - intros; cbn [map_data pdeep_data] in *. parts. rewrite !andb_true_iff. auto.
  - intros; cbn [map_data pdeep_data] in *. parts. rewrite !andb_true_iff. auto.
Qed.
(* So D keeps the condition of `kernel_globular` on the index of a coherence *)
Lemma deep_dual ix : deep_index cell same plain_name ix = true -> deep_index cell same plain_name (general_dual ix (D_data ix)) = true.
Proof.
  destruct dual_pdeep as (_ & _ & hc & _). destruct dual_pdeep as (ht & _).
  destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; intros h; try reflexivity; cbn [general_dual map_data deep_index] in *; parts;
    try (rewrite hc, ht by assumption; reflexivity).
  unfold index. cbn [deep_index]. rewrite pdeep_up_ctx, (proj1 (pdeep_subst cell same)); auto using pdeep_turned.
Qed.
End DualDeep.
