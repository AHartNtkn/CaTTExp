(* Source records for fullness declarations over ⋆ (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import Equality RelativeElAtCut RelativePlaceLookup SourceSubstitution.
Import ListNotations.

Lemma shortest_records_source es t :
  recorded es t (shortest es t).
Proof.
  revert t. induction es as [|e es IH]; intro t.
  - cbn [shortest recorded total]. exists t. apply wk_zero.
  - cbn [shortest].
    destruct (over_last (entry_size e) t) eqn:skips.
    + pose proof skips as same. unfold over_last in same. apply eqtm_eq in same.
      specialize (IH (unwk (entry_size e) t)).
      destruct (shortest es (unwk (entry_size e) t)) as [m|] eqn:rec.
      * destruct IH as [bound [u u_eq]]. split; [cbn [length]; lia|].
        exists u.
        replace (length (e :: es) - m) with (S (length es - m)) by (cbn [length]; lia).
        cbn [firstn total]. rewrite <- wk_add, u_eq. exact same.
      * destruct IH as [u u_eq]. exists u. cbn [total].
        rewrite <- wk_add, u_eq. exact same.
    + split; [lia|]. rewrite Nat.sub_diag. cbn [firstn total].
      exists t. apply wk_zero.
Qed.

Definition full_star_comparison_annotation es w c :=
  let source := hd None (map (shortest es) (inputs (view (pT (cell_transport es))))) in
  over_cell (wk 1 w) (wk 1 c) [] source.

Lemma full_star_comparison_annotation_placed m es A k variance s X W u v G w c r :
  let e := field A r in
  let next := e :: es in
  m <> LastOnly -> proj_of es X = None ->
  el_of next (1+X) = Some (Fam variance s G) ->
  A = cell k (gap_at s) W u v ->
  target_of A = X ->
  target_of (wk_ty 1 A) = 1+X ->
  (match k, W with Eq, maps _ _ => False | _, _ => True end) ->
  (exists S_, inputs (view (pT (cell_transport next))) = [S_]) ->
  entry_ok m [] [] None next (full_star_comparison_annotation next w c).
Proof.
  intros e next mode no_projection family shape projected endpoint input_kind [S_ input].
  unfold full_star_comparison_annotation. rewrite input.
  eapply ok_over_cell with (k := k) (g := gap_at s) (v := variance) (s := s)
      (A := wk_ty 1 W) (t := wk 1 u) (u := wk 1 v) (G := G).
  - exact mode.
  - change (Forall (over_ctx 1) [wk 1 w;wk 1 c]).
    constructor; [now exists w|]. constructor; [now exists c|constructor].
  - unfold next, e. now rewrite projected.
  - unfold next, e. rewrite shape. reflexivity.
  - rewrite shape in endpoint.
    change (target_of (wk_ty 1 W) = 1+X) in endpoint. now rewrite endpoint.
  - reflexivity.
  - destruct k, W; cbn in *; try contradiction; reflexivity.
  - rewrite input. constructor; [apply shortest_records_source|constructor].
Qed.

Lemma full_star_based_field_placed m es A S_ i {hid bz} :
  m <> LastOnly -> closed es -> carrier_at es i -> cov es hid bz S_ ->
  of_maps A -> base_type A = ([S_], var i) -> inputs (view A) = [S_] -> star_type A ->
  entry_ok m [] hid bz es (record es (field A [])).
Proof.
  intros mode closed_es carrier source maps base input form.
  cbn [record]. rewrite input.
  apply ok_field; try assumption.
  - rewrite base. constructor; [apply shortest_records_source|constructor].
  - rewrite base.
    destruct m.
    + apply between_first; [reflexivity| |exact carrier].
      rewrite app_nil_r. now constructor.
    + contradiction.
    + apply between_any; [reflexivity| | |].
      * rewrite app_nil_r. now constructor.
      * rewrite app_nil_r. now apply cov_carrier, carrier_is_place.
      * intros _. exact carrier.
  - rewrite base. intros _. now split.
Qed.
