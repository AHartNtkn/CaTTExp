(* Placement of the chosen arrow and its annotation over El (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FullStarClassifierCovariance FullStarSourceRecords
  FullStarValueSubstitution RelativeElAtCut.
Import ListNotations.

Theorem full_star_chosen_arrow_entries_placed m es i v s G chosen :
  m <> LastOnly -> all_entries m [] [] None es -> closed es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  all_entries m [] [] None chosen /\ closed chosen.
Proof.
  intros mode placed closed_es lookup no_proj width chosen_entries.
  set (X := var i).
  set (F := Fam v s G).
  set (P := full_star_arrows X F).
  set (H := gen P).
  set (A := cell To (gap_at s) (maps [H 0] X) (H 1) (H 2)).
  set (r := shortest es (H 0)).
  set (first := field A [r]).
  set (next := first :: es).
  set (witness := full_star_classifier_value P X F).
  pose proof (full_star_classifier_value_weaken 1 P X v s G width) as weakening.
  cbv zeta in weakening. fold F witness in weakening.
  destruct witness as [w c] eqn:original.
  cbv zeta in weakening.
  unfold full_star_chosen_arrow in chosen_entries.
  rewrite lookup in chosen_entries. cbv beta iota zeta delta [family_sign] in chosen_entries.
  fold X F P H in chosen_entries. change (record es (field A [])) with first in chosen_entries.
  rewrite <- weakening in chosen_entries. cbv beta iota zeta in chosen_entries.
  injection chosen_entries as <-.
  split; [|exact I].
  apply more_entries.
  - apply more_entries; [exact placed|].
    exact (full_star_arrow_field_placed m es i v s G mode closed_es lookup width).
  - pose proof (el_of_shifted_present [first] es i F lookup) as shifted.
    change (el_of next (1+i) = Some (wk_fam 1 F)) in shifted.
    assert (transported : cell_transport next =
      transport 1 (wk_fam 1 F) (view (wk_ty 1 A)) (var 0)).
    { unfold cell_transport. change (declared next) with (wk_ty 1 A, [r], 0).
      cbv zeta. unfold target_fam. change (target_of (wk_ty 1 A)) with (1+i).
      now rewrite shifted. }
    change (entry_ok m [] [] None next (full_star_comparison_annotation next w c)).
    eapply (full_star_comparison_annotation_placed m es A To v s i (maps [H 0] X) (H 1) (H 2)
      (map (wk 1) G) w c [r]); try exact mode; try exact no_proj; try reflexivity.
    + exact shifted.
    + change (exists S_, inputs (view (pT (cell_transport next))) = [S_]).
      rewrite transported. destruct v; eexists; reflexivity.
Qed.
