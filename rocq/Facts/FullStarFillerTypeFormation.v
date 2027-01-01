(* Formation of the filler equality between a restricted chosen arrow and the supplied arrow (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityTelescopeFormation FibrationUnaryWhiskering
  FullStarClassifierFormation FullStarClassifierTyping FullStarFillerClassifierFormation FullStarFillers PasteSubstitution
  Presupposition RenamingSound ResultTypeFormation SourceSubstitution TypedSliceProjectionSources.
Import ListNotations.

Theorem full_star_filler_arrow_typed Σ Γ X v s G :
  let P := full_star_arrows X (Fam v s G) in
  let Q := full_star_fillers v s X G in
  derivable Σ (j_tm Γ (gen Q 0) star) ->
  let H := gen P in let Q := gen Q in let W := Q 0 in let h := Q 1 in
  derivable Σ (j_tm Γ h (mapT W (H 0))) /\
  derivable Σ (j_tm Γ (Q 2) (cell To (gap_at s) (mapT W X)
    (thenm W (H 0) X h (H 1)) (thenm W (H 0) X h (H 2)))).
Proof.
  intros P Q Q_type H q W h.
  assert (size : sg_size Q = 5) by (unfold Q, full_star_fillers, full_star_filler_prefix;
    destruct v; reflexivity).
  assert (tail : skipn 2 (sg_ctx (entries Q)) = sg_ctx (full_star_filler_prefix X v s G)).
  { unfold Q, full_star_fillers. destruct v; reflexivity. }
  split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact Q_type;
    try now rewrite size.
  all: rewrite size; try lia.
  - replace (5 - 1 - 1) with (2 + 1) by reflexivity.
    rewrite <- nth_skipn, tail.
    change ((mapT (var 0) (wk 1 (H 0)))[^ [W]] = mapT W (H 0)).
    change (mapT W (sub (at_ [W]) (wk 1 (H 0))) = mapT W (H 0)).
    exact (f_equal (mapT W) (SourceSubstitution.subst_args_cancel_wk [W] (H 0))).
  - replace (5 - 1 - 2) with (2 + 0) by reflexivity.
    rewrite <- nth_skipn, tail.
    change ((cell To (gap_at s) (mapT (var 1) (wk 2 X))
      (thenm (var 1) (wk 2 (H 0)) (wk 2 X) (var 0) (wk 2 (H 1)))
      (thenm (var 1) (wk 2 (H 0)) (wk 2 X) (var 0) (wk 2 (H 2))))[^ [h;W]] =
      cell To (gap_at s) (mapT W X) (thenm W (H 0) X h (H 1)) (thenm W (H 0) X h (H 2))).
    change (cell To (gap_at s) (mapT W ((wk 2 X)[! [h;W]]))
      ((thenm (var 1) (wk 2 (H 0)) (wk 2 X) (var 0) (wk 2 (H 1)))[! [h;W]])
      ((thenm (var 1) (wk 2 (H 0)) (wk 2 X) (var 0) (wk 2 (H 2)))[! [h;W]]) =
      cell To (gap_at s) (mapT W X) (thenm W (H 0) X h (H 1)) (thenm W (H 0) X h (H 2))).
    assert (cancel : forall t, (wk 2 t)[! [h;W]] = t).
    { exact (SourceSubstitution.subst_args_cancel_wk [h;W]). }
    rewrite !subst_thenm, !cancel. reflexivity.
Qed.

Theorem full_star_filler_type_formed Σ Γ D v s X G d :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_ctx (D ++ Γ)) -> derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let k := length D in let Δ := D ++ Γ in
  let H := gen (wk_sg k (full_star_arrows X (Fam v s G))) in
  derivable Σ (j_tm Δ d (cell To (gap_at s) (mapT (H 0) (wk k X)) (H 1) (H 2))) ->
  derivable Σ (j_ty Δ (full_star_filler_type v s X G k d)).
Proof.
  intros checked width frame X_type family k Δ H d_type.
  set (P0 := full_star_arrows X (Fam v s G)).
  set (Q0 := full_star_fillers v s X G).
  set (Q := gen (wk_sg k Q0)).
  pose proof (full_star_classifier_formed Σ Γ X v s G checked width X_type family) as P_type.
  pose proof (full_star_filler_classifier_formed Σ Γ X v s G checked width X_type family) as Q_type.
  destruct (full_star_classifier_legs_typed Σ Γ X (Fam v s G) P_type) as [a_type b_type].
  destruct (full_star_filler_arrow_typed Σ Γ X v s G Q_type) as [h_type r_type].
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ D t A checked frame typed) as shift.
  pose proof (shift _ _ X_type) as X'.
  pose proof (shift _ _ P_type) as P'.
  pose proof (shift _ _ Q_type) as Q'.
  pose proof (shift _ _ a_type) as a'.
  pose proof (shift _ _ b_type) as b'.
  pose proof (shift _ _ h_type) as h'.
  pose proof (shift _ _ r_type) as r'.
  set (ha := thenm (Q 0) (H 0) (wk k X) (Q 1) (H 1)).
  set (hb := thenm (Q 0) (H 0) (wk k X) (Q 1) (H 2)).
  pose proof (pre_lift_cell_typed Σ Δ Cocart s (Q 0) (H 0) (wk k X) (Q 1) (H 1) (H 2) d
    checked Q' P' X' h' a' b' d_type) as restricted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked restricted)) as arrow_type.
  unfold full_star_filler_type. cbv zeta. fold H Q ha hb.
  exact (equality_type_formation_at_last_gap _ _ _ _ _ arrow_type restricted r').
Qed.
