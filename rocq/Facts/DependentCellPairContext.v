(* Form the comparison context of two dependent cell pairs. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DependentPairPathTyping
  EqualityPointElimination EqualityTelescopeFormation FamilyPairEqualityTransportSyntax Presupposition
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SimultaneousWhiskDiskTyping TermFormation TypedRenaming.
Import ListNotations.

Local Lemma equality_kind_at_last_gap Σ Γ A x y :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  let g := gap_of (last_gap (view A)) in
  side_holds (s_gap Eq g A) /\ eqT A x y = cell Eq g A x y.
Proof.
  intros formed left right.
  destruct A as [|Xs Z|k g B a b].
  - split; [cbn; split; [discriminate|now split]|reflexivity].
  - split; [cbn; split; [discriminate|apply Nat.le_refl]|reflexivity].
  - assert (same_gap : last_gap (view (cell k g B a b)) = set_gap g (view (cell k g B a b))).
    { unfold last_gap.
      destruct (faces (view (cell k g B a b))) eqn:shape; [|reflexivity].
      cbn [view faces] in shape. apply app_eq_nil in shape as [_ impossible]. discriminate. }
    rewrite same_gap.
    change (side_holds (s_gap Eq g (cell k g B a b)) /\
      eqT (cell k g B a b) x y = cell Eq g (cell k g B a b) x y).
    assert (gap : side_holds (s_gap Eq g (cell k g B a b))) by (split; [discriminate|reflexivity]).
    split; [exact gap|].
    pose proof (reflexivity_cell_formation Σ Γ Eq g _ _ _ formed left right gap) as equality.
    unfold eqT, eq_. rewrite same_gap, (reflexivity_view_at_formed _ _ _ _ _ _ _ equality).
    reflexivity.
Qed.

Local Lemma moved_cell_typed Σ Γ T S_ t u s h :
  definitions_ok Σ -> derivable Σ (j_tm Γ t T) -> derivable Σ (j_tm Γ u T) ->
  derivable Σ (j_ty (T :: Γ) S_) -> S_ <> star ->
  derivable Σ (j_tm Γ s (ty_at S_ t)) -> derivable Σ (j_tm Γ h (eqT T t u)) ->
  derivable Σ (j_tm Γ (moved T S_ t s u h) (ty_at S_ u)).
Proof.
  intros checked t_type u_type S_type cells s_type h_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)) as T_type.
  destruct (equality_kind_at_last_gap Σ Γ T t u T_type t_type u_type) as [gap shape].
  rewrite shape in h_type.
  assert (gap_typed : derivable Σ (j_side (s_gap Eq (gap_of (last_gap (view T))) T))).
  { eapply derive; [now apply r_side|constructor]. }
  assert (motive_cells : derivable Σ (j_side (s_cells (wk_ty 1 S_)))).
  { eapply derive; [apply r_side|constructor]. destruct S_; cbn in *; congruence. }
  unfold moved, path_from. rewrite DependentPairPathTyping.under1_is_weakening.
  exact (equality_point_transport_typed Σ Γ true (gap_of (last_gap (view T))) T t u h S_ s
    checked T_type t_type gap_typed S_type motive_cells s_type u_type h_type).
Qed.

Theorem dependent_pair_comparison_context_formed Σ Γ T S_ t u s r :
  definitions_ok Σ -> derivable Σ (j_ty Γ T) ->
  derivable Σ (j_ty (T :: Γ) S_) -> S_ <> star ->
  derivable Σ (j_tm Γ t T) -> derivable Σ (j_tm Γ u T) ->
  derivable Σ (j_tm Γ s (ty_at S_ t)) -> derivable Σ (j_tm Γ r (ty_at S_ u)) ->
  let p := Pair T S_ t s in let q := Pair T S_ u r in
  derivable Σ (j_ctx (eq_snd_over p q :: eq_fst p q :: Γ)).
Proof.
  intros checked T_type S_type cells t_type u_type s_type r_type p q.
  set (A := eq_fst p q).
  assert (A_type : derivable Σ (j_ty Γ A)) by now apply equality_type_formation_at_last_gap.
  pose proof (reflexivity_context_extend Σ Γ A A_type) as Δ_type.
  set (Δ := A :: Γ) in *.
  set (T' := wk_ty 1 T).
  set (S' := ren_ty (wk_in 1 1) S_).
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ [A] T checked Δ_type T_type) as T'_type.
  assert (S'_type : derivable Σ (j_ty (T' :: Δ) S')).
  { pose proof (typed_renaming_weaken Σ Γ [A] Δ_type) as shift.
    pose proof (typed_renaming_extend Σ Γ Δ (Nat.add 1) T shift T_type T'_type) as extension.
    pose proof (derivable_renaming_aligned Σ checked _ S_type (T :: Γ) (T' :: Δ) []
      (wk_in 1 1) eq_refl extension) as moved_S.
    change (derivable Σ (j_ty (T' :: Δ) (ren_ty (up_ren 0 (wk_in 1 1)) S_))) in moved_S.
    now rewrite (ren_ty_ext _ _ (shift_lookup 0 (wk_in 1 1))) in moved_S. }
  assert (S'_cells : S' <> star) by (unfold S'; destruct S_; [contradiction|discriminate|discriminate]).
  pose proof (fun z Z typed => weaken_typed_term_aligned Σ Γ [A] z Z checked Δ_type typed) as shift.
  pose proof (shift _ _ t_type) as t'.
  pose proof (shift _ _ u_type) as u'.
  pose proof (shift _ _ s_type) as s'.
  pose proof (shift _ _ r_type) as r'.
  change (derivable Σ (j_tm Δ (wk 1 s) (wk_ty 1 (ty_at S_ t)))) in s'.
  change (derivable Σ (j_tm Δ (wk 1 r) (wk_ty 1 (ty_at S_ u)))) in r'.
  rewrite !FamilyPairEqualityTransportSyntax.raised_pair_fiber in s', r'. fold S' in s', r'.
  pose proof (variable_derivable Σ Δ 0 A Δ_type eq_refl) as h.
  change (derivable Σ (j_tm Δ (var 0) (wk_ty 1 (eqT T t u)))) in h.
  unfold wk_ty in h. rewrite ren_ty_as_sub, subst_eqT in h.
  change (derivable Σ (j_tm Δ (var 0)
    (eqT (sub_ty (fun i => var (1+i)) T) (sub (fun i => var (1+i)) t) (sub (fun i => var (1+i)) u)))) in h.
  rewrite <- ren_ty_as_sub, <- !wk_as_sub in h.
  pose proof (moved_cell_typed Σ Δ T' S' (wk 1 t) (wk 1 u) (wk 1 s) (var 0)
    checked t' u' S'_type S'_cells s' h) as move.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r')) as body.
  apply reflexivity_context_extend.
  exact (equality_type_formation_at_last_gap _ _ _ _ _ body move r').
Qed.
