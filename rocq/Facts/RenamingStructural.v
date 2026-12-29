(* Structural typing rows under an ambient renaming (Thm 1). *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import TypedRenaming SubstitutionJudgment.

Lemma rename_star_row Σ Γ Δ ρ : typed_renaming Σ Γ Δ ρ ->
  derivable Σ (j_ty Δ (ren_ty ρ star)).
Proof.
  intros typed. eapply derive; [apply r_star|].
  constructor; [exact (typed_renaming_target _ _ _ _ typed) | constructor].
Qed.

Lemma rename_maps_row Σ Γ Δ ρ Xs Z : typed_renaming Σ Γ Δ ρ ->
  Forall (fun X => derivable Σ (j_tm Δ (ren ρ X) star)) (Z :: Xs) ->
  derivable Σ (j_ty Δ (ren_ty ρ (maps Xs Z))).
Proof.
  intros typed parts. eapply derive; [apply r_maps|]. constructor.
  - exact (typed_renaming_target _ _ _ _ typed).
  - change (Forall (derivable Σ) (map (fun X => j_tm Δ X star) (map (ren ρ) (Z :: Xs)))).
    now rewrite map_map, Forall_map.
Qed.

Local Lemma rename_directed ρ A : directed (ren_ty ρ A) <-> directed A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [ren_ty tr_ty directed].
  - reflexivity.
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma rename_gap ρ k g A : side_holds (s_gap k g A) ->
  side_holds (s_gap k g (ren_ty ρ A)).
Proof.
  cbn [side_holds]. rewrite rename_directed.
  now destruct A; cbn [ren_ty tr_ty]; try rewrite length_map.
Qed.

Lemma rename_cell_row Σ Δ ρ k g A t u :
  derivable Σ (j_ty Δ (ren_ty ρ A)) ->
  derivable Σ (j_tm Δ (ren ρ t) (ren_ty ρ A)) ->
  derivable Σ (j_tm Δ (ren ρ u) (ren_ty ρ A)) ->
  side_holds (s_gap k g A) ->
  derivable Σ (j_ty Δ (ren_ty ρ (cell k g A t u))).
Proof.
  intros base first second gap.
  eapply derive; [apply r_cell|].
  repeat (apply Forall_cons; [assumption |]).
  apply Forall_cons; [|constructor].
  eapply derive; [apply r_side, rename_gap, gap | constructor].
Qed.

Lemma rename_arguments_empty_row Σ Γ Δ ρ : typed_renaming Σ Γ Δ ρ ->
  derivable Σ (j_args Δ (ren_args ρ []) (ren_prefix ρ [])).
Proof.
  intros typed. apply arguments_empty_iff. exact (typed_renaming_target _ _ _ _ typed).
Qed.

Lemma rename_arguments_extend_row Σ Δ ρ s E t A :
  length s = length E ->
  derivable Σ (j_args Δ (ren_args ρ s) (ren_prefix ρ E)) ->
  derivable Σ (j_tm Δ (ren ρ t) (ren_ty ρ (A[^ s]))) ->
  derivable Σ (j_args Δ (ren_args ρ (t :: s)) (ren_prefix ρ (A :: E))).
Proof.
  intros size tail head. rewrite ren_prefix_cons. apply arguments_ext_iff.
  split; [exact tail|].
  change (derivable Σ (j_tm Δ (ren ρ t)
    ((ren_ty (up_ren (length E) ρ) A)[^ ren_args ρ s]))).
  rewrite <- size, <- ren_ty_args. exact head.
Qed.

Lemma rename_substitution_row Σ Δ ρ s E : scoped_ctx 0 E ->
  derivable Σ (j_ctx E) ->
  derivable Σ (j_args Δ (ren_args ρ s) (ren_prefix ρ E)) ->
  derivable Σ (j_sub Δ (ren_args ρ s) E).
Proof.
  intros scope target args. rewrite ren_prefix_closed in args by assumption.
  now apply substitution_iff.
Qed.
