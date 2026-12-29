(* The instantiated field context and carrier lift of the last Lifts signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations LiftsFormation SubstitutionJudgment.
Import ListNotations.

Lemma lifts_instantiated_context G H g :
  sg_ctx (entries (Lifts_sg G H g)) =
  [lifts_comparison_type (wk 4 G) (wk 4 H) (var 3) (wk 4 g) (var 2) (var 1) (var 0);
   lifts_section_type (wk 3 G) (var 2) (var 0);
   maps [var 1] N_; maps [var 0] (wk 1 H); star].
Proof.
  rewrite lifts_template.
  change ([sub_ty (up_sub 4 (at_ [g; H; G])) (lifts_comparison_type (var 6) (var 5) (var 3) (var 4) (var 2) (var 1) (var 0));
    sub_ty (up_sub 3 (at_ [g; H; G])) (lifts_section_type (var 5) (var 2) (var 0));
    maps [var 1] N_; maps [var 0] (wk 1 H); star] =
    [lifts_comparison_type (wk 4 G) (wk 4 H) (var 3) (wk 4 g) (var 2) (var 1) (var 0);
     lifts_section_type (wk 3 G) (var 2) (var 0);
     maps [var 1] N_; maps [var 0] (wk 1 H); star]).
  now rewrite lifts_section_substitution, lifts_comparison_substitution.
Qed.

Theorem lifts_carrier_lift_typed Σ Γ G H g W y j e k :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ g (maps [G] H)) ->
  derivable Σ (j_args Γ [k; e; j; y; W] (sg_ctx (entries (Lifts_sg G H g)))) ->
  derivable Σ (j_tm Γ (lft (Lifts_sg G H g) [k; e; j; y; W] 0)
    (maps [W] (gen (Lifts_sg G H g) 0))).
Proof.
  intros checked G_typed H_typed g_typed args.
  pose proof (lifts_signature_formed Σ Γ G H g checked G_typed H_typed g_typed) as signature.
  apply signature_over_iff in signature.
  set (P := Lifts_sg G H g) in *.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ [k; e; j; y; W] (sg_ctx (entries P))])).
  - apply r_tm. unfold P. rewrite lifts_template. reflexivity.
  - change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++
      [j_args Γ [k; e; j; y; W] (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|now constructor].
Qed.
