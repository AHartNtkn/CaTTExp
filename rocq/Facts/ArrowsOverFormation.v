(* Formation and generators of the ordinary arrow object over a map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation PlacesAmbientComma PasteSubstitution
  SourceSubstitution Substitution SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma arrows_over_substitution f X L p :
  sub_sg f (arrows_over X L p) = arrows_over (sub f X) (sub f L) (sub f p).
Proof. unfold arrows_over. apply comma_ob_sg_ambient_substitution. Qed.

Theorem arrows_over_signature_formed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  last_signature_over Σ Γ (entries (arrows_over X L p)).
Proof.
  intros checked X_typed L_typed p_typed.
  unfold arrows_over. apply comma_signature_formed; try assumption; exact (le_n 1).
Qed.

Local Lemma arrows_over_context X L p :
  sg_ctx (entries (arrows_over X L p)) =
  [cell To 1 (maps [var 2] (wk 3 L))
    (thenm (var 2) (wk 3 X) (wk 3 L) (var 1) (wk 3 p))
    (thenm (var 2) (wk 3 X) (wk 3 L) (var 0) (wk 3 p));
   maps [var 1] (wk 2 X); maps [var 0] (wk 1 X); star].
Proof. reflexivity. Qed.

Local Lemma arrows_over_weaken_argument s t : (wk (length s) t)[! s] = t.
Proof.
  rewrite wk_as_sub.
  transitivity (sub var t); [|exact (sub_tm_identity t var (fun _ => eq_refl))].
  apply sub_tm_comp. intro i. cbn [sub tr_tm]. unfold at_.
  rewrite nth_overflow by lia. f_equal. lia.
Qed.

Theorem arrows_over_generators_typed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  let Q := arrows_over X L p in let H := gen Q 0 in let a := gen Q 1 in let b := gen Q 2 in let g := gen Q 3 in
  derivable Σ (j_tm Γ H star) /\
  derivable Σ (j_tm Γ a (maps [H] X)) /\
  derivable Σ (j_tm Γ b (maps [H] X)) /\
  derivable Σ (j_tm Γ g (cell To 1 (maps [H] L) (thenm H X L a p) (thenm H X L b p))).
Proof.
  intros checked X_typed L_typed p_typed. cbn zeta.
  set (Q := arrows_over X L p).
  pose proof (arrows_over_signature_formed Σ Γ X L p checked X_typed L_typed p_typed) as signature.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as typed.
  change (derivable Σ (j_args Γ (gens Q) (sg_ctx (entries Q)))) in typed.
  change (gens Q) with [gen Q 3; gen Q 2; gen Q 1; gen Q 0] in typed.
  pose proof (arrows_over_context X L p) as shape. fold Q in shape. rewrite shape in typed.
  apply arguments_ext_iff in typed as [typed g_typed].
  apply arguments_ext_iff in typed as [typed b_typed].
  apply arguments_ext_iff in typed as [typed a_typed].
  apply arguments_ext_iff in typed as [_ H_typed].
  set (H := gen Q 0) in *; set (a := gen Q 1) in *; set (b := gen Q 2) in *.
  change (derivable Σ (j_tm Γ a (maps [H] ((wk (length [H]) X)[! [H]])))) in a_typed.
  change (derivable Σ (j_tm Γ b (maps [H] ((wk (length [a; H]) X)[! [a; H]])))) in b_typed.
  change (derivable Σ (j_tm Γ (gen Q 3)
    (cell To 1 (maps [H] ((wk (length [b; a; H]) L)[! [b; a; H]]))
      ((thenm (var 2) (wk 3 X) (wk 3 L) (var 1) (wk 3 p))[! [b; a; H]])
      ((thenm (var 2) (wk 3 X) (wk 3 L) (var 0) (wk 3 p))[! [b; a; H]])))) in g_typed.
  rewrite !arrows_over_weaken_argument in a_typed, b_typed.
  rewrite !subst_thenm in g_typed.
  change (derivable Σ (j_tm Γ (gen Q 3)
    (cell To 1 (maps [H] ((wk (length [b; a; H]) L)[! [b; a; H]]))
      (thenm H ((wk (length [b; a; H]) X)[! [b; a; H]])
        ((wk (length [b; a; H]) L)[! [b; a; H]]) a ((wk (length [b; a; H]) p)[! [b; a; H]]))
      (thenm H ((wk (length [b; a; H]) X)[! [b; a; H]])
        ((wk (length [b; a; H]) L)[! [b; a; H]]) b ((wk (length [b; a; H]) p)[! [b; a; H]]))))) in g_typed.
  rewrite !arrows_over_weaken_argument in g_typed.
  repeat split; assumption.
Qed.
