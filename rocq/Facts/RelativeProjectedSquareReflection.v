(* Initial open retraction and field comparison for the diagonal square. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedCubes DiagonalComparedFields
  DiagonalComparedPairOpen DisplaySignatureFields Presupposition RelativeOnePairTransport ConstantResultComposition DiagonalCubeProjectedComparison DiagonalPathSubstitution DiagonalProjectedComparison DiagonalProjectedRetraction
  RelativeProjectedSquareLevel RelativeProjectedTowerJudgments RelativeProjectedTowerSyntax
  RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport PostUnaryEqComparison PullbackFormation RenamingSound RenamingSyntax SourceSubstitution Substitution PasteSubstitution TypedRenaming UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate RelativeOnePairSubstitution ResultTypeFormation.
Import ListNotations.

Section Square.
Context (W X B p a b h k e0 r0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition level := relative_projected_square_level W X B p a b h k e0 r0.
Local Definition S := eqq W X a b h k.
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition F := DiagonalCubeProjectedComparison.F W X B p a b h k.
Local Definition G := DiagonalCubeProjectedComparison.recover_open true W X B p a b h k.
Local Definition unit := DiagonalCubeProjectedComparison.eta_open true W X B p a b h k.

Theorem relative_projected_square_level_reflection Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a
    (RelativeOnePairTransport.open_center W X B p a))) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a
    (RelativeOnePairTransport.open_center W X B p a) e0)) ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_reflection Sigma Gamma W X B p D d level.
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt e0t r0t typed.
  pose proof (relative_level_posted_formed _ _ _ _ _ _ _ _ _ typed) as A_t.
  pose proof (relative_level_raw_formed _ _ _ _ _ _ _ _ _ typed) as S_t.
  change (derivable Sigma (j_ty Gamma A)) in A_t.
  change (derivable Sigma (j_ty Gamma S)) in S_t.
  destruct (diagonal_compared_pair_native_components_typed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt A_t e0t r0t) as [_ G_t].
  destruct (diagonal_compared_pair_open_inhabited W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt A_t e0t r0t) as [eta eta_t].
  exists G,unit,eta. split; [exact G_t|]. split.
  - pose proof (reflexivity_context_extend _ _ _ S_t) as frame.
    pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma [S] t T checked frame typed) as shift.
    pose proof (variable_derivable Sigma (S :: Gamma) 0 S frame eq_refl) as raw_var.
    pose proof (shift _ _ ht) as raw_h.
    pose proof (shift _ _ kt) as raw_k.
    assert (S_shift : wk_ty 1 S = eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)).
    { unfold wk_ty,S. now rewrite ren_ty_as_sub, subst_eqq, <- !wk_as_sub. }
    change (derivable Sigma (j_tm (S :: Gamma) (var 0) (wk_ty 1 S))) in raw_var.
    rewrite S_shift in raw_var.
    unfold wk_ty in raw_h,raw_k. rewrite !ren_ty_as_sub, !subst_eqm, <- !wk_as_sub in raw_h,raw_k.
    pose proof (diagonal_projected_comparison_retract_typed true (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
      (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) Sigma (S :: Gamma)
      checked (shift _ _ Wt) (shift _ _ Xt) (shift _ _ Bt)
      ltac:(exact (shift _ _ pt)) ltac:(exact (shift _ _ at')) ltac:(exact (shift _ _ bt))
      raw_h raw_k raw_var) as unit_t.
    change (derivable Sigma (j_tm (S :: Gamma) unit
      (eqT (wk_ty 1 S) (compose_open_terms G F) (var 0)))).
    assert (composite_at : compose_open_terms G F =
      diagonal_projected_comparison true (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
        (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) F).
    { unfold compose_open_terms,G,DiagonalCubeProjectedComparison.recover_open.
      rewrite diagonal_projected_comparison_substitution.
      rewrite !ConstantResultComposition.head_update_keeps_weakening. reflexivity. }
    rewrite composite_at,S_shift.
    unfold DiagonalProjectedRetraction.recovered, DiagonalProjectedRetraction.native, post_unary_eq_comparison in unit_t.
    unfold F, DiagonalCubeProjectedComparison.F, UnaryPostCongruence.F, UnaryPostCongruence.H, DiagonalCubeProjectedComparison.faces, sub_hom.
    cbn [Named.faces faces base_of gap_of map sub_args option_map].
    assert (D_shift : wk 1 D = pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)).
    { unfold D. rewrite !wk_as_sub, pull_substitution. reflexivity. }
    assert (d_shift : wk 1 d = diagonal (wk 1 X) (wk 1 B) (wk 1 p)).
    { unfold d. rewrite !wk_as_sub, diagonal_substitution. reflexivity. }
    unfold DiagonalCubeProjectedComparison.D,DiagonalCubeProjectedComparison.d.
    rewrite <- !wk_as_sub. fold D d. rewrite D_shift,d_shift. exact unit_t.
  - unfold RelativeProjectedTowerJudgments.covers.
    change (derivable Sigma (j_tm (DiagonalComparedPairOpen.frame W X B p a b h k e0 r0 ++ Gamma)
      eta (wk_ty 2 (eqT (wk_ty 1 A) (var 0) (compose_open_terms F G))))).
    assert (M_shape : compose_open_terms F G = diagonal_compared_pair_native_body W X B p a b h k).
    { symmetry. apply diagonal_compared_pair_native_body_composition. }
    rewrite M_shape. exact eta_t.
Qed.
End Square.
