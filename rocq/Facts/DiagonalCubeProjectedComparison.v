(* Lift the prescribed cube through the projected-square retraction and
   compare the actions of the prescribed and native cubes under that retraction. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubes DiagonalComparedCubeSubstitution
  ConstantResultActionComparison ConstantResultComposition ConstantResultCompositeActionComparison
  ConstantResultPathChange ConstantResultRetractionPaths RelativeOneObservationCongruence
  RelativeZeroProjectionBeta RelativeZeroTransportNormalization SphereBridgeTyping UnaryPostCongruence
  DiagonalPathSubstitution DiagonalProjectedComparison DiagonalProjectedRetraction DiagonalRetractionPasting
  EqualityPathTransport PasteSubstitution PostcompositionSubstitution PostUnaryEqComparison Presupposition PullbackFormation
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Cube.
Context (which : bool) (W X B p a b h k m n cube : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition S := eqq W X a b h k.
Local Definition C := DiagonalComparedCubes.A W X B p a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition recover := diagonal_projected_comparison which W X B p a b h k.
Local Definition recover_open := diagonal_projected_comparison which
  (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0).
Local Definition eta t := diagonal_projected_comparison_retract which W X B p a b h k t.
Local Definition faces := [(Eq,a,b);(Eq,h,k)].
Local Definition F := UnaryPostCongruence.F W X D d faces.
Local Definition eta_open := diagonal_projected_comparison_retract which
  (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0).
Local Definition raw_hom := eqm W X a b.
Local Definition image_hom := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition ih := DiagonalRetractionPasting.post W X D a b d h.
Local Definition ik := DiagonalRetractionPasting.post W X D a b d k.
Definition diagonal_cube_projected_comparison :=
  retract_comparison_lift 1 raw_hom image_hom h k ih ik F recover_open eta_open m n cube.
Local Definition post_body_action :=
  square_result_congruence 1 S C F m n diagonal_cube_projected_comparison.
Local Definition native_cube := UnaryPostCongruence.native W X D d faces m n diagonal_cube_projected_comparison.
Local Definition observed := square_result_congruence 1 C S recover_open (image m) (image n).
Local Definition span := eqT S (recover (image m)) (recover (image n)).
Local Definition post_beta := UnaryPostCongruence.unary_post_congruence W X D d faces m n diagonal_cube_projected_comparison.
Local Definition change_post :=
  constant_result_path_change 1 C S (image m) (image n) recover_open native_cube post_body_action post_beta.
Definition diagonal_cube_projected_comparison_action :=
  equality_path_rebase true 1 span (observed native_cube) (observed post_body_action) (observed cube)
    change_post
    (retract_comparison_lift_action 1 raw_hom image_hom h k ih ik F recover_open eta_open m n cube).

Local Definition L := RelativeOneObservationCongruence.open_leg W X B p a b ih ik which.
Local Definition leg_type0 := eqm W X a b.
Local Definition left_end := normalized_projection which W X B p a b ik.
Local Definition right_end := normalized_projection which W X B p a b ih.
Local Definition leg_type := eqq W X a b left_end right_end.
Local Definition leg t := normalized_leg_change W X B p a b ih which ik t.
Local Definition LF := compose_open_terms L F.
Local Definition LFG := compose_open_terms LF recover_open.
Local Definition eta_leg :=
  diagonal_projected_comparison_posting which
    (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0).
Local Definition leg_composite_action :=
  constant_result_composite_action_comparison 1 image_hom raw_hom leg_type0 ih ik h k left_end right_end
    LF recover_open (image m) (image n) native_cube cube diagonal_cube_projected_comparison_action.
Definition diagonal_cube_projected_leg_comparison :=
  constant_result_action_comparison 1 image_hom leg_type0 ih ik left_end right_end
    L LFG eta_leg (image m) (image n) native_cube cube leg_composite_action.

Local Lemma recover_at t : recover_open[! [t]] = recover t.
Proof.
  unfold recover_open, recover. rewrite diagonal_projected_comparison_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Theorem diagonal_cube_projected_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m S) ->
  derivable Sigma (j_tm Gamma n S) ->
  derivable Sigma (j_tm Gamma cube (eqT C (image m) (image n))) ->
  derivable Sigma (j_tm Gamma diagonal_cube_projected_comparison (eqT S m n)) /\
  derivable Sigma (j_tm Gamma diagonal_cube_projected_comparison_action
    (eqT span (observed native_cube) (observed cube))) /\
  derivable Sigma (j_tm Gamma diagonal_cube_projected_leg_comparison
    (eqT (eqT leg_type (leg (image m)) (leg (image n)))
      (relative_one_leg_action W X B p a b ih ik which (image m) (image n) native_cube)
      (relative_one_leg_action W X B p a b ih ik which (image m) (image n) cube))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  assert (posted : forall t, derivable Sigma (j_tm Gamma t S) ->
    derivable Sigma (j_tm Gamma (image t) C)).
  { intros t typed.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k t d
      checked Wt Xt Dt dt at' bt ht kt typed) as result.
    cbv zeta in result. now rewrite post_unary_eq_comparison_type in result. }
  pose proof (posted m mt) as left_type.
  pose proof (posted n nt) as right_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as S_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)) as C_type.
  assert (gap_C : derivable Sigma (j_side (s_gap Eq 1 C)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend _ _ _ C_type) as frame.
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma [C] t A checked frame typed) as shifted.
  pose proof (shifted _ _ pt) as p'.
  pose proof (shifted _ _ at') as a'.
  pose proof (shifted _ _ bt) as b'.
  pose proof (shifted _ _ ht) as h'.
  pose proof (shifted _ _ kt) as k'.
  pose proof (variable_derivable Sigma (C :: Gamma) 0 C frame eq_refl) as cube'.
  change (derivable Sigma (j_tm (C :: Gamma) (wk 1 p) (mapT (wk 1 X) (wk 1 B)))) in p'.
  change (derivable Sigma (j_tm (C :: Gamma) (wk 1 a) (mapT (wk 1 W) (wk 1 X)))) in a'.
  change (derivable Sigma (j_tm (C :: Gamma) (wk 1 b) (mapT (wk 1 W) (wk 1 X)))) in b'.
  unfold wk_ty in h', k', cube'.
  rewrite !ren_ty_as_sub, !subst_eqm, <- !wk_as_sub in h', k'.
  unfold C, DiagonalComparedCubes.A, DiagonalComparedCubes.D, DiagonalComparedCubes.d,
    DiagonalRetractionPasting.post in cube'.
  rewrite ren_ty_as_sub, subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    !pull_substitution, !diagonal_substitution, <- !wk_as_sub in cube'.
  pose proof (diagonal_projected_comparison_typed which (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) Sigma (C :: Gamma) (var 0)
    checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' a' b' h' k' cube') as opened.
  assert (S_shift : wk_ty 1 S = eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)).
  { unfold wk_ty,S. now rewrite ren_ty_as_sub, subst_eqq, <- !wk_as_sub. }
  rewrite <- S_shift in opened. fold recover_open in opened.
  pose proof (unary_post_body_typed W X D d faces Sigma Gamma checked
    ltac:(repeat constructor) ltac:(discriminate) Wt Xt Dt dt S_type) as F_t.
  fold F in F_t.
  change (derivable Sigma (j_tm (S :: Gamma) F (wk_ty 1 C))) in F_t.
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend _ _ _ S_type) as raw_frame.
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma [S] t A checked raw_frame typed) as raw_shift.
  pose proof (variable_derivable Sigma (S :: Gamma) 0 S raw_frame eq_refl) as raw_var.
  rewrite S_shift in raw_var.
  pose proof (raw_shift _ _ ht) as raw_h.
  pose proof (raw_shift _ _ kt) as raw_k.
  unfold wk_ty in raw_h, raw_k.
  rewrite !ren_ty_as_sub, !subst_eqm, <- !wk_as_sub in raw_h, raw_k.
  pose proof (diagonal_projected_comparison_retract_typed which (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) Sigma (S :: Gamma)
    checked (raw_shift _ _ Wt) (raw_shift _ _ Xt) (raw_shift _ _ Bt)
    ltac:(exact (raw_shift _ _ pt)) ltac:(exact (raw_shift _ _ at')) ltac:(exact (raw_shift _ _ bt))
    raw_h raw_k raw_var) as eta_t.
  assert (composite_at : compose_open_terms recover_open F =
    diagonal_projected_comparison which (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
      (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) F).
  { unfold compose_open_terms, recover_open.
    rewrite diagonal_projected_comparison_substitution.
    rewrite !ConstantResultComposition.head_update_keeps_weakening. reflexivity. }
  assert (eta_open_t : derivable Sigma (j_tm (S :: Gamma) eta_open
    (eqT (wk_ty 1 S) (compose_open_terms recover_open F) (var 0)))).
  { rewrite composite_at, S_shift. unfold DiagonalProjectedRetraction.recovered, DiagonalProjectedRetraction.native, post_unary_eq_comparison in eta_t.
    unfold F, UnaryPostCongruence.F, UnaryPostCongruence.H, sub_hom.
    cbn [Named.faces faces base_of gap_of map sub_args option_map].
    assert (D_shift : wk 1 D = pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)).
    { unfold D. rewrite !wk_as_sub, pull_substitution. reflexivity. }
    assert (d_shift : wk 1 d = diagonal (wk 1 X) (wk 1 B) (wk 1 p)).
    { unfold d. rewrite !wk_as_sub, diagonal_substitution. reflexivity. }
    rewrite <- !wk_as_sub, D_shift, d_shift. exact eta_t. }
  assert (F_at : forall t, F[! [t]] = image t).
  { intro t. unfold F. rewrite UnaryPostCongruence.body_at. reflexivity. }
  assert (cube_type : derivable Sigma (j_tm Gamma cube (cell Eq 1 C (F[! [m]]) (F[! [n]])))).
  { rewrite !F_at, <- (formed_higher_equality_type _ _ _ _ _ _ _ _ C_type). exact ct. }
  pose proof (retract_comparison_lift_typed 1 raw_hom image_hom h k ih ik F recover_open eta_open m n cube
    Sigma Gamma checked S_type C_type F_t opened eta_open_t mt nt cube_type) as [lift_t action_t].
  fold diagonal_cube_projected_comparison in lift_t, action_t.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ S_type).
  split; [exact lift_t|].
  unfold ConstantResultRetractionPaths.lifted_observation, ConstantResultRetractionPaths.lifted_image,
    ConstantResultRetractionPaths.observed, ConstantResultRetractionPaths.returned,
    ConstantResultRetractionPaths.source_image in action_t.
  rewrite !F_at, !recover_at in action_t.
  rewrite <- (formed_higher_equality_type _ _ _ _ _ _ _ _ S_type) in action_t.
  fold span observed post_body_action in action_t.
  pose proof (unary_post_congruence_typed W X D d faces m Sigma Gamma n diagonal_cube_projected_comparison
    checked ltac:(repeat constructor) ltac:(discriminate) Wt Xt Dt dt mt nt lift_t) as post_t.
  change (derivable Sigma (j_tm Gamma post_beta (eqT (cell Eq 1 C (image m) (image n))
    native_cube post_body_action))) in post_t.
  rewrite !F_at in cube_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked post_t)) as beta_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked cube_type))) in beta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ beta_type) as [native_t body_action_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked body_action_t)) as cube_span_t.
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend _ _ _ cube_span_t) as change_frame.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma
    [cell Eq 1 C (image m) (image n)] S checked change_frame S_type) as S_type'.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ C_type) in ct.
  assert (span_type : derivable Sigma (j_ty Gamma span)).
  { pose proof (constant_result_congruence_typed Sigma Gamma 1 C S recover_open (image m) (image n)
      cube checked C_type S_type gap_C (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t S_type)
      opened left_type right_type ct) as app_t.
    rewrite !recover_at in app_t. exact (Logic.proj2 (term_presupposition _ _ _ _ checked app_t)). }
  pose proof (constant_result_path_change_typed 1 C S (image m) (image n) recover_open Sigma Gamma
    native_cube post_body_action post_beta checked C_type S_type gap_C
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t S_type)
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t S_type')
    ltac:(unfold ConstantResultPathChange.R; rewrite !recover_at; intros t; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t span_type))
    opened left_type right_type native_t body_action_t post_t) as changed.
  fold change_post observed in changed. unfold ConstantResultPathChange.R in changed. rewrite !recover_at in changed. fold span in changed.
  assert (span_shape : forall t u, eqT span t u = cell Eq 1 span t u).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type). }
  rewrite span_shape in changed, action_t |- *.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span))).
  { unfold span. rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ S_type).
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked changed))) as [on_native on_body].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked action_t))) as [_ on_cube].
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 span (observed native_cube) (observed post_body_action)
    (observed cube) _ _ checked span_type span_gap on_native on_body on_cube changed action_t) as native_agree.
  fold diagonal_cube_projected_comparison_action in native_agree.
  rewrite <- span_shape in native_agree. split; [exact native_agree|].
  pose proof (shifted _ _ Wt) as W_open.
  pose proof (shifted _ _ Xt) as X_open.
  pose proof (shifted _ _ Bt) as B_open.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt ht dt) as ih_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Dt at' bt kt dt) as ik_t.
  pose proof (shifted _ _ ih_t) as ih_open.
  pose proof (shifted _ _ ik_t) as ik_open.
  change (derivable Sigma (j_tm (C :: Gamma) (wk 1 ih) (wk_ty 1 image_hom))) in ih_open.
  change (derivable Sigma (j_tm (C :: Gamma) (wk 1 ik) (wk_ty 1 image_hom))) in ik_open.
  unfold wk_ty, image_hom, D, d in ih_open, ik_open.
  rewrite !ren_ty_as_sub, !subst_eqm, !subst_thenm, !pull_substitution, !diagonal_substitution,
    <- !wk_as_sub in ih_open, ik_open.
  assert (weaken_ih : wk 1 ih = DiagonalRetractionPasting.post (wk 1 W) (wk 1 X)
    (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)) (wk 1 a) (wk 1 b)
    (diagonal (wk 1 X) (wk 1 B) (wk 1 p)) (wk 1 h)).
  { unfold ih, D, d, DiagonalRetractionPasting.post. rewrite wk_as_sub, DiagonalPathSubstitution.post_equation_substitution,
      pull_substitution, diagonal_substitution. now rewrite <- !wk_as_sub. }
  assert (weaken_ik : wk 1 ik = DiagonalRetractionPasting.post (wk 1 W) (wk 1 X)
    (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)) (wk 1 a) (wk 1 b)
    (diagonal (wk 1 X) (wk 1 B) (wk 1 p)) (wk 1 k)).
  { unfold ik, D, d, DiagonalRetractionPasting.post. rewrite wk_as_sub, DiagonalPathSubstitution.post_equation_substitution,
      pull_substitution, diagonal_substitution. now rewrite <- !wk_as_sub. }
  change (derivable Sigma (j_tm (C :: Gamma) (var 0)
    (eqq (wk 1 W) (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p))
      (thenm (wk 1 W) (wk 1 X) (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p))
        (wk 1 a) (diagonal (wk 1 X) (wk 1 B) (wk 1 p)))
      (thenm (wk 1 W) (wk 1 X) (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p))
        (wk 1 b) (diagonal (wk 1 X) (wk 1 B) (wk 1 p)))
      (DiagonalRetractionPasting.post (wk 1 W) (wk 1 X)
        (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)) (wk 1 a) (wk 1 b)
        (diagonal (wk 1 X) (wk 1 B) (wk 1 p)) (wk 1 h))
      (DiagonalRetractionPasting.post (wk 1 W) (wk 1 X)
        (pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)) (wk 1 a) (wk 1 b)
        (diagonal (wk 1 X) (wk 1 B) (wk 1 p)) (wk 1 k))))) in cube'.
  rewrite <- weaken_ih, <- weaken_ik in cube'.
  destruct (normalized_leg_change_with_beta (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 ih) Sigma (C :: Gamma) which (wk 1 ik) (var 0)
    checked W_open X_open B_open p' a' b' ih_open ik_open cube') as [leg_open _].
  assert (L_t : derivable Sigma (j_tm (C :: Gamma) L (wk_ty 1 leg_type))).
  { unfold wk_ty, leg_type, left_end, right_end. rewrite ren_ty_as_sub, subst_eqq,
      !normalized_projection_substitution, <- !wk_as_sub. exact leg_open. }
  destruct (normalized_leg_change_with_beta W X B p a b ih Sigma Gamma which ik (image m)
    checked Wt Xt Bt pt at' bt ih_t ik_t left_type) as [leg_t _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked leg_t)) as leg_formed.
  pose proof (compose_open_terms_typed Sigma Gamma S C leg_type L F checked L_t F_t) as LF_t.
  pose proof (compose_open_terms_typed Sigma Gamma C S leg_type LF recover_open checked LF_t opened) as LFG_t.
  pose proof (diagonal_projected_comparison_posting_typed which (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) Sigma (C :: Gamma)
    checked W_open X_open B_open p' a' b' h' k' ltac:(rewrite weaken_ih, weaken_ik in cube'; exact cube')) as eta_leg_t.
  assert (eta_leg_open : derivable Sigma (j_tm (C :: Gamma) eta_leg (eqT (wk_ty 1 leg_type) L LFG))).
  { assert (assoc : forall M N P, compose_open_terms (compose_open_terms M N) P =
      compose_open_terms M (compose_open_terms N P)).
    { intros M N P. unfold compose_open_terms. apply sub_tm_comp. intros [|i]; reflexivity. }
    unfold LFG, LF. rewrite assoc.
    unfold L, RelativeOneObservationCongruence.open_leg, compose_open_terms at 1.
    rewrite normalized_leg_change_substitution, !head_update_keeps_weakening.
    unfold wk_ty, leg_type, left_end, right_end.
    rewrite ren_ty_as_sub, subst_eqq, !normalized_projection_substitution, <- !wk_as_sub.
    rewrite weaken_ih, weaken_ik.
    assert (D_shift : wk 1 D = pull (wk 1 X) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 p)).
    { unfold D. rewrite !wk_as_sub, pull_substitution. reflexivity. }
    assert (d_shift : wk 1 d = diagonal (wk 1 X) (wk 1 B) (wk 1 p)).
    { unfold d. rewrite !wk_as_sub, diagonal_substitution. reflexivity. }
    assert (F_open : forall t, compose_open_terms F t =
      term (post_unary_eq_comparison (wk 1 W) (wk 1 X) (wk 1 D)
        (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) t (wk 1 d))).
    { intro t. unfold compose_open_terms, F, UnaryPostCongruence.F, UnaryPostCongruence.H, sub_hom.
      cbn [Named.faces faces base_of gap_of map sub_args option_map].
      rewrite <- !wk_as_sub. unfold post_unary_eq_comparison.
      change (sub (head_update t) (term ?posted)) with (term (sub_cel (head_update t) posted)).
      rewrite postc_substitution by discriminate.
      cbn [sub_cel sub_hom hom_of Named.faces gap_of base_of map option_map sub_args term].
      unfold sub_hom. cbn [hom_of base_of gap_of Named.faces option_map sub_args map].
      rewrite !head_update_keeps_weakening. reflexivity. }
    assert (head_at : sub (head_update (compose_open_terms F recover_open)) (var 0) =
      compose_open_terms F recover_open) by reflexivity.
    rewrite head_at, F_open, D_shift, d_shift.
    exact eta_leg_t. }
  assert (native_agree_open : derivable Sigma (j_tm Gamma diagonal_cube_projected_comparison_action
    (eqT (eqT S (recover_open[! [image m]]) (recover_open[! [image n]]))
      (observed native_cube) (observed cube)))).
  { now rewrite !recover_at. }
  pose proof (constant_result_composite_action_comparison_typed 1 image_hom raw_hom leg_type0 ih ik h k
    left_end right_end LF recover_open (image m) (image n) native_cube cube diagonal_cube_projected_comparison_action
    Sigma Gamma checked C_type S_type leg_formed opened LF_t left_type right_type native_t ct native_agree_open)
    as composite_agree.
  fold leg_composite_action LFG in composite_agree.
  pose proof (constant_result_action_comparison_typed 1 image_hom leg_type0 ih ik left_end right_end
    L LFG eta_leg (image m) (image n) native_cube cube leg_composite_action Sigma Gamma
    checked C_type leg_formed L_t LFG_t eta_leg_open left_type right_type native_t ct composite_agree) as result.
  change (derivable Sigma (j_tm Gamma diagonal_cube_projected_leg_comparison
    (eqT (eqT leg_type (L[! [image m]]) (L[! [image n]]))
      (relative_one_leg_action W X B p a b ih ik which (image m) (image n) native_cube)
      (relative_one_leg_action W X B p a b ih ik which (image m) (image n) cube)))) in result.
  unfold L in result. rewrite !RelativeOneObservationCongruence.leg_at in result.
  exact result.
Qed.
End Cube.
