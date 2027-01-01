(* Reflect the prescribed cube using the exact original-projection fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultCompositeActionComparison
  ContractionReflexivityTyping DependentPairApplication DependentPairEvaluation DiagonalComparedCubeEtaComparison DiagonalComparedCubes
  DiagonalComparedFields DiagonalComparedPairNaturality DiagonalComparedPairOpen DiagonalCubeProjectedComparison
  EqualityPathTransport EqualityPointElimination PointMotiveNaturality PostUnaryCube PostUnaryEqComparison
  Presupposition PullbackFormation RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport ResultTypeFormation DiagonalComparedPostedCube SquareResultCongruence.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Reflect.
Context (W X B p a b h k m n cube e r : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition A0 := DiagonalCubeProjectedComparison.image_hom W X B p a b.
Local Definition ih := DiagonalCubeProjectedComparison.ih W X B p a b h.
Local Definition ik := DiagonalCubeProjectedComparison.ik W X B p a b k.
Local Definition S := eqq W X a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition x := image m.
Local Definition y := image n.
Local Definition H := diagonal_compared_cube_hom W X B p a b h k m n.
Local Definition base := diagonal_compared_cube_base W X B p a b h k m n.
Local Definition chosen := diagonal_cube_projected_comparison true W X B p a b h k m n cube.
Local Definition native := DiagonalCubeProjectedComparison.native_cube true W X B p a b h k m n cube.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition e0 := fst seed.
Local Definition r0 := snd seed.
Local Definition M := diagonal_compared_pair_native_body W X B p a b h k.
Local Definition C := diagonal_compared_pair_open_first W X B p a b h k e0 r0.
Local Definition R := diagonal_compared_pair_open_over W X B p a b h k e0 r0.
Local Definition V := diagonal_compared_pair_output_at_point W X B p a b h k.
Local Definition pair := relative_one_posted_square_fields W X B p a b h k m e0 r0.
Local Definition F := DiagonalCubeProjectedComparison.F W X B p a b h k.
Local Definition G := DiagonalCubeProjectedComparison.recover_open true W X B p a b h k.

Local Lemma at_point t : V[^ [t]] = cell Eq 1 A t (M[! [t]]).
Proof.
  unfold V, diagonal_compared_pair_output_at_point.
  rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening.
  reflexivity.
Qed.

Theorem diagonal_compared_cube_reflects Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A x y)) ->
  derivable Sigma (j_tm Gamma e (ty_of (H cube))) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p (H cube) (base cube) e)) ->
  derivable Sigma (j_tm Gamma chosen (eqT S m n)) /\
  exists path, derivable Sigma (j_tm Gamma path (eqT (eqT A x y) native cube)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct et rt.
  destruct (diagonal_cube_projected_comparison_typed true W X B p a b h k m n cube Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct) as [chosen_t [act_t _]].
  fold chosen in chosen_t. split; [exact chosen_t|].
  destruct (diagonal_compared_posted_cube_pair_inhabited W X B p a b h k m Sigma Gamma n chosen
    checked Wt Xt Bt pt at' bt ht kt mt nt chosen_t) as (f & s & ft & st).
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  assert (image_t : forall j, derivable Sigma (j_tm Gamma j S) ->
    derivable Sigma (j_tm Gamma (image j) A)).
  { intros j jt. pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k j d
      checked Wt Xt Dt dt at' bt ht kt jt) as posted.
    cbv zeta in posted. rewrite post_unary_eq_comparison_type in posted. exact posted. }
  pose proof (image_t m mt) as xt. fold x in xt. pose proof (image_t n nt) as yt. fold y in yt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as St.
  pose proof (post_unary_cube_typed Sigma Gamma W X D a b h k m n chosen d checked Wt Xt Dt dt at' bt ht kt
    mt nt chosen_t) as native_t.
  cbv zeta in native_t. rewrite post_unary_cube_type, post_unary_eq_comparison_type in native_t.
  change (derivable Sigma (j_tm Gamma native (eqT A x y))) in native_t.
  assert (shape : eqT A x y = cell Eq 1 A x y).
  { exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  pose proof native_t as np. pose proof ct as pp. rewrite shape in np,pp.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  change (derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a (RelativeOnePairTransport.open_center W X B p a) e0))) in seed_t.
  destruct seed_t as [e0t r0t].
  destruct (diagonal_compared_pair_open_inhabited W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as [eta eta_t].
  change (derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 V))) in eta_t.
  destruct (diagonal_compared_pair_native_components_typed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as [F_t G_t].
  pose proof (diagonal_compared_pair_native_body_typed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as Mt.
  assert (projection_agree : derivable Sigma (j_tm Gamma (diagonal_cube_projected_comparison_action
    true W X B p a b h k m n cube) (eqT (eqT S (G[! [x]]) (G[! [y]]))
      (square_result_congruence 1 A S G x y native) (square_result_congruence 1 A S G x y cube)))).
  { unfold G,x,y. rewrite !DiagonalCubeProjectedComparison.recover_at.
    exact act_t. }
  pose proof (constant_result_composite_action_comparison_typed 1 A0 (DiagonalCubeProjectedComparison.raw_hom W X a b) A0
    ih ik h k ih ik F G x y native cube _ Sigma Gamma checked At St At G_t F_t xt yt np pp projection_agree) as composed.
  pose proof (diagonal_compared_pair_native_body_composition W X B p a b h k) as M_shape.
  fold M F G in M_shape.
  unfold ConstantResultCompositeActionComparison.both, ConstantResultCompositeActionComparison.HG in composed.
  rewrite <- !M_shape in composed.
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k m e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as pair_t.
  assert (payload : derivable Sigma (j_tm Gamma (fst pair) (C[^ [x]])) /\
    derivable Sigma (j_tm Gamma (snd pair) (R[^ [fst pair;x]]))).
  { unfold C,R. rewrite diagonal_compared_pair_first_at, diagonal_compared_pair_over_at.
    unfold pair. destruct (relative_one_posted_square_fields W X B p a b h k m e0 r0). exact pair_t. }
  destruct payload as [first second].
  destruct (diagonal_compared_pair_naturality_inhabited W X B p a b h k e0 r0 x (fst pair) (snd pair) eta
    Sigma Gamma y native checked Wt Xt Bt pt at' bt ht kt e0t r0t xt first second yt np eta_t)
    as [native_nat native_nat_t].
  destruct (diagonal_compared_pair_naturality_inhabited W X B p a b h k e0 r0 x (fst pair) (snd pair) eta
    Sigma Gamma y cube checked Wt Xt Bt pt at' bt ht kt e0t r0t xt first second yt pp eta_t)
    as [cube_nat cube_nat_t].
  destruct (diagonal_compared_cube_eta_comparison_inhabited W X B p a b h k m n native f s eta Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt native_t ft st eta_t) as [native_eta native_eta_t].
  destruct (diagonal_compared_cube_eta_comparison_inhabited W X B p a b h k m n cube e r eta Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct et rt eta_t) as [cube_eta cube_eta_t].
  set (eta_0 := DiagonalComparedPairNaturality.eta_x x (fst pair) (snd pair) eta).
  set (eta_E := DiagonalComparedPairNaturality.eta_E W X B p a b h k e0 r0 x (fst pair) (snd pair) eta).
  set (K := cell Eq 1 A y (M[! [y]])).
  set (eval := PointMotiveNaturality.at_point eta_E y).
  set (terminal := diagonal_compared_cube_eta_terminal W X B p a b h k n eta).
  assert (realize : forall t, eval t = diagonal_compared_cube_eta_moved W X B p a b h k m n t eta).
  { intros t. unfold eval, PointMotiveNaturality.at_point, eta_E.
    rewrite diagonal_compared_pair_naturality_eta_instance. reflexivity. }
  assert (n_cap : derivable Sigma (j_tm Gamma native_eta (eqT K (eval native) terminal))).
  { rewrite realize. exact native_eta_t. }
  assert (c_cap : derivable Sigma (j_tm Gamma cube_eta (eqT K (eval cube) terminal))).
  { rewrite realize. exact cube_eta_t. }
  assert (K_t : derivable Sigma (j_ty Gamma K)).
  { pose proof (constant_body_instance _ _ _ _ _ _ checked Mt yt) as im.
    apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity]. }
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (K_shape : forall t u, eqT K t u = cell Eq 1 K t u).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ K_t). }
  rewrite K_shape in n_cap,c_cap.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked n_cap))) as [e_native e_last].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked c_cap))) as [e_cube _].
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 K (eval native) terminal (eval cube)
    native_eta cube_eta checked K_t K_gap e_native e_last e_cube n_cap c_cap) as eta_agree.
  rewrite <- K_shape in eta_agree.
  pose proof (dependent_pair_at_point_typed A C R V eta x Sigma Gamma checked eta_t xt) as eta_0_open.
  rewrite at_point in eta_0_open.
  rewrite <- dependent_pair_over_at_point_type in second.
  pose proof (dependent_pair_apply_typed (C[^ [x]]) (dependent_pair_over_at_point R x) (dependent_pair_at_point eta x)
    Sigma Gamma (cell Eq 1 A x (M[! [x]])) (fst pair) (snd pair) checked eta_0_open first second) as eta_0_t.
  rewrite dependent_pair_at_point_term in eta_0_t. fold eta_0 in eta_0_t.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ At) in composed.
  pose proof (point_motive_path_reflect_typed 1 A0 ih ik M x eta_0 eta_E y native cube _ _ native_nat cube_nat
    Sigma Gamma checked At xt yt np pp Mt eta_0_t composed eta_agree native_nat_t cube_nat_t) as reflected.
  eexists; exact reflected.
Qed.
End Reflect.
