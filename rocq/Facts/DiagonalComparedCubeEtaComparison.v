(* The two level-two fields identify the evaluation of a reflected
   level-one comparison on the transported and terminal pairs. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition DependentPairApplication DependentPairEvaluation
  DependentPairPathApplication DiagonalComparedCubes DiagonalComparedCubeOverReadback DiagonalComparedFields
  DiagonalComparedPairNaturality DiagonalComparedPairOpen EqualityPathTransport EqualityPointElimination
  PostUnaryEqComparison Presupposition PullbackFormation RelativeOnePairTransport RelativeTruncationComparisonStep RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport ResultTypeFormation.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Comparison.
Context (W X B p a b h k m n cube e r eta : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition S := eqq W X a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition e0 := fst seed.
Local Definition r0 := snd seed.
Local Definition C := diagonal_compared_pair_open_first W X B p a b h k e0 r0.
Local Definition R := diagonal_compared_pair_open_over W X B p a b h k e0 r0.
Local Definition V := diagonal_compared_pair_output_at_point W X B p a b h k.
Local Definition M := diagonal_compared_pair_native_body W X B p a b h k.
Local Definition Cn := C[^ [image n]].
Local Definition Rn := dependent_pair_over_at_point R (image n).
Local Definition y := image n.
Local Definition eta_y := dependent_pair_at_point eta y.
Local Definition K := cell Eq 1 A y (M[! [y]]).
Local Definition moved := DiagonalComparedCubeOverReadback.transported W X B p a b h k m n cube.
Local Definition terminal := DiagonalComparedCubeOverReadback.pair W X B p a b h k n.
Local Definition c_type := diagonal_compared_cube_hom W X B p a b h k m n cube.
Local Definition c_base := diagonal_compared_cube_base W X B p a b h k m n cube.
Definition diagonal_compared_cube_eta_moved := eta[! [snd moved;fst moved;y]].
Definition diagonal_compared_cube_eta_terminal := eta[! [snd terminal;fst terminal;y]].

Theorem diagonal_compared_cube_eta_comparison_inhabited Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A (image m) y)) ->
  derivable Sigma (j_tm Gamma e (ty_of c_type)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p c_type c_base e)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 V)) ->
  exists path, derivable Sigma (j_tm Gamma path
    (eqT K diagonal_compared_cube_eta_moved diagonal_compared_cube_eta_terminal)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct et rt eta_t.
  destruct (diagonal_compared_cube_pair_over_comparison_typed W X B p a b h k m n cube e r Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct et rt) as (e_moved & r_moved & e_term & r_term & cap & cap_t).
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X _ a b h k n _
    checked Wt Xt Dt dt at' bt ht kt nt) as yt.
  cbv zeta in yt. rewrite post_unary_eq_comparison_type in yt.
  change (derivable Sigma (j_tm Gamma y A)) in yt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked yt)) as At.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  change (derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a (RelativeOnePairTransport.open_center W X B p a) e0))) in seed_t.
  destruct seed_t as [e0t r0t].
  destruct (diagonal_compared_pair_open_formed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as [C_t R_t].
  pose proof (dependent_pair_over_at_point_formed Sigma Gamma A C R y checked R_t yt) as Rn_t.
  pose proof (dependent_pair_at_point_typed A C R V eta y Sigma Gamma checked eta_t yt) as eta_y_t.
  assert (V_at : V[^ [y]] = K).
  { unfold V, diagonal_compared_pair_output_at_point, K.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening.
    reflexivity. }
  rewrite V_at in eta_y_t. fold eta_y Rn Cn in eta_y_t.
  assert (Cx_shape : Cn = ty_of (DiagonalComparedCubeOverReadback.H W X B p a b h k n)).
  { unfold Cn,C. now rewrite diagonal_compared_pair_first_at. }
  assert (Rx_shape : forall t, (Rn[^ [t]]) = diagonal_compared_over B p
    (DiagonalComparedCubeOverReadback.H W X B p a b h k n) (DiagonalComparedCubeOverReadback.base W X B p a b h k n) t).
  { intros t. unfold Rn,R,y. rewrite dependent_pair_over_at_point_type. now rewrite diagonal_compared_pair_over_at. }
  assert (e_type_shape : ty_of c_type = cell Eq 1 Cn (fst moved) (fst terminal)).
  { unfold c_type, diagonal_compared_cube_hom, diagonal_compared_seeded_cube_hom, relative_comparison_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face, Cx_shape. reflexivity. }
  rewrite e_type_shape in et.
  fold moved terminal in e_moved, r_moved, e_term, r_term.
  rewrite <- Cx_shape in e_moved,e_term.
  change (derivable Sigma (j_tm Gamma (snd moved) (diagonal_compared_over B p
    (DiagonalComparedCubeOverReadback.H W X B p a b h k n)
    (DiagonalComparedCubeOverReadback.base W X B p a b h k n) (fst moved)))) in r_moved.
  rewrite <- Rx_shape in r_moved,r_term.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e_term)) as Cn_t.
  pose proof (dependent_pair_apply_typed Cn Rn eta_y Sigma Gamma K (fst terminal) (snd terminal)
    checked eta_y_t e_term r_term) as eta_eval.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eta_eval)) as K_t.
  assert (Cgap : derivable Sigma (j_side (s_gap Eq 1 Cn))).
  { unfold Cn,C. rewrite DiagonalComparedPairNaturality.point_first_shape.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (Rgap : forall t, derivable Sigma (j_side (s_gap Eq 1 (Rn[^ [t]])))).
  { intro t. unfold Rn,R. rewrite DiagonalComparedPairNaturality.point_over_shape.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (Kgap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (Rguard : derivable Sigma (j_side (s_cells (wk_ty 1 Rn)))).
  { eapply derive; [apply r_side|constructor]. unfold Rn, dependent_pair_over_at_point, R,
      diagonal_compared_pair_open_over, diagonal_compared_over, eqT,wk_ty. discriminate. }
  assert (Kshape : forall v w, eqT K v w = cell Eq 1 K v w).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ K_t). }
  assert (Rshape : forall t v w, eqT (Rn[^ [t]]) v w = cell Eq 1 (Rn[^ [t]]) v w).
  { intros. unfold Rn,R. rewrite DiagonalComparedPairNaturality.point_over_shape. reflexivity. }
  fold moved terminal in cap_t.
  unfold DiagonalComparedCubeOverReadback.back, DiagonalComparedCubeOverReadback.target in cap_t.
  fold moved terminal in cap_t.
  rewrite <- Cx_shape, <- Rx_shape in cap_t.
  change (derivable Sigma (j_tm Gamma cap (eqT (Rn[^ [fst moved]])
    (equality_point_transport false 1 Cn (fst terminal) (fst moved) e Rn (snd terminal))
    (snd moved)))) in cap_t.
  rewrite Rshape in cap_t.
  destruct (dependent_pair_comparison_inhabited 1 Cn Rn K eta_y (fst terminal) (snd terminal)
    Sigma Gamma (fst moved) e (snd moved) cap checked Cn_t Rn_t K_t eta_y_t
    e_term r_term e_moved r_moved et cap_t Cgap Rguard (Rgap _) (Rgap _) Kgap
    (Rshape _) Kshape (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t K_t)) as [path path_t].
  unfold DependentPairPathApplication.fixed, eta_y in path_t.
  rewrite !dependent_pair_at_point_term in path_t. now exists path.
Qed.
End Comparison.
