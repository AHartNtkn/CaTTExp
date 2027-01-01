(* Recover the exact action on the moving first field from a level-two
   comparison and its reference comparison at the native posted cube. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedCubes DiagonalComparedPairFirstAction DiagonalComparedPostedCube
  DiagonalCubeProjectedComparison DiagonalComparedFields EqualityPathTransport
  PostUnaryCube PostUnaryEqComparison Presupposition PullbackFormation RelativeOneObservationCongruence RelativeOnePairTransport
  RelativeTruncationComparisonStep RelativeZeroInnerTransport RelativeZeroFieldTransport RelativeZeroOverTransport ResultTypeFormation.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Recover.
Context (W X B p a b h k m n cube e : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition S := eqq W X a b h k.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition e0 := fst seed.
Local Definition r0 := snd seed.
Local Definition chosen := diagonal_cube_projected_comparison true W X B p a b h k m n cube.
Local Definition native := DiagonalCubeProjectedComparison.native_cube true W X B p a b h k m n cube.
Local Definition initial := relative_one_posted_square_fields W X B p a b h k m e0 r0.
Local Definition terminal := relative_one_posted_square_fields W X B p a b h k n e0 r0.
Local Definition transported t :=
  relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0 t (fst initial) (snd initial).
Local Definition H t := diagonal_compared_cube_hom W X B p a b h k m n t.
Local Definition base t := diagonal_compared_cube_base W X B p a b h k m n t.
Local Definition T := ty_of (diagonal_compared_seeded_hom W X B p a b h k (image n) e0 r0).
Local Definition action :=
  DiagonalComparedPairFirstAction.move true W X B p a b h k (image m) (image n) e0 r0.
Local Definition d0 := DiagonalCubeProjectedComparison.ih W X B p a b h.
Local Definition d1 := DiagonalCubeProjectedComparison.ik W X B p a b k.
Local Definition leg :=
  DiagonalCubeProjectedComparison.leg true W X B p a b h k.
Local Definition leg_type :=
  DiagonalCubeProjectedComparison.leg_type true W X B p a b h k.
Local Definition leg_action :=
  relative_one_leg_action W X B p a b d0 d1 true (image m) (image n).
Local Definition source := DiagonalComparedPairFirstAction.C W X B p a b k.
Local Definition start := DiagonalComparedPairFirstAction.first W X B p a b h k (image m) e0 r0.
Local Definition finish := DiagonalComparedPairFirstAction.first W X B p a b h k (image n) e0 r0.

Local Lemma H_shape t : ty_of (H t) = cell Eq 1 T (fst (transported t)) (fst terminal).
Proof.
  unfold H, diagonal_compared_cube_hom, diagonal_compared_seeded_cube_hom, relative_comparison_hom.
  now rewrite ReflexivityTemplate.reflexivity_type_add_face.
Qed.
Local Lemma T_shape :
  T = cell Eq 1 source finish (DiagonalComparedPairFirstAction.last W X B p a b k e0 r0).
Proof.
  unfold T, diagonal_compared_seeded_hom.
  now rewrite ReflexivityTemplate.reflexivity_type_add_face.
Qed.

Theorem diagonal_compared_cube_first_recovery_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A (image m) (image n))) ->
  derivable Sigma (j_tm Gamma e (ty_of (H cube))) ->
  derivable Sigma (j_tm Gamma chosen (eqT S m n)) /\
  derivable Sigma (j_tm Gamma
    (diagonal_cube_projected_leg_comparison true W X B p a b h k m n cube)
    (eqT (eqT leg_type (leg (image m)) (leg (image n))) (leg_action native) (leg_action cube))) /\
  exists f s first,
    derivable Sigma (j_tm Gamma f (ty_of (H native))) /\
    derivable Sigma (j_tm Gamma s (diagonal_compared_over B p (H native) (base native) f)) /\
    derivable Sigma (j_tm Gamma first
      (eqT (cell Eq 1 source start finish) (action native) (action cube))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct et.
  destruct (diagonal_cube_projected_comparison_typed true W X B p a b h k m n cube Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct) as [choose_t [_ leg_t]].
  fold chosen in choose_t. split; [exact choose_t|]. split; [exact leg_t|].
  destruct (diagonal_compared_posted_cube_pair_inhabited W X B p a b h k m Sigma Gamma n chosen
    checked Wt Xt Bt pt at' bt ht kt mt nt choose_t) as (f & s & ft & st).
  pose proof ft as native_field_t.
  change (derivable Sigma (j_tm Gamma f (ty_of (H native)))) in native_field_t.
  rewrite H_shape in native_field_t, et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_field_t)) as native_field_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ native_field_type) as [native_first terminal_first].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked et))) as [prescribed_first _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_first)) as Tt.
  assert (T_gap : derivable Sigma (j_side (s_gap Eq 1 T))).
  { rewrite T_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 T (fst (transported native)) (fst terminal)
    (fst (transported cube)) f e checked Tt T_gap native_first terminal_first prescribed_first native_field_t et)
    as agreement.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  change (derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a (RelativeOnePairTransport.open_center W X B p a) e0))) in seed_t.
  destruct seed_t as [e0t r0t].
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k m e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as lower_t.
  fold initial in lower_t. destruct initial as [ie ir] eqn:initial_at.
  cbn zeta in lower_t. destruct lower_t as [iet irt].
  assert (iet' : derivable Sigma (j_tm Gamma ie (cell Eq 1 source start
    (DiagonalComparedPairFirstAction.last W X B p a b k e0 r0)))).
  { change (derivable Sigma (j_tm Gamma ie
      (ty_of (diagonal_compared_seeded_hom W X B p a b h k (image m) e0 r0)))) in iet.
    unfold diagonal_compared_seeded_hom in iet. rewrite ReflexivityTemplate.reflexivity_type_add_face in iet.
    exact iet. }
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as diag_t.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X _ a b h k m _
    checked Wt Xt Dt diag_t at' bt ht kt mt) as im_m.
  cbv zeta in im_m. rewrite post_unary_eq_comparison_type in im_m.
  change (derivable Sigma (j_tm Gamma (image m) A)) in im_m.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked im_m)) as A_t.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ A_t) in ct.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked ct)))
    as [_ im_n].
  pose proof (post_unary_cube_typed Sigma Gamma W X _ a b h k m n chosen _
    checked Wt Xt Dt diag_t at' bt ht kt mt nt choose_t) as native_t.
  cbv zeta in native_t. rewrite post_unary_cube_type, post_unary_eq_comparison_type in native_t.
  change (derivable Sigma (j_tm Gamma native (eqT A (image m) (image n)))) in native_t.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ A_t) in native_t.
  rewrite <- (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt) in agreement.
  unfold transported in agreement. rewrite initial_at in agreement. cbn [fst snd] in agreement.
  pose proof (diagonal_compared_first_action_reflected_typed true W X B p a b h k (image m) (image n)
    e0 r0 ie ir native cube _ Sigma Gamma checked Wt Xt Bt pt at' bt ht kt im_m im_n native_t ct
    e0t r0t iet' agreement) as first_t.
  exists f, s. eexists. split; [exact ft|]. split; [exact st|exact first_t].
Qed.
End Recover.
