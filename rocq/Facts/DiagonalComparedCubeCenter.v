(* The reflexive cube in the comparison of two posted pairs. Its over
   witness uses the native posting of the first-field computation cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubes DiagonalComparedFields
  DiagonalRetractionPasting EqualityPathTransport EqualityPointElimination EqualityPointPairComputation
  EqualityPointPairs PostUnaryEqComparison Presupposition PullbackFormation ReflexivityEquality
  RelativeOnePairSubstitution RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroOverTransport ResultTypeFormation RenamingSyntax
  SourceSubstitution UnaryComparedFieldsCenter UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Center.
Context (W X B p a b h k m e0 r0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition U := DiagonalComparedCubes.A W X B p a b h k.
Local Definition z := DiagonalComparedCubes.image W X B p a b h k m.
Local Definition id := refl (inverse_hom 1 U) z.
Local Definition H := diagonal_compared_seeded_hom W X B p a b h k z e0 r0.
Local Definition Q := ty_of (unary_post_result_hom B p H).
Local Definition prescribed := diagonal_compared_seeded_base W X B p a b h k z e0 r0.
Local Definition seed := relative_one_posted_square_fields W X B p a b h k m e0 r0.
Local Definition e := fst seed.
Local Definition r := snd seed.
Local Definition pair := relative_one_pair_transport true W X B p a b h k z z e0 r0 id e r.
Local Definition first := fst pair.
Local Definition second := snd pair.
Local Definition M := RelativeOnePairTransport.T W X B p a b h k e0 r0.
Local Definition O := RelativeOnePairTransport.R W X B p a b h k e0 r0.
Local Definition F := term (postc (Cel (sub_hom (fun i => var (1+i)) H) (var 0)) (wk 1 B) (wk 1 p)).
Local Definition family := cell Eq 1 (wk_ty 1 Q) F (wk 1 prescribed).
Definition diagonal_compared_cube_reflexive_witness :=
  equality_point_pair_first_beta true 1 U z M e.
Local Definition over_beta := equality_point_pair_over_beta true 1 U z M e O r 1.
Local Definition over_center := equality_point_pair_over_center true 1 U z M e O r 1.
Local Definition delta := eq_point_data 1 U z.
Local Definition prefix := [(Eq,a,b);(Eq,DiagonalComparedFields.l W X B p a b k,
  DiagonalComparedFields.r W X B p a b k)].
Local Definition lower_first := DiagonalComparedFields.e W X B p a b h k z e0 r0.
Local Definition lower_second := DiagonalComparedFields.f W X B p a b k e0 r0.

Local Lemma motive_at : M[^ delta] = ty_of H.
Proof.
  unfold M, delta, eq_point_data, H.
  exact (RelativeOnePairTransport.first_at W X B p a b h k e0 r0 id z).
Qed.

Local Lemma over_family_at :
  sub_ty (up_sub 1 (at_ delta)) O = family.
Proof.
  unfold O, RelativeOnePairTransport.R, family, F.
  rewrite diagonal_compared_over_substitution by discriminate.
  rewrite !sub_wk_ambient, RelativeOnePairSubstitution.sub_hom_wk.
  unfold RelativeOnePairTransport.M, RelativeOnePairTransport.P.
  rewrite diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution.
  unfold delta, eq_point_data.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [id;z]).
  fold H prescribed.
  unfold diagonal_compared_over.
  assert (Q_shift : ty_of (unary_post_result_hom (wk 1 B) (wk 1 p)
    (sub_hom (fun i => var (1+i)) H)) = wk_ty 1 Q).
  { unfold Q, wk_ty. rewrite ren_ty_as_sub, <- ty_of_substitution.
    rewrite unary_post_result_hom_substitution by discriminate.
    now rewrite <- !wk_as_sub. }
  fold F.
  rewrite <- Q_shift.
  unfold eqT.
  rewrite positive_view_ty_of by (change (0 < 3); lia).
  reflexivity.
Qed.

Definition diagonal_compared_cube_reflexive_over :=
  unary_compared_fields_center W X B p prefix lower_first lower_second prescribed
    first e second r diagonal_compared_cube_reflexive_witness over_beta.

Theorem diagonal_compared_cube_reflexive_pair_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m (eqq W X a b h k)) ->
  let center := DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a) in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  let H' := diagonal_compared_seeded_cube_hom W X B p a b h k m m id e0 r0 in
  let base' := diagonal_compared_seeded_cube_base W X B p a b h k m m id e0 r0 in
  derivable Sigma (j_tm Gamma diagonal_compared_cube_reflexive_witness (ty_of H')) /\
  derivable Sigma (j_tm Gamma diagonal_compared_cube_reflexive_over
    (diagonal_compared_over B p H' base' diagonal_compared_cube_reflexive_witness)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt center e0t r0t H' base'.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k m d
    checked Wt Xt Dt dt at' bt ht kt mt) as zt.
  cbv zeta in zt. rewrite post_unary_eq_comparison_type in zt.
  change (derivable Sigma (j_tm Gamma z U)) in zt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked zt)) as U_type.
  assert (idt : derivable Sigma (j_tm Gamma id (eqT U z z))).
  { pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type zt) as id_type.
    exact id_type. }
  destruct (diagonal_compared_seeded_fields_typed W X B p a b h k z e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt zt e0t r0t) as [H_type prescribed_t].
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k m e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as seed_t.
  change (let (e,r) := seed in derivable Sigma (j_tm Gamma e (ty_of H)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p H prescribed e))) in seed_t.
  assert (both : derivable Sigma (j_tm Gamma e (ty_of H)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p H prescribed e))).
  { unfold e,r. destruct seed; exact seed_t. }
  destruct both as [et rt].
  pose proof (relative_one_pair_transport_typed true W X B p a b h k z z e0 r0 Sigma Gamma id e r
    checked Wt Xt Bt pt at' bt ht kt zt zt idt e0t r0t et rt) as pair_t.
  assert (both : derivable Sigma (j_tm Gamma first (ty_of H)) /\
    derivable Sigma (j_tm Gamma second (diagonal_compared_over B p H prescribed first))).
  { change (let (e,r) := pair in derivable Sigma (j_tm Gamma e (ty_of H)) /\
      derivable Sigma (j_tm Gamma r (diagonal_compared_over B p H prescribed e))) in pair_t.
    unfold first,second. destruct pair; exact pair_t. }
  destruct both as [first_t second_t].
  destruct (equality_point_pair_beta_from_typing true 1 U z M e O r 1 Sigma Gamma _ _ first_t second_t)
    as [beta_t gamma_t].
  change (derivable Sigma (j_tm Gamma diagonal_compared_cube_reflexive_witness
    (eqT (M[^ delta]) first e))) in beta_t.
  change (derivable Sigma (j_tm Gamma over_beta (eqT (O[^ first :: delta]) second over_center))) in gamma_t.
  rewrite motive_at in beta_t.
  assert (over_at : O[^ first :: delta] = diagonal_compared_over B p H prescribed first).
  { exact (RelativeOnePairTransport.over_at W X B p a b h k e0 r0 first id z). }
  rewrite over_at in gamma_t.
  assert (center_shape : over_center =
    equality_point_transport false 1 (ty_of H) e first diagonal_compared_cube_reflexive_witness family r).
  { change (equality_point_transport false 1 (M[^ delta]) e
      (sub (at_ delta) (equality_point_open_first true 1 U z M e))
      diagonal_compared_cube_reflexive_witness (sub_ty (up_sub 1 (at_ delta)) O) r =
      equality_point_transport false 1 (ty_of H) e first diagonal_compared_cube_reflexive_witness family r).
    rewrite motive_at, over_family_at.
    assert (first_at : sub (at_ delta) (equality_point_open_first true 1 U z M e) = first).
    { exact (EqualityPointPairs.equality_point_open_first_instance true 1 U z M e z id). }
    now rewrite first_at. }
  rewrite center_shape in gamma_t.
  split.
  - exact beta_t.
  - pose proof (unary_compared_fields_center_typed W X B p prefix lower_first lower_second
      prescribed first e second r diagonal_compared_cube_reflexive_witness over_beta Sigma Gamma
      checked ltac:(repeat constructor) Wt Xt Bt pt prescribed_t first_t et second_t rt beta_t gamma_t) as result.
    exact result.
Qed.
Theorem diagonal_compared_cube_reflexive_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m (eqq W X a b h k)) ->
  let center := DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a) in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  let H' := diagonal_compared_seeded_cube_hom W X B p a b h k m m id e0 r0 in
  let base' := diagonal_compared_seeded_cube_base W X B p a b h k m m id e0 r0 in
  derivable Sigma (j_tm Gamma diagonal_compared_cube_reflexive_witness (ty_of H')) /\
  exists over, derivable Sigma (j_tm Gamma over
    (diagonal_compared_over B p H' base' diagonal_compared_cube_reflexive_witness)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt center e0t r0t H' base'.
  destruct (diagonal_compared_cube_reflexive_pair_typed Sigma Gamma checked Wt Xt Bt pt at' bt ht kt mt e0t r0t)
    as [first_t over_t].
  split; [exact first_t|]. now exists diagonal_compared_cube_reflexive_over.
Qed.
End Center.
