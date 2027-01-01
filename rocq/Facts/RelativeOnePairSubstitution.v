(* Literal substitution of the posted comparison pair and its transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields DiagonalPathSubstitution
  EqualityPointPairs PasteSubstitution PostSquareReflexivity PostUnaryEqComparison PullbackFormation
  RelativeOnePairTransport RelativeZeroInnerTransport RelativeZeroNativeCenterSubstitution
  RelativeZeroOverSubstitution RelativeZeroOverTransport SourceSubstitution Substitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma sub_hom_comp H f g h :
  (forall i, sub g (f i) = h i) -> sub_hom g (sub_hom f H) = sub_hom h H.
Proof.
  intro action. destruct H as [base gap fs].
  assert (faces_action : map (fun '(k,x,y) => (k, sub g x, sub g y))
    (map (fun '(k,x,y) => (k, sub f x, sub f y)) fs) =
    map (fun '(k,x,y) => (k, sub h x, sub h y)) fs).
  { rewrite map_map. apply map_ext. intros [[k x] y].
    cbn beta iota. now rewrite (sub_tm_comp x f g h action), (sub_tm_comp y f g h action). }
  unfold sub_hom. cbn [base_of gap_of faces]. rewrite faces_action.
  destruct base as [[inputs output]|]; [|reflexivity].
  cbn [option_map]. unfold sub_args. rewrite map_map, (sub_tm_comp output f g h action).
  assert (inputs_action : map (fun t => sub g (sub f t)) inputs = map (sub h) inputs).
  { apply map_ext. intros t. now apply sub_tm_comp. }
  now rewrite inputs_action.
Qed.

Local Lemma sub_hom_wk rho H :
  sub_hom (up_sub 1 rho) (sub_hom (fun i => var (1+i)) H) =
  sub_hom (fun i => var (1+i)) (sub_hom rho H).
Proof.
  transitivity (sub_hom (fun i => wk 1 (rho i)) H).
  - apply sub_hom_comp. intro i. change (up_sub 1 rho (1+i) = wk 1 (rho i)). now rewrite up_sub_shift.
  - symmetry. apply sub_hom_comp. intro i. now rewrite <- wk_as_sub.
Qed.

Section Open.
Context (rho : nat -> tm) (W X B p a b h e0 r0 k' lambda' : tm).
Local Abbreviation W' := (sub rho W).
Local Abbreviation X' := (sub rho X).
Local Abbreviation B' := (sub rho B).
Local Abbreviation p' := (sub rho p).
Local Abbreviation a' := (sub rho a).
Local Abbreviation b' := (sub rho b).
Local Abbreviation h' := (sub rho h).
Local Abbreviation e0' := (sub rho e0).
Local Abbreviation r0' := (sub rho r0).
Local Abbreviation lift := (up_sub 2 rho).
Local Abbreviation H := (RelativeOnePairTransport.open_hom W X B p a b h e0 r0 k' lambda').
Local Abbreviation H' := (RelativeOnePairTransport.open_hom W' X' B' p' a' b' h' e0' r0' (sub lift k') (sub lift lambda')).
Local Abbreviation w := (RelativeOnePairTransport.open_base W X B p a b h e0 r0 k' lambda').
Local Abbreviation w' := (RelativeOnePairTransport.open_base W' X' B' p' a' b' h' e0' r0' (sub lift k') (sub lift lambda')).

Local Lemma open_hom_action : sub_hom lift H = H'.
Proof.
  unfold RelativeOnePairTransport.open_hom.
  now rewrite diagonal_compared_seeded_hom_substitution, !sub_wk_ambient.
Qed.
Local Lemma open_base_action : sub lift w = w'.
Proof.
  unfold RelativeOnePairTransport.open_base.
  now rewrite diagonal_compared_seeded_base_substitution, !sub_wk_ambient.
Qed.
Local Lemma open_type_action :
  sub_ty lift (RelativeOnePairTransport.open_type W X B p a b h e0 r0 k' lambda') =
  RelativeOnePairTransport.open_type W' X' B' p' a' b' h' e0' r0' (sub lift k') (sub lift lambda').
Proof.
  unfold RelativeOnePairTransport.open_type. now rewrite <- ty_of_substitution, open_hom_action.
Qed.
Local Lemma open_over_action :
  sub_ty (up_sub 1 lift) (RelativeOnePairTransport.open_over W X B p a b h e0 r0 k' lambda') =
  RelativeOnePairTransport.open_over W' X' B' p' a' b' h' e0' r0' (sub lift k') (sub lift lambda').
Proof.
  unfold RelativeOnePairTransport.open_over.
  rewrite diagonal_compared_over_substitution by discriminate.
  now rewrite !sub_wk_ambient, sub_hom_wk, open_hom_action, open_base_action.
Qed.
End Open.

Lemma relative_one_pair_transport_substitution rho orientation W X B p a b h k lambda0 lambda e0 r0 delta e r :
  let transported := relative_one_pair_transport orientation W X B p a b h k lambda0 lambda e0 r0 delta e r in
  (sub rho (fst transported), sub rho (snd transported)) =
  relative_one_pair_transport orientation (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho lambda0) (sub rho lambda)
    (sub rho e0) (sub rho r0) (sub rho delta) (sub rho e) (sub rho r).
Proof.
  unfold relative_one_pair_transport. rewrite equality_point_pair_substitution.
  assert (first_shape : forall W X B p a b h k e0 r0,
    RelativeOnePairTransport.T W X B p a b h k e0 r0 =
    RelativeOnePairTransport.open_type W X B p a b h e0 r0 (wk 2 k) (var 1)) by reflexivity.
  assert (over_shape : forall W X B p a b h k e0 r0,
    RelativeOnePairTransport.R W X B p a b h k e0 r0 =
    RelativeOnePairTransport.open_over W X B p a b h e0 r0 (wk 2 k) (var 1)) by reflexivity.
  rewrite !first_shape, !over_shape, open_type_action, open_over_action, !sub_wk_ambient.
  unfold RelativeOnePairTransport.A, RelativeOnePairTransport.post,
    RelativeOnePairTransport.Z, RelativeOnePairTransport.d.
  unfold DiagonalRetractionPasting.post.
  now rewrite subst_eqq, !DiagonalPathSubstitution.post_equation_substitution,
    !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Local Lemma post_square_reflexivity_substitution rho W X B p a b h :
  sub rho (post_square_reflexivity W X B p a b h) =
  post_square_reflexivity (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho h).
Proof. reflexivity. Qed.

Local Lemma diagonal_compared_reflexive_pair_substitution rho W X B p a b h e0 r0 :
  (sub rho (diagonal_compared_reflexive_witness W X B p a b h e0 r0),
   sub rho (diagonal_compared_reflexive_comparison W X B p a b h e0 r0)) =
  (diagonal_compared_reflexive_witness (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho e0) (sub rho r0),
   diagonal_compared_reflexive_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho e0) (sub rho r0)).
Proof.
  unfold diagonal_compared_reflexive_witness, diagonal_compared_reflexive_comparison,
    DiagonalComparedFields.z, DiagonalComparedFields.Z, DiagonalComparedFields.d0, DiagonalComparedFields.seed.
  rewrite relative_zero_transport_beta_substitution, relative_zero_native_center_comparison_substitution.
  pose proof (relative_zero_seeded_fields_substitution rho W X B p a b h e0 r0) as pair.
  cbv zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  rewrite !first, second.
  unfold DiagonalRetractionPasting.post.
  now rewrite !DiagonalPathSubstitution.post_equation_substitution, !pull_substitution, !diagonal_substitution.
Qed.

Lemma relative_one_posted_reflexivity_fields_substitution rho W X B p a b h e0 r0 :
  let pair := relative_one_posted_reflexivity_fields W X B p a b h e0 r0 in
  (sub rho (fst pair), sub rho (snd pair)) =
  relative_one_posted_reflexivity_fields (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho e0) (sub rho r0).
Proof.
  unfold relative_one_posted_reflexivity_fields.
  rewrite relative_one_pair_transport_substitution, post_square_reflexivity_substitution.
  pose proof (diagonal_compared_reflexive_pair_substitution rho W X B p a b h e0 r0) as pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  rewrite first, second.
  unfold RelativeOnePairTransport.identity, RelativeOnePairTransport.A0, RelativeOnePairTransport.image,
    RelativeOnePairTransport.posted_identity, RelativeOnePairTransport.Z0, RelativeOnePairTransport.d0,
    DiagonalRetractionPasting.post.
  rewrite !subst_reflT, !subst_eqm, !subst_thenm.
  change (sub rho (term (post_unary_eq_comparison W X (pull X X B p p) a b h h
    (reflT (eqm W X a b) h) (diagonal X B p)))) with
    (term (sub_cel rho (post_unary_eq_comparison W X (pull X X B p p) a b h h
    (reflT (eqm W X a b) h) (diagonal X B p)))).
  now rewrite post_unary_eq_comparison_substitution, subst_reflT, subst_eqm,
    DiagonalPathSubstitution.post_equation_substitution, !pull_substitution, !diagonal_substitution.
Qed.

Lemma relative_one_posted_square_fields_substitution rho W X B p a b h k m e0 r0 :
  let pair := relative_one_posted_square_fields W X B p a b h k m e0 r0 in
  (sub rho (fst pair), sub rho (snd pair)) =
  relative_one_posted_square_fields (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho m) (sub rho e0) (sub rho r0).
Proof.
  unfold relative_one_posted_square_fields. cbv zeta.
  rewrite equality_point_pair_substitution.
  unfold RelativeOnePairTransport.C, RelativeOnePairTransport.Q, RelativeOnePairTransport.L.
  rewrite open_type_action, open_over_action, subst_eqm.
  assert (moving_action :
    sub (up_sub 2 rho) (RelativeOnePairTransport.moving_square W X B p a b h) =
    RelativeOnePairTransport.moving_square (sub rho W) (sub rho X) (sub rho B) (sub rho p)
      (sub rho a) (sub rho b) (sub rho h)).
  { unfold RelativeOnePairTransport.moving_square.
    change (sub (up_sub 2 rho) (term ?c)) with (term (sub_cel (up_sub 2 rho) c)).
    now rewrite post_unary_eq_comparison_substitution, pull_substitution, diagonal_substitution, !sub_wk_ambient. }
  rewrite moving_action.
  pose proof (relative_one_posted_reflexivity_fields_substitution rho W X B p a b h e0 r0) as pair.
  cbv zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second. now rewrite first, second.
Qed.
