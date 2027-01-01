(* Descend the comparison of two squares through the original projection.
   Transport the first posted pair along the prescribed cube, then compare
   it with the second posted pair over their common prescribed base. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalRetractionPasting
  EqualityPathTransport PostUnaryEqComparison PullbackFormation RelativeOnePairTransport
  RelativeTruncationComparisonStep RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Comparison.
Context (W X B p a b h k m n cube e0 r0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition image t := term (post_unary_eq_comparison W X D a b h k t d).
Local Definition A := eqq W D (thenm W X D a d) (thenm W X D b d)
  (DiagonalRetractionPasting.post W X D a b d h) (DiagonalRetractionPasting.post W X D a b d k).
Local Definition at_image t := relative_one_posted_square_fields W X B p a b h k t e0 r0.
Local Definition initial := at_image m.
Local Definition terminal := at_image n.
Local Definition transported :=
  relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0
    cube (fst initial) (snd initial).
Local Definition boundary := diagonal_compared_seeded_hom W X B p a b h k (image n) e0 r0.
Local Definition prescribed := diagonal_compared_seeded_base W X B p a b h k (image n) e0 r0.
Definition diagonal_compared_seeded_cube_hom :=
  relative_comparison_hom boundary (fst transported) (fst terminal).
Definition diagonal_compared_seeded_cube_base :=
  relative_comparison_base B p boundary prescribed (fst transported) (fst terminal)
    (snd transported) (snd terminal).

Theorem diagonal_compared_seeded_cube_fields_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma n (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma cube (eqT A (image m) (image n))) ->
  let center := DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a) in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_ty Gamma (ty_of diagonal_compared_seeded_cube_hom)) /\
  derivable Sigma (j_tm Gamma diagonal_compared_seeded_cube_base
    (ty_of (unary_post_result_hom B p diagonal_compared_seeded_cube_hom))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct center e0t r0t.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  assert (image_typed : forall t, derivable Sigma (j_tm Gamma t (eqq W X a b h k)) ->
    derivable Sigma (j_tm Gamma (image t) A)).
  { intros t typed.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k t d
      checked Wt Xt Dt dt at' bt ht kt typed) as posted.
    cbv zeta in posted. now rewrite post_unary_eq_comparison_type in posted. }
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k m e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as seed.
  fold (at_image m) in seed. fold initial in seed.
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k n e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt nt e0t r0t) as terminal_type.
  fold (at_image n) in terminal_type. fold terminal in terminal_type.
  assert (transported_type :
    let (e,r) := transported in
    derivable Sigma (j_tm Gamma e (ty_of boundary)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p boundary prescribed e))).
  { unfold transported. destruct initial as [e r]. destruct seed as [et rt].
    exact (relative_one_pair_transport_typed true W X B p a b h k (image m) (image n) e0 r0
      Sigma Gamma cube e r checked Wt Xt Bt pt at' bt ht kt (image_typed m mt) (image_typed n nt)
      ct e0t r0t et rt). }
  unfold diagonal_compared_seeded_cube_hom, diagonal_compared_seeded_cube_base.
  destruct transported as [e re], terminal as [f rf].
  destruct transported_type as [et ret], terminal_type as [ft rft].
  cbn [fst snd].
  change (derivable Sigma (j_tm Gamma f (ty_of boundary))) in ft.
  change (derivable Sigma (j_tm Gamma rf (diagonal_compared_over B p boundary prescribed f))) in rft.
  unfold diagonal_compared_over in ret, rft.
  apply (relative_comparison_fields_typed Sigma Gamma B p boundary prescribed e f re rf
    checked et ft ret rft).
  eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity].
Qed.
End Comparison.

Definition diagonal_compared_cube_hom W X B p a b h k m n cube :=
  let seed := carrier_fields_base W X B p a in
  diagonal_compared_seeded_cube_hom W X B p a b h k m n cube (fst seed) (snd seed).

Definition diagonal_compared_cube_base W X B p a b h k m n cube :=
  let seed := carrier_fields_base W X B p a in
  diagonal_compared_seeded_cube_base W X B p a b h k m n cube (fst seed) (snd seed).

Theorem diagonal_compared_cube_fields_typed W X B p a b h k m n cube Sigma Gamma :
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
  derivable Sigma (j_tm Gamma n (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma cube (eqT (A W X B p a b h k)
    (image W X B p a b h k m) (image W X B p a b h k n))) ->
  derivable Sigma (j_ty Gamma (ty_of (diagonal_compared_cube_hom W X B p a b h k m n cube))) /\
  derivable Sigma (j_tm Gamma (diagonal_compared_cube_base W X B p a b h k m n cube)
    (ty_of (unary_post_result_hom B p (diagonal_compared_cube_hom W X B p a b h k m n cube)))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed.
  unfold diagonal_compared_cube_hom, diagonal_compared_cube_base.
  destruct (carrier_fields_base W X B p a) as [e0 r0].
  destruct seed as [e0t r0t].
  exact (diagonal_compared_seeded_cube_fields_typed W X B p a b h k m n cube e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct e0t r0t).
Qed.
