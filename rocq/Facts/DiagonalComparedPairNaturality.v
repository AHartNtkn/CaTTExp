(* Apply the open level-one reflection to both fields after their exact
   transport along a comparison of diagonal squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairEvaluation DependentPointPair DependentPointPairNaturality
  DiagonalComparedCubes DiagonalComparedFields DiagonalComparedPairFirstAction DiagonalCubeProjectedComparison DiagonalComparedPairOpen EqualityPathTransport EqualityPointElimination
  PointMotiveNaturality Presupposition RelativeOnePairSubstitution RelativeOnePairTransport RelativeZeroFieldTransport
  RelativeZeroOverTransport RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution
  TypedRenaming UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Natural.
Context (W X B p a b h k e0 r0 x e r eta : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition A0 := DiagonalCubeProjectedComparison.image_hom W X B p a b.
Local Definition ih := DiagonalCubeProjectedComparison.ih W X B p a b h.
Local Definition ik := DiagonalCubeProjectedComparison.ik W X B p a b k.
Local Definition C := diagonal_compared_pair_open_first W X B p a b h k e0 r0.
Local Definition R := diagonal_compared_pair_open_over W X B p a b h k e0 r0.
Local Definition V := diagonal_compared_pair_output_at_point W X B p a b h k.
Local Definition M := diagonal_compared_pair_native_body W X B p a b h k.
Local Definition center := RelativeOnePairTransport.open_center W X B p a.
Local Definition E := [eq_point_type true 1 A x;A].
Local Definition pair y q := relative_one_pair_transport true W X B p a b h k x y e0 r0 q e r.
Local Definition open_pair :=
  relative_one_pair_transport true (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 x) (var 1)
    (wk 2 e0) (wk 2 r0) (var 0) (wk 2 e) (wk 2 r).
Local Definition eo := fst open_pair.
Local Definition ro := snd open_pair.
Local Definition shift i := var (1+i).
Local Definition eta_E := (sub (up_sub 2 shift) eta)[! [ro;eo]].
Local Definition eta_x := eta[! [r;e;x]].
Local Definition at_pair y q := eta[! [snd (pair y q);fst (pair y q);y]].

Lemma diagonal_compared_pair_naturality_eta_instance y q :
  eta_E[! [q;y]] = at_pair y q.
Proof.
  unfold eta_E, at_pair. rewrite subst_instantiated_source. cbn [sub_args map length].
  assert (drop : sub (up_sub 2 (at_ [q;y])) (sub (up_sub 2 shift) eta) = dependent_pair_at_point eta y).
  { unfold dependent_pair_at_point, shift. apply sub_tm_comp, up_sub_comp. intros [|i]; reflexivity. }
  rewrite drop. unfold eo, ro.
  pose proof (relative_one_pair_transport_substitution (at_ [q;y]) true
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
    (wk 2 x) (var 1) (wk 2 e0) (wk 2 r0) (var 0) (wk 2 e) (wk 2 r)) as at_transport.
  fold open_pair in at_transport.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [q;y]) in at_transport.
  change ((sub (at_ [q;y]) (fst open_pair), sub (at_ [q;y]) (snd open_pair)) = pair y q) in at_transport.
  pose proof (f_equal fst at_transport) as left.
  pose proof (f_equal snd at_transport) as right.
  cbn [fst snd] in left, right.
  now rewrite left, right, dependent_pair_at_point_term.
Qed.

Local Lemma pair_shape y q :
  pair y q = dependent_point_pair 1 A C R x e r y q.
Proof.
  unfold pair, dependent_point_pair, DependentPointPair.lifted_C, DependentPointPair.lifted_R, C, R.
  rewrite diagonal_compared_pair_open_first_lift, diagonal_compared_pair_open_over_lift.
  reflexivity.
Qed.

Local Lemma over_shift_at c :
  (sub_ty (up_sub 1 shift) R)[^ [c]] = diagonal_compared_over (wk 2 B) (wk 2 p)
    (RelativeOnePairTransport.M W X B p a b h k e0 r0)
    (RelativeOnePairTransport.P W X B p a b h k e0 r0) c.
Proof.
  unfold R. change (sub_ty (up_sub 1 (DiagonalComparedPairOpen.shift 1)) (diagonal_compared_pair_open_over W X B p a b h k e0 r0))
    with (sub_ty (up_sub 1 shift) (diagonal_compared_pair_open_over W X B p a b h k e0 r0)).
  rewrite diagonal_compared_pair_open_over_lift. unfold RelativeOnePairTransport.R.
  rewrite diagonal_compared_over_substitution by discriminate.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [c]).
  rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ var)
    by (intro i; exact (SourceSubstitution.subst_args_cancel_wk [c] (var i))).
  unfold RelativeOnePairTransport.M, RelativeOnePairTransport.P.
  rewrite diagonal_compared_seeded_hom_substitution, !sub_tm_identity by (intro i; reflexivity).
  reflexivity.
Qed.

Local Lemma point_first_shape t :
  C[^ [t]] = cell Eq 1 (DiagonalComparedPairFirstAction.C W X B p a b k)
    (DiagonalComparedFields.e W X B p a b h k t e0 r0) (DiagonalComparedFields.f W X B p a b k e0 r0).
Proof.
  unfold C. rewrite diagonal_compared_pair_first_at.
  unfold diagonal_compared_seeded_hom. rewrite ReflexivityTemplate.reflexivity_type_add_face. reflexivity.
Qed.

Local Lemma point_over_shape t c :
  (dependent_pair_over_at_point R t)[^ [c]] =
  cell Eq 1 (ty_of (unary_post_result_hom B p (diagonal_compared_seeded_hom W X B p a b h k t e0 r0)))
    (term (postc (Cel (diagonal_compared_seeded_hom W X B p a b h k t e0 r0) c) B p))
    (diagonal_compared_seeded_base W X B p a b h k t e0 r0).
Proof.
  rewrite dependent_pair_over_at_point_type. unfold R.
  rewrite diagonal_compared_pair_over_at. reflexivity.
Qed.

Theorem diagonal_compared_pair_naturality_inhabited Sigma Gamma y q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma q (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 V)) ->
  exists path, derivable Sigma (j_tm Gamma path (point_motive_naturality_type 1 A0 ih ik M x eta_x eta_E y q)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt e0t r0t xt et rt yt qt eta_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  destruct (diagonal_compared_pair_open_formed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as [Ct Rt].
  pose proof (diagonal_compared_pair_native_body_typed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as Mt.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma true 1 A x y q checked At xt gap yt qt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  destruct (DiagonalComparedPairOpen.shifted_parameters W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt e0t r0t E 2 eq_refl frame)
    as (W' & X' & B' & p' & a'0 & b' & h' & k' & e0' & r0').
  pose proof (fun t U typed => weaken_typed_term_aligned Sigma Gamma E t U checked frame typed) as weak.
  pose proof (weak _ _ xt) as x'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 A x) frame eq_refl) as q'.
  cbn [E length] in x'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 x)) (var 1)))) in q'.
  rewrite wk_ty_plus, wk_add in q'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0) (cell Eq 1 (wk_ty 2 A) (wk 2 x) (var 1)))) in q'.
  unfold A in x',y',q'. rewrite !DiagonalComparedPairOpen.shifted_A in x',y',q'.
  pose proof et as et_raw. pose proof rt as rt_raw.
  unfold C in et. rewrite diagonal_compared_pair_first_at in et.
  unfold R in rt. rewrite diagonal_compared_pair_over_at in rt.
  pose proof (weak _ _ et) as e'. pose proof (weak _ _ rt) as r'.
  cbn [E length] in e',r'.
  unfold wk_ty in e',r'. rewrite !ren_ty_as_sub in e',r'.
  rewrite <- ty_of_substitution, diagonal_compared_seeded_hom_substitution, <- !wk_as_sub in e'.
  rewrite diagonal_compared_over_substitution in r' by discriminate.
  rewrite diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution, <- !wk_as_sub in r'.
  pose proof (relative_one_pair_transport_typed true (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 x) (var 1) (wk 2 e0) (wk 2 r0)
    Sigma (E ++ Gamma) (var 0) (wk 2 e) (wk 2 r)
    checked W' X' B' p' a'0 b' h' k' x' y' q' e0' r0' e' r') as transported.
  fold open_pair in transported.
  assert (open_e : derivable Sigma (j_tm (E ++ Gamma) eo (wk_ty 1 C))).
  { unfold C, eo. rewrite diagonal_compared_pair_open_first_lift.
    destruct open_pair. exact (Logic.proj1 transported). }
  assert (open_r : derivable Sigma (j_tm (E ++ Gamma) ro ((sub_ty (up_sub 1 shift) R)[^ [eo]]))).
  { rewrite over_shift_at. unfold eo,ro. destruct open_pair. exact (Logic.proj2 transported). }
  assert (eo_at : forall t v, eo[! [v;t]] = fst (dependent_point_pair 1 A C R x e r t v)).
  { intros t v. rewrite <- pair_shape. unfold eo.
    pose proof (relative_one_pair_transport_substitution (at_ [v;t]) true
      (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
      (wk 2 x) (var 1) (wk 2 e0) (wk 2 r0) (var 0) (wk 2 e) (wk 2 r)) as moved.
    apply (f_equal fst) in moved. cbn [fst] in moved.
    rewrite !(SourceSubstitution.subst_args_cancel_wk [v;t]) in moved. exact moved. }
  assert (ro_at : forall t v, ro[! [v;t]] = snd (dependent_point_pair 1 A C R x e r t v)).
  { intros t v. rewrite <- pair_shape. unfold ro.
    pose proof (relative_one_pair_transport_substitution (at_ [v;t]) true
      (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
      (wk 2 x) (var 1) (wk 2 e0) (wk 2 r0) (var 0) (wk 2 e) (wk 2 r)) as moved.
    apply (f_equal snd) in moved. cbn [snd] in moved.
    rewrite !(SourceSubstitution.subst_args_cancel_wk [v;t]) in moved. exact moved. }
  assert (Cgap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [x]])))).
  { rewrite point_first_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (Rgap : forall t, derivable Sigma (j_side (s_gap Eq 1 ((dependent_pair_over_at_point R x)[^ [t]])))).
  { intro t. rewrite point_over_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (Cshape : forall u v, eqT (C[^ [x]]) u v = cell Eq 1 (C[^ [x]]) u v).
  { intros. rewrite point_first_shape. reflexivity. }
  assert (Rshape : forall t u v, eqT ((dependent_pair_over_at_point R x)[^ [t]]) u v =
    cell Eq 1 ((dependent_pair_over_at_point R x)[^ [t]]) u v).
  { intros. rewrite point_over_shape. reflexivity. }
  exact (dependent_point_pair_naturality_inhabited 1 A0 C R ih ik M x e r eta eo ro Sigma Gamma y q
    checked At Ct Rt Mt eta_t xt et_raw rt_raw yt qt open_e open_r eo_at ro_at gap Cgap
    ltac:(unfold C, diagonal_compared_pair_open_first, DiagonalComparedPairOpen.H,
      diagonal_compared_seeded_hom; rewrite ReflexivityTemplate.reflexivity_type_add_face; discriminate)
    ltac:(unfold R, diagonal_compared_pair_open_over, diagonal_compared_over, eqT; discriminate)
    (Rgap _) (Rgap _) Cshape (Rshape _) (Rshape _)
    ltac:(intros t tt; rewrite point_over_shape in tt |- *; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t
      (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) tt))).
Qed.
End Natural.
