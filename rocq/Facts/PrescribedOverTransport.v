(* Compare dependent transport of an over field to the action on its
   posted first field. This applies at any depth of the two towers. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivity ContractionReflexivityTyping
  EqualityActionComputation EqualityCongruenceTyping EqualityDifferenceReadback EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation Presupposition
  RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation SignatureContextSubstitution
  SourceSubstitution SquareResultCongruence SubstitutionContractions TypedRenaming.
Import ListNotations.

Section Action.
Context (g : nat) (A0 B0 : ty) (a a' b b' F x z r : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition image y := F[! [y]].
Local Definition family := cell Eq g (wk_ty 1 B) F (wk 1 z).
Local Definition fibre y := cell Eq g B (image y) z.
Local Definition moved y h := equality_point_transport false g A x y h family r.
Local Definition posted y h := square_result_congruence g A B F y x h.
Local Definition target y h := target_transport g B (image y) (image x) z (posted y h) r.
Definition prescribed_over_transport_type y h := eqT (fibre y) (moved y h) (target y h).

Local Lemma family_at y : family[^ [y]] = fibre y.
Proof.
  unfold family, fibre, image.
  change (cell Eq g ((wk_ty 1 B)[^ [y]]) (F[! [y]]) ((wk 1 z)[! [y]]) =
    cell Eq g B (F[! [y]]) z).
  now rewrite EqualityPointElimination.substitute_at_one_weakening,
    (SourceSubstitution.subst_args_cancel_wk [y]).
Qed.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis At : derivable Sigma (j_ty Gamma A).
Hypothesis Bt : derivable Sigma (j_ty Gamma B).
Hypothesis xt : derivable Sigma (j_tm Gamma x A).
Hypothesis zt : derivable Sigma (j_tm Gamma z B).
Hypothesis Ft : derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)).
Hypothesis rt : derivable Sigma (j_tm Gamma r (fibre x)).

Local Lemma A_gap : derivable Sigma (j_side (s_gap Eq g A)).
Proof. eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. Qed.
Local Lemma B_gap : derivable Sigma (j_side (s_gap Eq g B)).
Proof. eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. Qed.
Local Lemma B_shape u v : eqT B u v = cell Eq g B u v.
Proof. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt). Qed.

Local Lemma family_formed : derivable Sigma (j_ty (A :: Gamma) family).
Proof.
  pose proof (reflexivity_context_extend _ _ _ At) as frame.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame zt) as z'.
  assert (Bt' : derivable Sigma (j_ty (A :: Gamma) (wk_ty 1 B))).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked Ft)). }
  unfold family. apply reflexivity_cell_formation; try assumption.
  unfold wk_ty. apply rename_gap. exact (derivable_side_holds _ _ B_gap).
Qed.

Local Lemma moved_typed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A y x)) ->
  derivable Sigma (j_tm Gamma (moved y h) (fibre y)).
Proof.
  intros yt ht.
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 family))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (seed : derivable Sigma (j_tm Gamma r (family[^ [x]]))) by now rewrite family_at.
  pose proof (equality_point_transport_typed Sigma Gamma false g A x y h family r
    checked At xt A_gap family_formed cells seed yt ht) as result.
  now rewrite family_at in result.
Qed.

Local Lemma posted_typed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A y x)) ->
  derivable Sigma (j_tm Gamma (posted y h) (cell Eq g B (image y) (image x))).
Proof.
  intros yt ht. rewrite <- B_shape.
  exact (constant_result_congruence_typed Sigma Gamma g A B F y x h checked At Bt A_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Ft yt xt ht).
Qed.

Local Lemma target_typed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A y x)) ->
  derivable Sigma (j_tm Gamma (target y h) (fibre y)).
Proof.
  intros yt ht.
  exact (target_transport_typed Sigma Gamma g B _ _ z (posted y h) r checked Bt B_gap
    (constant_body_instance _ _ _ _ _ _ checked Ft yt)
    (constant_body_instance _ _ _ _ _ _ checked Ft xt) zt (posted_typed y h yt ht) rt).
Qed.

Lemma prescribed_over_transport_type_formed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq g A y x)) ->
  derivable Sigma (j_ty Gamma (prescribed_over_transport_type y h)).
Proof.
  intros yt ht.
  pose proof (moved_typed y h yt ht) as moved_type.
  unfold prescribed_over_transport_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked moved_type)).
  - exact moved_type.
  - exact (target_typed y h yt ht).
Qed.
End Typing.

Local Definition identity := refl (inverse_hom g A) x.
Local Definition posted_identity := reflT B (image x).
Local Definition center_moved := equality_point_transport_beta false g A x family r.
Local Definition center_posted := constant_result_congruence_beta g A B F x.
Local Definition center_path := target_transport_path_change g B (image x) (image x) z r
  (posted x identity) posted_identity center_posted.
Local Definition center_after := target_transport_reflexivity g B (image x) z r.
Local Definition center_target := equality_path_rebase true g (fibre x)
  (target x identity) (target_transport g B (image x) (image x) z posted_identity r) r center_path center_after.
Local Definition center := equality_path_rebase false g (fibre x)
  (moved x identity) r (target x identity) center_moved center_target.
End Action.

Local Lemma prescribed_over_transport_type_substitution rho g A0 B0 a a' b b' F x z r y h :
  sub_ty rho (prescribed_over_transport_type g A0 B0 a a' b b' F x z r y h) =
  prescribed_over_transport_type g (sub_ty rho A0) (sub_ty rho B0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b') (sub (up_sub 1 rho) F)
    (sub rho x) (sub rho z) (sub rho r) (sub rho y) (sub rho h).
Proof.
  unfold prescribed_over_transport_type, moved, target, posted, image, fibre, family.
  rewrite subst_eqT, target_transport_substitution, constant_result_congruence_substitution,
    equality_point_transport_substitution.
  rewrite !subst_instantiated_source. cbn [length sub_args map].
  assert (family_action : sub_ty (up_sub 1 rho) (cell Eq g (wk_ty 1 (B g B0 b b')) F (wk 1 z)) =
    cell Eq g (sub_ty (up_sub 1 rho) (wk_ty 1 (B g B0 b b'))) (sub (up_sub 1 rho) F)
      (sub (up_sub 1 rho) (wk 1 z))) by reflexivity.
  rewrite family_action, subst_wk_ty, sub_wk_ambient.
  assert (fibre_action : sub_ty rho (cell Eq g (B g B0 b b') (F[! [y]]) z) =
    cell Eq g (sub_ty rho (B g B0 b b')) (sub rho (F[! [y]])) (sub rho z)) by reflexivity.
  unfold image. rewrite fibre_action, subst_instantiated_source. reflexivity.
Qed.

Section Lift.
Context (g : nat) (A0 B0 : ty) (a a' b b' F x z r : tm).
Local Definition Ax := A g A0 a a'.
Local Definition Bz := B g B0 b b'.
Local Definition E := [eq_point_type false g Ax x;Ax].
Local Definition shift i := var (2+i).
Local Definition F2 := sub (up_sub 1 shift) F.
Local Definition motive := prescribed_over_transport_type g
  (wk_ty 2 A0) (wk_ty 2 B0) (wk 2 a) (wk 2 a') (wk 2 b) (wk 2 b')
  F2 (wk 2 x) (wk 2 z) (wk 2 r) (var 1) (var 0).
Definition prescribed_over_transport_agrees y h :=
  con (ordinary_motive (ePt false g Ax x)) motive (center g A0 B0 a a' b b' F x z r) [h;y].

Local Lemma motive_at y h :
  motive[^ [h;y]] = prescribed_over_transport_type g A0 B0 a a' b b' F x z r y h.
Proof.
  unfold motive, F2.
  rewrite prescribed_over_transport_type_substitution, !(SourceSubstitution.subst_args_cancel_wk [h;y]).
  assert (drop : forall T, (wk_ty 2 T)[^ [h;y]] = T).
  { intro T. exact (EqualityCongruenceTyping.cancel_type_weakening T [h;y]). }
  rewrite !drop.
  assert (body_drop : sub (up_sub 1 (at_ [h;y])) (sub (up_sub 1 shift) F) = F).
  { transitivity (sub (up_sub 1 var) F).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [h;y] (var i)).
    - apply sub_tm_identity, up_sub_identity. intros i; reflexivity. }
  now rewrite body_drop.
Qed.

Section Typed.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis At : derivable Sigma (j_ty Gamma Ax).
Hypothesis Bt : derivable Sigma (j_ty Gamma Bz).
Hypothesis xt : derivable Sigma (j_tm Gamma x Ax).
Hypothesis zt : derivable Sigma (j_tm Gamma z Bz).
Hypothesis Ft : derivable Sigma (j_tm (Ax :: Gamma) F (wk_ty 1 Bz)).
Hypothesis rt : derivable Sigma (j_tm Gamma r (fibre g B0 b b' F z x)).

Local Lemma center_typed :
  derivable Sigma (j_tm Gamma (center g A0 B0 a a' b b' F x z r)
    (prescribed_over_transport_type g A0 B0 a a' b b' F x z r x (identity g A0 a a' x))).
Proof.
  pose proof (A_gap g A0 a a' Sigma) as gap_A.
  pose proof (B_gap g B0 b b' Sigma) as gap_B.
  assert (idt : derivable Sigma (j_tm Gamma (identity g A0 a a' x) (cell Eq g Ax x x))).
  { unfold identity.
    apply (ContractionReflexivity.refl_at_typed Sigma Gamma g Ax x x).
    apply reflexivity_cell_formation; try assumption.
    exact (derivable_side_holds _ _ gap_A). }
  pose proof (constant_body_instance _ _ _ _ _ _ checked Ft xt) as image_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as r_type.
  assert (gap_r : derivable Sigma (j_side (s_gap Eq g (fibre g B0 b b' F z x)))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 (family g B0 b b' F z)))))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (seed : derivable Sigma (j_tm Gamma r ((family g B0 b b' F z)[^ [x]]))).
  { now rewrite family_at. }
  pose proof (equality_point_transport_beta_typed Sigma Gamma false g Ax x (family g B0 b b' F z) r
    checked At xt gap_A (family_formed g A0 B0 a a' b b' F z Sigma Gamma checked At zt Ft) cells seed) as raw_beta.
  rewrite family_at in raw_beta.
  pose proof (posted_typed g A0 B0 a a' b b' F x Sigma Gamma checked At Bt xt Ft x
    (identity g A0 a a' x) xt idt) as path_t.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ path_t) as post_beta.
  assert (posted_id_t : derivable Sigma (j_tm Gamma (reflT Bz (image F x))
    (cell Eq g Bz (image F x) (image F x)))).
  { pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ Bt image_t) as native.
    rewrite (B_shape g B0 b b' Sigma Gamma Bt) in native. exact native. }
  unfold posted in post_beta.
  rewrite (B_shape g B0 b b' Sigma Gamma Bt) in post_beta.
  pose proof (target_transport_path_change_typed g Bz (image F x) (image F x) z r
    Sigma Gamma _ _ _ checked Bt gap_B image_t image_t zt rt path_t posted_id_t post_beta) as path_change.
  pose proof (target_transport_reflexivity_typed g Bz (image F x) z r Sigma Gamma
    checked Bt gap_B image_t zt rt) as after_t.
  assert (same_identity : EqualityTargetTransportLaws.idu g Bz (image F x) = reflT Bz (image F x)).
  { unfold EqualityTargetTransportLaws.idu, reflT, last_gap, inverse_hom, Bz, B.
    destruct (faces (view (cell Eq g B0 b b'))) eqn:positive; [|reflexivity].
    cbn [view faces] in positive. destruct (faces (view B0)); discriminate. }
  rewrite same_identity in after_t.
  pose proof (target_typed g A0 B0 a a' b b' F x z r Sigma Gamma checked At Bt xt zt Ft rt x
    (identity g A0 a a' x) xt idt) as target_t.
  pose proof (target_transport_typed Sigma Gamma g Bz (image F x) (image F x) z
    (reflT Bz (image F x)) r checked Bt gap_B image_t image_t zt posted_id_t rt) as mid_t.
  pose proof (moved_typed g A0 B0 a a' b b' F x z r Sigma Gamma checked At xt zt Ft rt x
    (identity g A0 a a' x) xt idt) as source_t.
  assert (shape : forall s t, eqT (fibre g B0 b b' F z x) s t = cell Eq g (fibre g B0 b b' F z x) s t).
  { intros s t. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ r_type). }
  rewrite shape in raw_beta, path_change, after_t.
  fold (target g A0 B0 a a' b b' F x z r x (identity g A0 a a' x)) in path_change.
  pose proof (equality_path_rebase_typed Sigma Gamma true g (fibre g B0 b b' F z x)
    _ _ _ _ _ checked r_type gap_r target_t mid_t rt path_change after_t) as target_beta.
  unfold center, prescribed_over_transport_type.
  rewrite shape. exact (equality_path_rebase_typed Sigma Gamma false g (fibre g B0 b b' F z x)
    _ _ _ _ _ checked r_type gap_r source_t rt target_t raw_beta target_beta).
Qed.

Theorem prescribed_over_transport_agrees_typed y h :
  derivable Sigma (j_tm Gamma y Ax) ->
  derivable Sigma (j_tm Gamma h (cell Eq g Ax y x)) ->
  derivable Sigma (j_tm Gamma (prescribed_over_transport_agrees y h)
    (prescribed_over_transport_type g A0 B0 a a' b b' F x z r y h)).
Proof.
  intros yt ht.
  pose proof (A_gap g A0 a a' Sigma) as gap_A.
  destruct (equality_point_argument_action Sigma Gamma false g Ax x y h checked At xt gap_A yt ht)
    as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame xt) as x'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame zt) as z'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame rt) as r'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 Ax frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type false g Ax x) frame eq_refl) as h'.
  pose proof (derivable_renaming_aligned Sigma checked _ Ft Gamma (E ++ Gamma) [Ax] (Nat.add 2) eq_refl
    (typed_renaming_weaken Sigma Gamma E frame)) as F'.
  assert (prefix : ren_prefix (Nat.add 2) [Ax] = [wk_ty 2 Ax]).
  { change ([sub_ty (up_sub 0 shift) Ax] = [wk_ty 2 Ax]). f_equal.
    unfold wk_ty. rewrite ren_ty_as_sub. now apply sub_ty_ext, SignatureContextSubstitution.up_sub_zero. }
  rewrite prefix in F'.
  change (derivable Sigma (j_tm (wk_ty 2 Ax :: E ++ Gamma)
    (ren (up_ren 1 (Nat.add 2)) F) (ren_ty (up_ren 1 (Nat.add 2)) (wk_ty 1 Bz)))) in F'.
  rewrite ren_tm_as_sub, ren_ty_as_sub,
    <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub 1 (Nat.add 2))),
    <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 2))), subst_wk_ty in F'.
  fold shift in F'.
  assert (shape : forall C t u, wk_ty 2 (cell Eq g C t u) = cell Eq g (wk_ty 2 C) (wk 2 t) (wk 2 u)).
  { intros C t u. unfold wk_ty. rewrite !ren_ty_as_sub.
    change (cell Eq g (sub_ty shift C) (sub shift t) (sub shift u) =
      cell Eq g (sub_ty shift C) (wk 2 t) (wk 2 u)).
    unfold shift. now rewrite <- !wk_as_sub. }
  cbn [E length] in x', z', r'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 Ax)) (var 1) (wk 1 (wk 1 x))))) in h'.
  rewrite wk_ty_plus, wk_add in h'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 2 Ax) (var 1) (wk 2 x)))) in h'.
  unfold fibre, image in r'.
  rewrite shape in r'. rewrite (wk_as_sub 2 (F[! [x]])), subst_instantiated_source in r'.
  cbn [length sub_args map] in r'.
  rewrite <- wk_as_sub in r'.
  fold shift F2 in F', r'.
  assert (A_shape : wk_ty 2 Ax = A g (wk_ty 2 A0) (wk 2 a) (wk 2 a')) by apply shape.
  assert (B_shape : wk_ty 2 Bz = B g (wk_ty 2 B0) (wk 2 b) (wk 2 b')) by apply shape.
  replace (sub_ty shift Bz) with (wk_ty 2 Bz) in F' by
    (unfold shift, wk_ty; now rewrite ren_ty_as_sub).
  rewrite A_shape in F', x', y', h'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 r)
    (cell Eq g (wk_ty 2 Bz) (F2[! [wk 2 x]]) (wk 2 z)))) in r'.
  rewrite B_shape in F', z', r'.
  assert (At' : derivable Sigma (j_ty (E ++ Gamma) (A g (wk_ty 2 A0) (wk 2 a) (wk 2 a'))))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked x')).
  assert (Bt' : derivable Sigma (j_ty (E ++ Gamma) (B g (wk_ty 2 B0) (wk 2 b) (wk 2 b'))))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked z')).
  pose proof (prescribed_over_transport_type_formed g (wk_ty 2 A0) (wk_ty 2 B0)
    (wk 2 a) (wk 2 a') (wk 2 b) (wk 2 b') F2 (wk 2 x) (wk 2 z) (wk 2 r)
    Sigma (E ++ Gamma) checked At' Bt' x' z' F' r' (var 1) (var 0) y' h') as motive_type.
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (seed : derivable Sigma (j_tm Gamma (center g A0 B0 a a' b b' F x z r)
    (motive[^ eq_point_data g Ax x]))).
  { unfold eq_point_data. rewrite motive_at. exact center_typed. }
  unfold prescribed_over_transport_agrees. rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma false g Ax x y h motive _
    At xt gap_A motive_type guard seed yt ht).
Qed.
End Typed.
End Lift.
