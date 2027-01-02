(* Recenter the top comparison along the two map-observation computations. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalIdentitySquare PlanarPostcompositionTyping ConeSubstitution ContractionReflexivityTyping EqualityPointElimination
  PasteSubstitution Presupposition RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution TypedRenaming UnaryArrowTransport UnaryPostedTopCenter.
Import ListNotations.

Local Definition boundary_type U X B a p :=
  let r := thenm U X B a p in eqm U B (thenm U U B (id_ob U) r) r.

Local Definition boundary_unit U X B a p := unit_l U B (thenm U X B a p).

Local Lemma boundary_type_substitution rho U X B a p :
  sub_ty rho (boundary_type U X B a p) =
  boundary_type (sub rho U) (sub rho X) (sub rho B) (sub rho a) (sub rho p).
Proof. unfold boundary_type. cbv zeta. now rewrite subst_eqm,!subst_thenm,subst_identity. Qed.

Local Definition boundary_computation U X B a p beta :=
  eqT (boundary_type U X B a p) beta (boundary_unit U X B a p).

Local Definition change_boundary g W U X B q a b z p (first : bool) other beta :=
  posted_top_at_identity_type g W U X B q a b z p (if first then beta else other)
    (if first then other else beta).

Local Definition change_boundary_motive g W U X B q a b z p first other :=
  change_boundary g (wk 1 W) (wk 1 U) (wk 1 X) (wk 1 B)
    (wk 1 q) (wk 1 a) (wk 1 b) (wk 1 z) (wk 1 p) first (wk 1 other) (var 0).

Local Definition change_boundary_term g W U X B q a b z p (first : bool) other beta path seed :=
  let selected := if first then a else b in
  equality_point_transport false 1 (boundary_type U X B selected p)
    (boundary_unit U X B selected p) beta path
    (change_boundary_motive g W U X B q a b z p first other) seed.

Local Lemma change_boundary_instance g W U X B q a b z p first other beta :
  g <= 1 ->
  (change_boundary_motive g W U X B q a b z p first other)[^ [beta]] =
    change_boundary g W U X B q a b z p first other beta.
Proof.
  intro gap. unfold change_boundary_motive,change_boundary.
  rewrite posted_top_at_identity_type_substitution by exact gap.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  destruct first; cbn [sub tr_tm]; now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma change_boundary_term_typed Sigma Gamma g W U X B q a b z p (first : bool) other beta path seed :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let selected := if first then a else b in let fixed := if first then b else a in
  derivable Sigma (j_tm Gamma other (boundary_type U X B fixed p)) ->
  derivable Sigma (j_tm Gamma beta (boundary_type U X B selected p)) ->
  derivable Sigma (j_tm Gamma (boundary_unit U X B selected p) (boundary_type U X B selected p)) ->
  derivable Sigma (j_tm Gamma path (boundary_computation U X B selected p beta)) ->
  derivable Sigma (j_tm Gamma seed
    (change_boundary g W U X B q a b z p first other (boundary_unit U X B selected p))) ->
  derivable Sigma (j_tm Gamma (change_boundary_term g W U X B q a b z p first other beta path seed)
    (change_boundary g W U X B q a b z p first other beta)).
Proof.
  intros checked gap Wt Ut Xt Bt qt atype btype zt pt selected fixed ot bt ut ht st.
  set (A := boundary_type U X B selected p).
  fold A in bt,ut.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked bt)) as At.
  set (F := A :: Gamma).
  assert (frame : derivable Sigma (j_ctx F)) by (unfold F; now apply reflexivity_context_extend).
  Local Ltac lift_tm checked frame A h name :=
    pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame h) as name;
    cbn [length] in name.
  lift_tm checked frame A Wt W'.
  lift_tm checked frame A Ut U'.
  lift_tm checked frame A Xt X'.
  lift_tm checked frame A Bt B'.
  lift_tm checked frame A qt q'.
  lift_tm checked frame A atype a'.
  lift_tm checked frame A btype b'.
  lift_tm checked frame A zt z'.
  lift_tm checked frame A pt p'.
  lift_tm checked frame A ot o'.
  unfold wk_ty in o'. rewrite ren_ty_as_sub,boundary_type_substitution, <- !wk_as_sub in o'.
  pose proof (variable_derivable Sigma F 0 A frame eq_refl) as v'.
  change (derivable Sigma (j_tm F (var 0) (wk_ty 1 A))) in v'.
  unfold A,wk_ty in v'. rewrite ren_ty_as_sub,boundary_type_substitution, <- !wk_as_sub in v'.
  assert (motive : derivable Sigma (j_ty F (change_boundary_motive g W U X B q a b z p first other))).
  { unfold change_boundary_motive,change_boundary.
    unfold selected,fixed in o',v'.
    destruct first; cbn in o',v';
      apply posted_top_at_identity_formed; assumption. }
  unfold change_boundary_term. fold selected A.
  rewrite <- change_boundary_instance by exact gap.
  apply equality_point_transport_typed; try assumption.
  - eapply derive; [apply r_side|constructor]. unfold A,boundary_type,eqm,eqT.
    split; [discriminate|reflexivity].
  - eapply derive; [apply r_side|constructor].
    unfold change_boundary_motive,change_boundary,posted_top_at_identity_type,
      unary_posted_top_comparison_type,unary_arrow_eq,eqT,wk_ty. discriminate.
  - now rewrite change_boundary_instance.
Qed.

Definition unary_posted_top_center_transport g W U X B q a b z p beta_a beta_b path_a path_b seed :=
  let one := change_boundary_term g W U X B q a b z p true (boundary_unit U X B b p) beta_a path_a seed in
  change_boundary_term g W U X B q a b z p false beta_a beta_b path_b one.

Theorem unary_posted_top_center_transport_typed Sigma Gamma g W U X B q a b z p beta_a beta_b path_a path_b seed :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma beta_a (boundary_type U X B a p)) ->
  derivable Sigma (j_tm Gamma beta_b (boundary_type U X B b p)) ->
  derivable Sigma (j_tm Gamma path_a (boundary_computation U X B a p beta_a)) ->
  derivable Sigma (j_tm Gamma path_b (boundary_computation U X B b p beta_b)) ->
  derivable Sigma (j_tm Gamma seed (UnaryPostedTopCenter.posted_top_center_type g W U X B q a b z p)) ->
  derivable Sigma (j_tm Gamma
    (unary_posted_top_center_transport g W U X B q a b z p beta_a beta_b path_a path_b seed)
    (posted_top_at_identity_type g W U X B q a b z p beta_a beta_b)).
Proof.
  intros checked gap Wt Ut Xt Bt qt atype btype zt pt lat lbt pat pbt st.
  assert (ua : derivable Sigma (j_tm Gamma (boundary_unit U X B a p) (boundary_type U X B a p))).
  { apply DiagonalIdentitySquare.unit_l_typed; try assumption.
    apply PlanarPostcompositionTyping.planar_postcomposition_typed; try assumption. now constructor. }
  assert (ub : derivable Sigma (j_tm Gamma (boundary_unit U X B b p) (boundary_type U X B b p))).
  { apply DiagonalIdentitySquare.unit_l_typed; try assumption.
    apply PlanarPostcompositionTyping.planar_postcomposition_typed; try assumption. now constructor. }
  pose proof (change_boundary_term_typed Sigma Gamma g W U X B q a b z p true
    (boundary_unit U X B b p) beta_a path_a seed checked gap Wt Ut Xt Bt qt atype btype zt pt ub lat ua pat st) as first.
  exact (change_boundary_term_typed Sigma Gamma g W U X B q a b z p false beta_a beta_b path_b _
    checked gap Wt Ut Xt Bt qt atype btype zt pt lat lbt ub pbt first).
Qed.
