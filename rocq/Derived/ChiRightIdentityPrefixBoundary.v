(* Read the prefix endpoint of the identity-precomposed cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  CanonicalCylinderPostcomposition EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightIdentityJoin
  ChiRightIdentityGeometry ChiRightIdentityPrefixBoundarySyntax ChiRightIdentityTransportAction ChiRightIdentityPrefixFaces ChiRightPrefixTransportTyping ChiRightPrefixPathAdvance ChiRightTotalEquationExplicit ChiRightUnrestriction LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Module Prefix := ChiRightIdentityPrefixBoundarySyntax.

From CaTTExp.Derived Require Import ChiRightIdentityPrefixFormation.

Local Lemma prefix_boundary_template_formed variance side :
  derivable [] (j_ty (tel_ctx (Prefix.parameters variance side)) (Prefix.template variance side)).
Proof.
  set (D := tel_ctx (Prefix.parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : Prefix.template variance side =
    identity_prefix_boundary_type variance side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply prefix_boundary_formed.
  1: constructor.
  all: apply (run_sound [] 60 D _ formed); destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma prefix_boundary_instantiation variance side W V T E X t h u u' ell p :
  (Prefix.template variance side)[^[p;ell;u';u;h;t;X;E;T;V;W]] =
    identity_prefix_boundary_type variance side W V T E X t h u u' ell p.
Proof.
  destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Theorem identity_prefix_boundary_typed Sigma Gamma variance side W V T E X t h u u' ell p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma (identity_prefix_boundary variance side W V T E X t h u u' ell p)
    (identity_prefix_boundary_type variance side W V T E X t h u u' ell p)).
Proof.
  intros W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type.
  set (args := [p;ell;u';u;h;t;X;E;T;V;W]).
  rewrite <- (prefix_boundary_instantiation variance side W V T E X t h u u' ell p).
  unfold identity_prefix_boundary. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (prefix_boundary_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply Prefix.template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, Prefix.parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
