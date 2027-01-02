(* Substitution for the arrow evaluation frame of an induced canonical path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderArrowPath CanonicalCylinderArrowPathEndpoint
  CanonicalCylinderArrowReadout CanonicalCylinderArrowReadoutPoint ConeSubstitution CylinderEndpointConjugationCancellation
  CylinderEndpointProjection CylinderEndpointSpanComputation CylinderEquationEvaluation CylinderEvaluationRebase
  DirectedPullbackCylinder EqualityActionComputation ScopeReflection SourceSubstitution UnaryCanonicalCylinder.
Import ListNotations.

Local Lemma endpoint_sub rho s W X a b z w h which :
  sub rho (canonical_cylinder_arrow_path_endpoint s W X a b z which w h) =
  canonical_cylinder_arrow_path_endpoint s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) which (sub rho w) (sub rho h).
Proof.
  unfold canonical_cylinder_arrow_path_endpoint.
  rewrite SourceSubstitution.subst_scoped_macro.
  - reflexivity.
  - apply check_tm_scope_sound. destruct s, which; vm_compute; reflexivity.
Qed.

Local Lemma path_sub rho s W X a b z w h :
  sub rho (canonical_cylinder_arrow_path s W X a b z w h) =
  canonical_cylinder_arrow_path s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) (sub rho w) (sub rho h).
Proof.
  unfold canonical_cylinder_arrow_path.
  rewrite constant_result_congruence_substitution.
  unfold CanonicalCylinderArrowPath.body.
  rewrite CanonicalCylinderArrowPathEndpoint.part_sub, !sub_wk_ambient.
  destruct s; reflexivity.
Qed.

Local Lemma move_sub rho s W X m a b l r :
  sub rho (unary_cylinder_move s W X m a b l r) =
  unary_cylinder_move s (sub rho W) (sub rho X) (sub rho m) (sub rho a) (sub rho b) (sub rho l) (sub rho r).
Proof. destruct s; reflexivity. Qed.

Lemma canonical_cylinder_arrow_readout_value_substitution rho s W X a b z w h :
  sub_ty rho (canonical_cylinder_arrow_readout_value_type s W X a b z w h) =
  canonical_cylinder_arrow_readout_value_type s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) (sub rho w) (sub rho h).
Proof.
  unfold canonical_cylinder_arrow_readout_value_type, canonical_cylinder_arrow_readout_type,
    canonical_cylinder_arrow_readout_value.
  rewrite !subst_eqT.
  assert (chain_sub : forall x y u l r,
    sub rho (DirectedArrowEquality.directed_arrow_equality_chain Cocart s W X a b x y u l r) =
    DirectedArrowEquality.directed_arrow_equality_chain Cocart s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
      (sub rho x) (sub rho y) (sub rho u) (sub rho l) (sub rho r)) by (destruct s; reflexivity).
  rewrite chain_sub, !move_sub.
  unfold canonical_cylinder_arrow_readout, CanonicalCylinderArrowReadout.adjust,
    CanonicalCylinderArrowReadout.directed, CanonicalCylinderArrowReadout.path, CanonicalCylinderArrowReadout.act,
    CanonicalCylinderArrowReadout.endpoint, CanonicalCylinderArrowReadout.witness, CanonicalCylinderArrowReadout.coord,
    CanonicalCylinderArrowReadout.obs, CanonicalCylinderArrowReadout.beta, CanonicalCylinderArrowReadout.cave.
  assert (rebase_sub : forall A B C D z0 w0 u l r L R p q left right el er,
    sub rho (cylinder_evaluation_rebase s W X A B C D a b z0 w0 u l r L R p q left right el er) =
    cylinder_evaluation_rebase s (sub rho W) (sub rho X) (sub rho A) (sub rho B) (sub rho C) (sub rho D)
      (sub rho a) (sub rho b) (sub rho z0) (sub rho w0) (sub rho u) (sub rho l) (sub rho r)
      (sub rho L) (sub rho R) (sub rho p) (sub rho q) (sub rho left) (sub rho right) (sub rho el) (sub rho er))
    by (destruct s; reflexivity).
  assert (cancel_sub : forall A B C p l r q,
    sub rho (cylinder_endpoint_conjugation_cancellation W X A B C p l r q) =
    cylinder_endpoint_conjugation_cancellation (sub rho W) (sub rho X) (sub rho A) (sub rho B) (sub rho C)
      (sub rho p) (sub rho l) (sub rho r) (sub rho q)) by reflexivity.
  assert (eval_sub : forall m n p,
    sub rho (cylinder_equation_evaluation s W I_ X m n p (Iend false) (Iend true) Iarr) =
    cylinder_equation_evaluation s (sub rho W) I_ (sub rho X) (sub rho m) (sub rho n) (sub rho p)
      (Iend false) (Iend true) Iarr) by reflexivity.
  rewrite rebase_sub, !cancel_sub, eval_sub, !endpoint_sub, !CylinderEndpointSpanComputation.equation_substitution,
    !path_sub.
  destruct s; reflexivity.
Qed.
