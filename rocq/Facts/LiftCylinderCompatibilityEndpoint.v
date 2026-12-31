(* Endpoint readout of the compatibility used by a pulled-back lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderAgreement CanonicalCylinderContractionEndpoints CanonicalCylinderEndpointCancellation
  CanonicalCylinderEndpointNormalization CanonicalCylinderPostcomposition CylinderEndpointProjection
  CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition CylinderPostcomposition
  DirectedPullbackCylinder PullbackLiftCylinderAgreement PullbackLiftCylinderLegs UnaryArrowTransport.
Import ListNotations.

Section Compatibility.
Context (variance : sign) (side : side) (W E S X a b A B z w p t l r h : tm) (which : bool).

Local Definition m := PullbackLiftCylinderLegs.leg_part variance side W E a b z 0.
Local Definition n := PullbackLiftCylinderLegs.leg_part variance side W S A B w 0.
Local Definition endpoint_row := if which then 2 else 1.
Local Definition m_beta := PullbackLiftCylinderLegs.leg_part variance side W E a b z endpoint_row.
Local Definition n_beta := PullbackLiftCylinderLegs.leg_part variance side W S A B w endpoint_row.
Local Definition start := PullbackLiftCylinderAgreement.start variance.
Local Definition finish := PullbackLiftCylinderAgreement.finish variance.
Local Definition at_endpoint x y := if which then finish x y else start x y.
Local Definition m_stop := at_endpoint a b.
Local Definition n_stop := at_endpoint A B.
Local Definition delta := at_endpoint l r.
Local Definition m_post := CylinderEndpointProjection.binary_post side W E X m p.
Local Definition n_post := CylinderEndpointProjection.binary_post side W S X n t.
Local Definition ev T f := pullback_cylinder_end side W T f which.
Local Definition l_X := thenm W E X (ev E m) p.
Local Definition r_X := thenm W S X (ev S n) t.
Local Definition l_stop := thenm W E X m_stop p.
Local Definition r_stop := thenm W S X n_stop t.
Local Definition l_postcast := cylinder_post_endpoint side W I_ E X m p (Iend which).
Local Definition r_postcast := cylinder_post_endpoint side W I_ S X n t (Iend which).
Local Definition l_beta := CylinderEndpointPostcompositionCoherences.post_eq W E X (ev E m) m_stop m_beta p.
Local Definition r_beta := CylinderEndpointPostcompositionCoherences.post_eq W S X (ev S n) n_stop n_beta t.
Local Definition compat := lift_cylinder_agreement variance side W E S X a b A B z w p t l r h.
Local Definition compat_at := CylinderEndpointProjection.evaluated_equation side W I_ X m_post n_post compat (Iend which).
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Definition lift_cylinder_compatibility_endpoint_word :=
  chain W X (ev X m_post) r_stop (ev X n_post)
    (chain W X (ev X m_post) l_stop r_stop (chain W X (ev X m_post) l_X l_stop l_postcast l_beta)
      (reverse W X r_stop l_stop delta))
    (reverse W X (ev X n_post) r_stop (chain W X (ev X n_post) r_X r_stop r_postcast r_beta)).
Definition lift_cylinder_compatibility_endpoint_computation :=
  match variance with
  | Cocart => canonical_cylinder_endpoint_path_computation side W E S X a b A B z w p t l r h which
  | Cart => canonical_cylinder_endpoint_path_computation side W E S X b a B A z w p t r l h which
  end.
Definition lift_cylinder_compatibility_endpoint_computation_type :=
  eqq W X (ev X m_post) (ev X n_post) compat_at lift_cylinder_compatibility_endpoint_word.

Local Opaque cylinder_endpoint_chain reverse_map_equality eqq thenm.
Local Definition canonical_endpoint_type a b A B l r :=
  eqq W X (CanonicalCylinderEndpointCancellation.L side W E X a b z p which)
    (CanonicalCylinderEndpointCancellation.R side W S X A B w t which)
    (CanonicalCylinderEndpointNormalization.q2 side W E S X a b A B z w p t l r h which)
    (canonical_cylinder_endpoint_path side W E S X a b A B z w p t l r which).

Local Lemma lift_endpoint_type_shape :
  lift_cylinder_compatibility_endpoint_computation_type =
  match variance with
  | Cocart => canonical_endpoint_type a b A B l r
  | Cart => canonical_endpoint_type b a B A r l
  end.
Proof.
  unfold lift_cylinder_compatibility_endpoint_computation_type, lift_cylinder_compatibility_endpoint_word,
    compat_at, compat, m_post, n_post, l_X, r_X, l_stop, r_stop, m_stop, n_stop, delta, at_endpoint, start, finish,
    l_postcast, r_postcast, l_beta, r_beta, m_beta, n_beta, endpoint_row, m, n, ev.
  cbv beta iota zeta delta [canonical_endpoint_type canonical_cylinder_endpoint_path
      m n m_post n_post ev l_X r_X l_stop r_stop m_stop n_stop at_endpoint start finish delta
      l_postcast r_postcast l_beta r_beta m_beta n_beta endpoint_row compat chain reverse
      CanonicalCylinderEndpointCancellation.canonical_word CanonicalCylinderEndpointCancellation.L
      CanonicalCylinderEndpointCancellation.R CanonicalCylinderEndpointCancellation.P CanonicalCylinderEndpointCancellation.Q
      CanonicalCylinderEndpointCancellation.evaluated CanonicalCylinderEndpointCancellation.left
      CanonicalCylinderEndpointCancellation.right CanonicalCylinderEndpointCancellation.pa CanonicalCylinderEndpointCancellation.pb
      CanonicalCylinderEndpointCancellation.tA CanonicalCylinderEndpointCancellation.tB CanonicalCylinderEndpointCancellation.hE
      CanonicalCylinderEndpointCancellation.hS CanonicalCylinderEndpointCancellation.move CanonicalCylinderEndpointCancellation.select
      CanonicalCylinderContractionEndpoints.select CanonicalCylinderContractionEndpoints.supplied
      CanonicalCylinderContractionEndpoints.first CanonicalCylinderContractionEndpoints.second
      CanonicalCylinderPostcomposition.first CanonicalCylinderPostcomposition.second CanonicalCylinderPostcomposition.L
      CanonicalCylinderPostcomposition.R CanonicalCylinderPostcomposition.lp CanonicalCylinderPostcomposition.rp
      CanonicalCylinderPostcomposition.A CanonicalCylinderPostcomposition.B CanonicalCylinderPostcomposition.a0
      CanonicalCylinderPostcomposition.b0 CanonicalCylinderPostcomposition.a1 CanonicalCylinderPostcomposition.b1
      CanonicalCylinderPostcomposition.pa0 CanonicalCylinderPostcomposition.pb0 CanonicalCylinderPostcomposition.m
      CanonicalCylinderPostcomposition.l CanonicalCylinderPostcomposition.r CanonicalCylinderPostcomposition.post
      CanonicalCylinderAgreement.left CanonicalCylinderAgreement.right CanonicalCylinderAgreement.m CanonicalCylinderAgreement.n
      PullbackLiftCylinderAgreement.start PullbackLiftCylinderAgreement.finish
      PullbackLiftCylinderLegs.leg_part PullbackLiftCylinderLegs.cell_start PullbackLiftCylinderLegs.cell_finish
      UnaryCanonicalCylinder.unary_cylinder_part].
  destruct variance, which; cbv beta iota zeta;
    change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval;
    rewrite !CanonicalCylinderPostcomposition.interval_eval_shape;
    reflexivity.
Qed.

Theorem lift_cylinder_compatibility_endpoint_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma compat (PullbackLiftCylinderAgreement.agrees variance side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma lift_cylinder_compatibility_endpoint_computation lift_cylinder_compatibility_endpoint_computation_type).
Proof.
  intros registry W_type X_type checked.
  rewrite lift_endpoint_type_shape.
  unfold lift_cylinder_compatibility_endpoint_computation, canonical_endpoint_type.
  unfold compat in checked.
  destruct variance.
  - exact (canonical_cylinder_endpoint_path_computation_typed side W E S X a b A B z w p t l r h Sigma Gamma which
      registry W_type X_type checked).
  - exact (canonical_cylinder_endpoint_path_computation_typed side W E S X b a B A z w p t r l h Sigma Gamma which
      registry W_type X_type checked).
Qed.
End Compatibility.
