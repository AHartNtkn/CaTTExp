(* At an endpoint, a posted canonical cylinder path depends only on the posting βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderArrowPathEndpoint CanonicalCylinderContractionEndpoints CanonicalCylinderEndpointCancellation
  CanonicalCylinderPostcomposition CylinderEndpointProjection CylinderEndpointSpanComputation CylinderEvaluationPostcomposition
  DirectedPullbackCylinder FibrationUnaryWhiskering PostedCanonicalCylinderEndpointPasting PostedCanonicalCylinderPath
  Presupposition ProductProjectionTyping DirectedArrowRebasePasting ResultTypeFormation UnaryArrowTransport UnaryCanonicalCylinder.

Module P := PostedCanonicalCylinderPath.
Module C := CanonicalCylinderContractionEndpoints.
Section Endpoint.
Context (v : sign) (s : side) (W U X a b z w p h : tm) (which : bool).
Local Abbreviation start := (P.start v a b).
Local Abbreviation finish := (P.finish v a b).
Local Abbreviation A := (P.start' v W U X a b p).
Local Abbreviation B := (P.finish' v W U X a b p).
Local Abbreviation can x := (P.canonical_post v s W U X a b p x).
Local Abbreviation post x := (P.post_cylinder v s W U X a b p x).
Local Abbreviation path x := (P.beta v s W U X a b p x).
Local Abbreviation arrow x := (P.post_arrow v s W U X a b p x).
Local Abbreviation middle := (P.middle v s W U X a b z w p h).
Local Abbreviation via := (P.via v s W U X a b z w p h).
Local Abbreviation result := (posted_canonical_cylinder_path v s W U X a b z w p h).
Local Abbreviation rev := (P.reversed v s W U X a b z w p h).
Local Abbreviation endpoint x := (CylinderEndpointProjection.evaluate s W I_ X x (Iend which)).
Local Abbreviation ap x y k := (CylinderEndpointProjection.evaluated_equation s W I_ X x y k (Iend which)).
Local Abbreviation canon_beta x := (unary_cylinder_part s W X A B (arrow x) (if which then 2 else 1)).
Local Abbreviation post_beta x := (C.supplied s W U X start finish x p which).
Local Abbreviation goal_end := (C.select which A B).

Definition posted_canonical_cylinder_endpoint_type :=
  PostedCanonicalCylinderEndpointPasting.conclusion W X goal_end (endpoint (post z)) (endpoint (post w))
    (post_beta z) (post_beta w) (ap (post z) (post w) result).

Definition posted_canonical_cylinder_endpoint :=
  posted_canonical_cylinder_endpoint_pasting W X goal_end (endpoint (post z)) (endpoint (post w))
    (endpoint (can z)) (endpoint (can w)) (canon_beta z) (canon_beta w) (post_beta z) (post_beta w)
    (ap (can z) (post z) (path z)) (ap (can w) (post w) (path w))
    (ap (can w) (can z) middle) (ap (can z) (post w) via) (ap (post z) (post w) result)
    (C.postcomposed_endpoint_computation s W U X start finish z p which)
    (C.postcomposed_endpoint_computation s W U X start finish w p which)
    (canonical_cylinder_arrow_path_endpoint s W X A B (arrow w) which (arrow z) rev)
    (cylinder_endpoint_span_comparison s W I_ X (can w) (can z) (post w) middle (path w) (Iend which))
    (cylinder_endpoint_span_comparison s W I_ X (can z) (post z) (post w) (path z) via (Iend which)).

Local Lemma canonical_shape x :
  can x = C.center s W U X start finish x p.
Proof. now destruct v. Qed.
Local Lemma posted_shape x :
  post x = C.post s W U X start finish x p.
Proof. now destruct v. Qed.
Local Lemma arrow_shape x :
  arrow x = CanonicalCylinderPostcomposition.new s W U X start finish x p.
Proof. now destruct v. Qed.

Local Lemma word_shape x :
  C.postcomposed_endpoint_word s W U X start finish x p which =
  cylinder_endpoint_chain W X (endpoint (can x)) goal_end (endpoint (post x))
    (canon_beta x) (reverse_map_equality W X (endpoint (post x)) goal_end (post_beta x)).
Proof.
  unfold C.postcomposed_endpoint_word.
  rewrite canonical_shape, posted_shape, arrow_shape.
  now destruct v.
Qed.

Theorem posted_canonical_cylinder_endpoint_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) -> derivable Σ (j_tm Γ w (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ p (mapT U X)) ->
  derivable Σ (j_tm Γ h (eqT (arrv v s W X (P.a' W U X a p) (P.b' W U X b p)) (arrow z) (arrow w))) ->
  derivable Σ (j_tm Γ posted_canonical_cylinder_endpoint posted_canonical_cylinder_endpoint_type).
Proof.
  intros registry Wt Ut Xt atype bt zt wt pt ht.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & ends & _).
  pose proof (posted_canonical_cylinder_path_typed v s W U X a b z w p h Σ Γ registry Wt Ut Xt atype bt zt wt pt ht)
    as result_t.
  change (derivable Σ (j_tm Γ result (eqT (maps (cylinder_inputs s W) X) (post z) (post w)))) in result_t.
  destruct (binary_span_paths_typed _ _ _ _ _ _ _ _ _ result_t) as [z_beta via_t].
  destruct (binary_span_paths_typed _ _ _ _ _ _ _ _ _ via_t) as [middle_t w_beta].
  pose proof (fun x y k (d : derivable Σ (j_tm Γ k (eqT (maps (cylinder_inputs s W) X) x y))) =>
    P.binary_endpoints s W X Σ Γ x y (Logic.proj2 (term_presupposition _ _ _ _ registry d))) as inputs.
  destruct (inputs _ _ _ z_beta) as [cz pz].
  destruct (inputs _ _ _ w_beta) as [cw pw].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt atype pt) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt bt pt) as b't.
  assert (At : derivable Σ (j_tm Γ A (mapT W X))) by (unfold P.start', P.start; now destruct v).
  assert (Bt : derivable Σ (j_tm Γ B (mapT W X))) by (unfold P.finish', P.finish; now destruct v).
  assert (leaf_t : derivable Σ (j_tm Γ goal_end (mapT W X))) by (destruct which; assumption).
  assert (input_shape : cylinder_inputs s W = CylinderEndpointProjection.shape s W I_) by now destruct s.
  pose proof (fun x y k xt yt kt => CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W I_ X x y k
    (Iend which) Wt It Xt xt yt kt (ends which)) as evaluate.
  pose proof z_beta as original_z_beta.
  pose proof w_beta as original_w_beta.
  rewrite input_shape in cz, pz, cw, pw, z_beta, w_beta, middle_t, via_t, result_t.
  pose proof (evaluate _ _ _ cz pz z_beta) as observe_z.
  pose proof (evaluate _ _ _ cw pw w_beta) as observe_w.
  pose proof (evaluate _ _ _ cw cz middle_t) as observe_mid.
  pose proof (evaluate _ _ _ cz pw via_t) as observe_via.
  pose proof (evaluate _ _ _ pz pw result_t) as observe_result.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry observe_z))) as [cz0 pz0].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry observe_w))) as [cw0 pw0].
  assert (arrow_z : derivable Σ (j_tm Γ (arrow z) (cellT s W X A B))).
  { unfold P.start', P.finish', P.start, P.finish. destruct v; exact
    (post_lift_cell_typed Σ Γ _ s W U X a b z p registry Wt Ut Xt atype bt zt pt). }
  assert (arrow_w : derivable Σ (j_tm Γ (arrow w) (cellT s W X A B))).
  { unfold P.start', P.finish', P.start, P.finish. destruct v; exact
    (post_lift_cell_typed Σ Γ _ s W U X a b w p registry Wt Ut Xt atype bt wt pt). }
  assert (revt : derivable Σ (j_tm Γ rev (eqT (cellT s W X A B) (arrow w) (arrow z)))).
  { unfold P.start', P.finish', P.start, P.finish. destruct v; exact
    (DirectedArrowRebasePasting.directed_arrow_reverse_typed Σ Γ _ s W X _ _ _ _ h registry Wt Xt a't b't ht). }
  pose proof (canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X A B (arrow w) which (arrow z) rev
    registry Wt Xt At Bt arrow_w arrow_z revt) as middle_cmp.
  assert (compare : forall x, derivable Σ (j_tm Γ (path x)
    (eqT (maps (cylinder_inputs s W) X) (can x) (post x))) ->
    derivable Σ (j_tm Γ (C.postcomposed_endpoint_computation s W U X start finish x p which)
      (eqq W X (endpoint (can x)) (endpoint (post x)) (ap (can x) (post x) (path x))
        (C.postcomposed_endpoint_word s W U X start finish x p which)))).
  { intros x checked. rewrite canonical_shape, posted_shape in checked |- *.
    exact (C.postcomposed_endpoint_computation_typed s W U X start finish x p which Σ Γ registry Wt Xt checked). }
  pose proof (compare z original_z_beta) as z_cmp.
  pose proof (compare w original_w_beta) as w_cmp.
  pose proof (cylinder_endpoint_span_comparison_typed Σ Γ s W I_ X (can w) (can z) (post w) middle (path w) (Iend which)
    registry Wt It Xt cw cz pw middle_t w_beta (ends which)) as via_cmp.
  pose proof (cylinder_endpoint_span_comparison_typed Σ Γ s W I_ X (can z) (post z) (post w) (path z) via (Iend which)
    registry Wt It Xt cz pz pw z_beta via_t (ends which)) as result_cmp.
  destruct (unary_canonical_cylinder_typed Σ Γ s W X A B (arrow z) registry Wt Xt At Bt arrow_z) as (_ & za & zb & _).
  destruct (unary_canonical_cylinder_typed Σ Γ s W X A B (arrow w) registry Wt Xt At Bt arrow_w) as (_ & wa & wb & _).
  assert (canon_z_t : derivable Σ (j_tm Γ (canon_beta z) (eqm W X (endpoint (can z)) goal_end))).
  { destruct s, which; first [exact za | exact zb]. }
  assert (canon_w_t : derivable Σ (j_tm Γ (canon_beta w) (eqm W X (endpoint (can w)) goal_end))).
  { destruct s, which; first [exact wa | exact wb]. }
  assert (post_input : forall x,
    derivable Σ (j_tm Γ (C.postcomposed_endpoint_computation s W U X start finish x p which)
      (eqq W X (endpoint (can x)) (endpoint (post x)) (ap (can x) (post x) (path x))
        (C.postcomposed_endpoint_word s W U X start finish x p which))) ->
    derivable Σ (j_tm Γ (post_beta x) (eqm W X (endpoint (post x)) goal_end))).
  { intros x read_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry read_t)) as formed.
    change (derivable Σ (j_ty Γ (cell Eq 1 (eqm W X (endpoint (can x)) (endpoint (post x)))
      (ap (can x) (post x) (path x)) (C.postcomposed_endpoint_word s W U X start finish x p which)))) in formed.
    rewrite canonical_shape, posted_shape in formed.
    pose proof (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ formed)) as word_t.
    unfold C.postcomposed_endpoint_word in word_t.
    pose proof (Logic.proj2 (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ word_t))
      as reverse_t.
    rewrite posted_shape.
    exact (CanonicalCylinderEndpointCancellation.reverse_input_typed _ _ _ _ _ _ _ reverse_t). }
  pose proof (post_input z z_cmp) as post_z_t.
  pose proof (post_input w w_cmp) as post_w_t.
  rewrite word_shape in z_cmp, w_cmp.
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in via_cmp, result_cmp.
  rewrite <- input_shape in via_cmp, result_cmp.
  exact (posted_canonical_cylinder_endpoint_pasting_typed Σ Γ W X goal_end (endpoint (post z)) (endpoint (post w))
    (endpoint (can z)) (endpoint (can w)) (canon_beta z) (canon_beta w) (post_beta z) (post_beta w)
    _ _ _ _ _ _ _ _ _ _ Wt Xt leaf_t pz0 pw0 cz0 cw0 canon_z_t canon_w_t post_z_t post_w_t
    observe_z observe_w observe_mid observe_via observe_result z_cmp w_cmp middle_cmp via_cmp result_cmp).
Qed.
End Endpoint.
