(* Reading the two binary composites in a projection of the bundled cylinder at an endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionComparisons BundledCylinderProjections BundledCylinderPullback
  CylinderEndpointBinaryChain CylinderEndpointPostcompositionCoherences CylinderPostcomposition
  CylinderEndpointProjection CylinderEvaluationPostcomposition DirectedPullbackCylinder OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta OrderedTensorSources PlanarPostcompositionTyping
  Presupposition ProductProjectionTyping PullbackFormation PullbackLiftCylinderLegs ResultTypeFormation TensorUnit TermFormation.
Import ListNotations.

Section Projection.
Context (W E S X p t m n c : tm) (side : side) (first which : bool).
Local Definition A := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition B := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition inputs := CylinderPostcomposition.shape side W I_.
Local Definition V := BundledCylinderProjections.V A B.
Local Definition U := pull E S X p t.
Local Definition Z := BundledCylinderProjections.target E S first.
Local Definition k := BundledCylinderProjections.cone A B E S X p t m n c.
Local Definition g := BundledCylinderProjections.generator A B.
Local Definition r := BundledCylinderProjections.project E S X p t first.
Local Definition leg := BundledCylinderProjections.leg A B E S m n first.
Local Definition w := BundledCylinderProjections.projected m n first.
Local Definition k_r := thenm V U Z k r.
Local Definition cylinder := CylinderPostcomposition.post side W I_ V U g k.
Local Definition x := CylinderPostcomposition.post side W I_ U Z cylinder r.
Local Definition y := CylinderPostcomposition.post side W I_ V Z g k_r.
Local Definition z := CylinderPostcomposition.post side W I_ V Z g leg.
Local Definition projection_beta := BundledCylinderProjections.projection_beta A B E S X p t m n c first.
Local Definition assoc := CylinderEndpointPostcompositionCoherences.binary_assoc_at side W I_ V U Z g k r.
Local Definition whisk := CylinderEndpointPostcompositionCoherences.binary_whisk_eq_at side W I_ V Z g k_r leg projection_beta.
Local Definition beta := bundle_multimap_direct_beta [A; B] Z w.
Local Definition inside := CylinderEndpointBinaryChain.binary_chain side W I_ Z y z w whisk beta.
Local Definition at_end := Iend which.
Local Definition chain_comp := cylinder_endpoint_binary_chain side W I_ Z.
Local Definition chain_type := cylinder_endpoint_binary_chain_type side W I_ Z.
Local Definition ev := fun f => CylinderEndpointProjection.evaluate side W I_ Z f at_end.
Local Definition ap := fun f q eq => CylinderEndpointProjection.evaluated_equation side W I_ Z f q eq at_end.
Local Definition assoc_comp := cylinder_endpoint_assoc side W I_ V U Z g k r at_end.
Local Definition whisk_comp := cylinder_endpoint_whisk_eq side W I_ V Z g k_r leg projection_beta at_end.

Definition bundled_cylinder_projection_endpoint_chain := chain_comp x y w assoc inside at_end.
Definition bundled_cylinder_projection_endpoint_inner_chain := chain_comp y z w whisk beta at_end.
Definition bundled_cylinder_projection_endpoint_chain_type :=
  eqq W Z (ev x) (ev w) (ap x w (bundled_cylinder_projection A B E S X p t m n c first))
    (cylinder_endpoint_chain W Z (ev x) (ev y) (ev w) (ap x y assoc) (ap y w inside)).

Theorem bundled_cylinder_projection_endpoint_computations_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma m (maps inputs E)) -> derivable Sigma (j_tm Gamma n (maps inputs S)) ->
  derivable Sigma (j_tm Gamma (BundledCylinderProjections.square A B E S X p t m n c)
    (eqm V X (thenm V E X (BundledCylinderProjections.left_leg A B E m) p)
       (thenm V S X (BundledCylinderProjections.right_leg A B S n) t))) ->
  derivable Sigma (j_tm Gamma bundled_cylinder_projection_endpoint_chain bundled_cylinder_projection_endpoint_chain_type) /\
  derivable Sigma (j_tm Gamma bundled_cylinder_projection_endpoint_inner_chain (chain_type y z w whisk beta at_end)) /\
  derivable Sigma (j_tm Gamma assoc_comp (cylinder_endpoint_assoc_type side W I_ V U Z g k r at_end)) /\
  derivable Sigma (j_tm Gamma whisk_comp (cylinder_endpoint_whisk_eq_type side W I_ V Z g k_r leg projection_beta at_end)).
Proof.
  intros registry W_type E_type S_type X_type p_type t_type m_type n_type square_type.
  pose proof (term_context _ _ _ _ W_type) as context.
  destruct (free_arrow_typed Sigma Gamma context) as (I_type & endpoints & _).
  assert (shape : [A; B] = inputs).
  { unfold A, B, inputs, PullbackLiftCylinderLegs.side_inputs.
    now destruct side. }
  assert (sources_type : Forall (fun T => derivable Sigma (j_tm Gamma T star)) [A; B]).
  { rewrite shape. unfold inputs, CylinderPostcomposition.shape. destruct side; now repeat constructor. }
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Sigma Gamma [A; B] registry context sources_type) as V_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma [A; B] registry context sources_type) as g_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  assert (m_types : derivable Sigma (j_tm Gamma m (maps [A; B] E))) by now rewrite shape.
  assert (n_types : derivable Sigma (j_tm Gamma n (maps [A; B] S))) by now rewrite shape.
  pose proof (bundle_multimap_typed Sigma Gamma [A; B] E m registry sources_type E_type m_types) as left_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A; B] S n registry sources_type S_type n_types) as right_type.
  pose proof (into_pull_typed Sigma Gamma E S X p t V _ _ _ registry E_type S_type X_type p_type t_type V_type
    left_type right_type square_type) as k_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V _ _ _ first registry E_type S_type X_type p_type t_type
    V_type left_type right_type square_type) as projection_type.
  assert (projection_checked : derivable Sigma (j_tm Gamma projection_beta (eqm V Z k_r leg))).
  { unfold projection_beta, k_r, r, k, leg, Z. destruct first; exact projection_type. }
  assert (Z_type : derivable Sigma (j_tm Gamma Z star)).
  { unfold Z; now destruct first. }
  assert (w_type : derivable Sigma (j_tm Gamma w (maps [A; B] Z))).
  { unfold w, Z; now destruct first. }
  assert (r_type : derivable Sigma (j_tm Gamma r (mapT U Z))).
  { unfold r, Z. destruct first.
    - now apply pull_first_projection_typed.
    - exact (Logic.proj1 (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)). }
  pose proof (thenm_typed Sigma Gamma V U Z k r V_type U_type Z_type k_type r_type) as k_r_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A; B] Z w registry sources_type Z_type w_type) as leg_type.
  assert (g_checked : derivable Sigma (j_tm Gamma g (maps inputs V))).
  { now rewrite <- shape. }
  pose proof (cylinder_endpoint_assoc_typed Sigma Gamma side W I_ V U Z g k r at_end W_type I_type V_type U_type Z_type
    g_checked k_type r_type (endpoints which)) as assoc_endpoint.
  pose proof (cylinder_endpoint_whisk_eq_typed Sigma Gamma side W I_ V Z g k_r leg projection_beta at_end
    W_type I_type V_type Z_type g_checked k_r_type leg_type projection_checked (endpoints which)) as whisk_endpoint.
  destruct (Logic.proj1 (Forall_cons_iff _ _ _) sources_type) as [A_type tail_type].
  pose proof (Forall_inv tail_type) as B_type.
  pose proof (binary_assoc_typed Sigma Gamma A B V U Z g k r registry A_type B_type V_type U_type Z_type g_type k_type r_type)
    as assoc_type.
  pose proof (binary_whisk_equation_typed Sigma Gamma A B V Z g k_r leg projection_beta registry A_type B_type
    V_type Z_type g_type k_r_type leg_type projection_checked) as whisk_type.
  pose proof (bundle_multimap_direct_beta_typed Sigma Gamma [A; B] Z w registry sources_type Z_type w_type) as beta_type.
  assert (post_shape : forall T R f h, CylinderPostcomposition.post side W I_ T R f h = binary_comp A B T R f h).
  { unfold A, B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (assoc_shape : assoc = binary_assoc A B V U Z g k r).
  { unfold assoc, A, B, PullbackLiftCylinderLegs.side_inputs.
    now destruct side. }
  assert (whisk_shape : whisk = binary_whisk_equation A B V Z g k_r leg projection_beta).
  { unfold whisk, A, B, PullbackLiftCylinderLegs.side_inputs.
    now destruct side. }
  assert (assoc_checked : derivable Sigma (j_tm Gamma assoc (eqT (maps [A; B] Z) x y))).
  { rewrite assoc_shape. unfold x, y, cylinder. now rewrite !post_shape. }
  assert (whisk_checked : derivable Sigma (j_tm Gamma whisk (eqT (maps [A; B] Z) y z))).
  { rewrite whisk_shape. unfold y, z. now rewrite !post_shape. }
  assert (beta_checked : derivable Sigma (j_tm Gamma beta (eqT (maps [A; B] Z) z w))).
  { unfold z. now rewrite post_shape. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry assoc_checked)))
    as [x_type y_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry whisk_checked)))
    as [_ z_type].
  assert (chain_shape : forall a b c h q, CylinderEndpointBinaryChain.binary_chain side W I_ Z a b c h q =
    BundledCylinderPullback.binary_eq_chain A B Z a b c h q).
  { unfold A, B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (inside_type : derivable Sigma (j_tm Gamma inside (eqT (maps [A; B] Z) y w))).
  { unfold inside. rewrite chain_shape. apply BundledCylinderPullback.binary_eq_chain_typed; try assumption.
    exact (Logic.proj2 (term_presupposition _ _ _ _ registry w_type)). }
  assert (projection_shape : CylinderEndpointBinaryChain.binary_chain side W I_ Z x y w assoc inside =
    bundled_cylinder_projection A B E S X p t m n c first).
  { unfold inside, x, y, z, cylinder. rewrite !chain_shape, assoc_shape, whisk_shape, !post_shape. reflexivity. }
  rewrite shape in assoc_checked, whisk_checked, beta_checked, x_type, y_type, z_type, w_type, inside_type.
  pose proof (cylinder_endpoint_binary_chain_typed side W I_ Z x y w assoc inside at_end Sigma Gamma registry
    W_type I_type Z_type x_type y_type w_type assoc_checked inside_type (endpoints which)) as outer_chain.
  unfold cylinder_endpoint_binary_chain_type, CylinderEndpointBinaryChain.cancellation_type,
    CylinderEndpointBinaryChain.ev_eq, CylinderEndpointBinaryChain.composite in outer_chain.
  rewrite projection_shape in outer_chain.
  split; [exact outer_chain|].
  split.
  - exact (cylinder_endpoint_binary_chain_typed side W I_ Z y z w whisk beta at_end Sigma Gamma registry
      W_type I_type Z_type y_type z_type w_type whisk_checked beta_checked (endpoints which)).
  - split; [exact assoc_endpoint|exact whisk_endpoint].
Qed.
End Projection.
