(* Postcomposing the endpoint projection while preserving its three groups of paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderProjectionEndpoint BundledCylinderProjections BundledProjectionEndpointCancellation CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderEvaluationPostcomposition DirectedPullbackCylinder Presupposition ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition post_eq := CylinderEndpointPostcompositionCoherences.post_eq.
Local Definition post W E X p a := thenm W E X a p.
Local Definition projection_path W E A B C D F a b ordinary rho :=
  chain W E A B F a (chain W E B C F b (chain W E C D F ordinary rho)).
Local Definition endpoint_projection W E a b c projection endpoint :=
  unary_map_span W E b a c (reverse W E a b projection) endpoint.
Local Definition post_projection_word W E X p A B C D F T a b ordinary rho endpoint :=
  let P := post W E X p in
  let M := fun x y => fun eq => post_eq W E X x y eq p in
  chain W X (P A) (P C) (P T) (M A C (chain W E A B C a b))
    (chain W X (P C) (P D) (P T) (M C D ordinary)
      (chain W X (P D) (P F) (P T) (M D F rho) (M F T endpoint))).

Local Definition comparison_type W E X p A B C D F T a b ordinary rho endpoint projection :=
  eqq W X (post W E X p A) (post W E X p T)
    (post_eq W E X A T (endpoint_projection W E A F T projection endpoint) p)
    (post_projection_word W E X p A B C D F T a b ordinary rho endpoint).

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 7) (v 8); eqm (v 0) (v 1) (v 8) (v 9); eqm (v 0) (v 1) (v 4) (v 8);
   eqq (v 0) (v 1) (v 4) (v 8) (v 15) (projection_path (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 8)
     (v 10) (v 11) (v 12) (v 13))].
Local Definition comparison W E X p A B C D F T a b ordinary rho endpoint projection computation :=
  gencoh parameters (comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
    (v 10) (v 11) (v 12) (v 13) (v 14) (v 15))
    [W; E; X; p; A; B; C; D; F; T; a; b; ordinary; rho; endpoint; projection; computation].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma comparison_typed Sigma Gamma W E X p A B C D F T a b ordinary rho endpoint projection computation :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma C (mapT W E)) -> derivable Sigma (j_tm Gamma D (mapT W E)) ->
  derivable Sigma (j_tm Gamma F (mapT W E)) -> derivable Sigma (j_tm Gamma T (mapT W E)) ->
  derivable Sigma (j_tm Gamma a (eqm W E A B)) -> derivable Sigma (j_tm Gamma b (eqm W E B C)) ->
  derivable Sigma (j_tm Gamma ordinary (eqm W E C D)) -> derivable Sigma (j_tm Gamma rho (eqm W E D F)) ->
  derivable Sigma (j_tm Gamma endpoint (eqm W E F T)) -> derivable Sigma (j_tm Gamma projection (eqm W E A F)) ->
  derivable Sigma (j_tm Gamma computation (eqq W E A F projection (projection_path W E A B C D F a b ordinary rho))) ->
  derivable Sigma (j_tm Gamma (comparison W E X p A B C D F T a b ordinary rho endpoint projection computation)
    (comparison_type W E X p A B C D F T a b ordinary rho endpoint projection)).
Proof.
  intros W_type E_type X_type p_type A_type B_type C_type D_type F_type T_type a_type b_type ordinary_type rho_type
    endpoint_type projection_type computation_type.
  set (K := tel_ctx parameters).
  set (C1 := comparison_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [computation; projection; endpoint; rho; ordinary; b; a; T; F; D; C; B; A; p; X; E; W]).
  assert (formed : derivable Sigma (j_ty K C1)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 85 [] _ empty_context); vm_compute. }
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Sigma (j_tm Gamma (coh K C1 args) (C1[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 80); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma comparison_from_projection_typed Sigma Gamma W E X p A B C D F T a b ordinary rho endpoint projection computation :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma endpoint (eqm W E F T)) ->
  derivable Sigma (j_tm Gamma computation (eqq W E A F projection (projection_path W E A B C D F a b ordinary rho))) ->
  derivable Sigma (j_tm Gamma (comparison W E X p A B C D F T a b ordinary rho endpoint projection computation)
    (comparison_type W E X p A B C D F T a b ordinary rho endpoint projection)).
Proof.
  intros registry W_type E_type X_type p_type endpoint_type computation_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry computation_type)))
    as [projection_type word_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W E A B F a
    (chain W E B C F b (chain W E C D F ordinary rho)) word_type) as [a_type first_tail].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W E B C F b
    (chain W E C D F ordinary rho) first_tail) as [b_type second_tail].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W E C D F ordinary rho second_tail)
    as [ordinary_type rho_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry a_type))) as [A_type B_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry ordinary_type))) as [C_type D_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry endpoint_type))) as [F_type T_type].
  exact (comparison_typed Sigma Gamma W E X p A B C D F T a b ordinary rho endpoint projection computation
    W_type E_type X_type p_type A_type B_type C_type D_type F_type T_type a_type b_type ordinary_type rho_type endpoint_type
    projection_type computation_type).
Qed.

Module Bundled.
Module P := BundledProjectionEndpointCancellation.Projection.
Module U := BundledCylinderProjectionEndpoint.
Section Projection.
Context (W E S X p t m n compat : tm) (side : side) (first which : bool).
Context (stop stop_beta : tm).

Local Definition A0 := U.A W side.
Local Definition B0 := U.B W side.
Local Definition V := U.V W side.
Local Definition P0 := U.U E S X p t.
Local Definition Z := U.Z E S first.
Local Definition postmap := if first then p else t.
Local Definition project := U.r E S X p t first.
Local Definition m0 := U.cylinder W E S X p t m n compat side.
Local Definition n0 := U.w m n first.
Local Definition path := bundled_cylinder_projection A0 B0 E S X p t m n compat first.
Local Definition A := P.A W E S X p t m n compat side first which.
Local Definition B := P.G W E S X p t m n compat side first which.
Local Definition C := P.H W E S X p t m n compat side first which.
Local Definition D := P.L W E S m n side first which.
Local Definition F := P.value W E S m n side first which.
Local Definition repair := P.repair W E S X p t m n compat side first which.
Local Definition assoc := P.assoc W E S X p t m n compat side first which.
Local Definition ordinary := P.whisk W E S X p t m n compat side first which.
Local Definition rho := chain W Z D (P.d W E S m n side first which) F
  (reverse W Z (P.d W E S m n side first which) D (P.d_c W E S m n side first which))
  (P.beta W E S m n side first which).
Local Definition path_eq := unary_map_span W Z (P.a W E S X p t m n compat side first which) A F
  (P.d_a W E S X p t m n compat side first which) (P.outer W E S X p t m n compat side first which).
Local Definition readout := P.bundled_projection_endpoint_cancellation W E S X p t m n compat side first which.

Definition bundled_projection_endpoint_postcomposition :=
  comparison W Z X postmap A B C D F stop repair assoc ordinary rho stop_beta path_eq readout.
Definition bundled_projection_endpoint_postcomposition_type :=
  eqq W X (post W Z X postmap A) (post W Z X postmap stop)
    (post_eq W Z X A stop (cylinder_endpoint_projection side W P0 Z m0 project n0 path which stop stop_beta) postmap)
    (post_projection_word W Z X postmap A B C D F stop repair assoc ordinary rho stop_beta).

Local Lemma endpoint_projection_shape :
  endpoint_projection W Z A F stop path_eq stop_beta =
  cylinder_endpoint_projection side W P0 Z m0 project n0 path which stop stop_beta.
Proof.
  unfold endpoint_projection, cylinder_endpoint_projection, path_eq, path, A, F, m0, project, n0,
    P.a, P.A, P.value, P.d_a, P.outer, P.ap, P.ev, P.point, P.x, P.w, P.cyl_end, P.cylinder, P.r, P.A0, P.B0.
  unfold U.x, CylinderEndpointProjection.endpoint, P.ev, P.point.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval.
  rewrite !CanonicalCylinderPostcomposition.interval_eval_shape, !CanonicalCylinderPostcomposition.interval_post_shape.
  reflexivity.
Qed.

Local Opaque comparison cylinder_endpoint_chain thenm eqq.
Theorem bundled_projection_endpoint_postcomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma m (maps (U.inputs W side) E)) ->
  derivable Sigma (j_tm Gamma n (maps (U.inputs W side) S)) ->
  derivable Sigma (j_tm Gamma (BundledCylinderProjections.square A0 B0 E S X p t m n compat)
    (eqm V X (thenm V E X (BundledCylinderProjections.left_leg A0 B0 E m) p)
      (thenm V S X (BundledCylinderProjections.right_leg A0 B0 S n) t))) ->
  derivable Sigma (j_tm Gamma stop_beta (eqm W Z F stop)) ->
  derivable Sigma (j_tm Gamma bundled_projection_endpoint_postcomposition bundled_projection_endpoint_postcomposition_type).
Proof.
  intros registry W_type E_type S_type X_type p_type t_type m_type n_type square_type endpoint_type.
  pose proof (P.bundled_projection_endpoint_cancellation_typed W E S X p t m n compat side first which Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_type n_type square_type) as readout_type.
  assert (Z_type : derivable Sigma (j_tm Gamma Z star)).
  { unfold Z, U.Z, BundledCylinderProjections.target. now destruct first. }
  assert (post_type : derivable Sigma (j_tm Gamma postmap (mapT Z X))).
  { unfold postmap, Z, U.Z, BundledCylinderProjections.target. now destruct first. }
  pose proof (comparison_from_projection_typed Sigma Gamma W Z X postmap A B C D F stop repair assoc ordinary rho stop_beta path_eq
    readout registry W_type Z_type X_type post_type endpoint_type readout_type) as result.
  unfold comparison_type in result. rewrite endpoint_projection_shape in result.
  exact result.
Qed.
End Projection.
End Bundled.
