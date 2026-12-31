(* Cancelling the endpoint transports inside the projections of the bundled cylinder. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderProjectionEndpoint BundledCylinderProjections
  CanonicalCylinderEndpointCancellation CoherenceSound ContractionReflexivityTyping CylinderEndpointPostcompositionCoherences
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition PullbackLiftCylinderLegs Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition span := unary_map_span.

Local Definition assoc_word W Z a A G H b d_a repair assoc d_b :=
  chain W Z a H b (chain W Z a A H d_a (chain W Z A G H repair assoc)) (reverse W Z b H d_b).
Local Definition whisk_word W Z b H L c d_b whisk d_c :=
  chain W Z b L c (chain W Z b H L d_b whisk) (reverse W Z c L d_c).
Local Definition projection_word W Z A G H L c d repair assoc whisk d_c beta :=
  chain W Z A G d repair (chain W Z G H d assoc (chain W Z H L d whisk (chain W Z L c d (reverse W Z c L d_c) beta))).
Local Definition comparison_type W Z a A G H L c d d_a repair assoc whisk d_c beta actual :=
  eqq W Z A d (span W Z a A d d_a actual) (projection_word W Z A G H L c d repair assoc whisk d_c beta).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 7) (v 5); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 8) (v 6);
   eqm (v 0) (v 1) (v 8) (v 9);
   eqm (v 0) (v 1) (v 2) (v 7); eqm (v 0) (v 1) (v 7) (v 8);
   eqm (v 0) (v 1) (v 7) (v 9); eqm (v 0) (v 1) (v 2) (v 9);
   eqq (v 0) (v 1) (v 2) (v 7) (v 17)
     (assoc_word (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 10) (v 11) (v 12) (v 13));
   eqq (v 0) (v 1) (v 7) (v 8) (v 18)
     (whisk_word (v 0) (v 1) (v 7) (v 5) (v 6) (v 8) (v 13) (v 14) (v 15));
   eqq (v 0) (v 1) (v 7) (v 9) (v 19) (chain (v 0) (v 1) (v 7) (v 8) (v 9) (v 18) (v 16));
   eqq (v 0) (v 1) (v 2) (v 9) (v 20) (chain (v 0) (v 1) (v 2) (v 7) (v 9) (v 17) (v 19))].
Local Definition cancellation W Z a A G H L b c d d_a repair assoc d_b whisk d_c beta binary_assoc binary_whisk inner outer h_assoc h_whisk h_inner h_outer :=
  gencoh parameters (comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8) (v 9)
    (v 10) (v 11) (v 12) (v 14) (v 15) (v 16) (v 20))
    [W; Z; a; A; G; H; L; b; c; d; d_a; repair; assoc; d_b; whisk; d_c; beta; binary_assoc; binary_whisk; inner; outer;
     h_assoc; h_whisk; h_inner; h_outer].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma cancellation_typed Sigma Gamma W Z a A G H L b c d d_a repair assoc d_b whisk d_c beta
    binary_assoc binary_whisk inner outer h_assoc h_whisk h_inner h_outer :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Z star) ->
  derivable Sigma (j_tm Gamma a (mapT W Z)) -> derivable Sigma (j_tm Gamma A (mapT W Z)) ->
  derivable Sigma (j_tm Gamma G (mapT W Z)) -> derivable Sigma (j_tm Gamma H (mapT W Z)) ->
  derivable Sigma (j_tm Gamma L (mapT W Z)) -> derivable Sigma (j_tm Gamma b (mapT W Z)) ->
  derivable Sigma (j_tm Gamma c (mapT W Z)) -> derivable Sigma (j_tm Gamma d (mapT W Z)) ->
  derivable Sigma (j_tm Gamma d_a (eqm W Z a A)) -> derivable Sigma (j_tm Gamma repair (eqm W Z A G)) ->
  derivable Sigma (j_tm Gamma assoc (eqm W Z G H)) -> derivable Sigma (j_tm Gamma d_b (eqm W Z b H)) ->
  derivable Sigma (j_tm Gamma whisk (eqm W Z H L)) -> derivable Sigma (j_tm Gamma d_c (eqm W Z c L)) ->
  derivable Sigma (j_tm Gamma beta (eqm W Z c d)) -> derivable Sigma (j_tm Gamma binary_assoc (eqm W Z a b)) ->
  derivable Sigma (j_tm Gamma binary_whisk (eqm W Z b c)) -> derivable Sigma (j_tm Gamma inner (eqm W Z b d)) ->
  derivable Sigma (j_tm Gamma outer (eqm W Z a d)) ->
  derivable Sigma (j_tm Gamma h_assoc (eqq W Z a b binary_assoc (assoc_word W Z a A G H b d_a repair assoc d_b))) ->
  derivable Sigma (j_tm Gamma h_whisk (eqq W Z b c binary_whisk (whisk_word W Z b H L c d_b whisk d_c))) ->
  derivable Sigma (j_tm Gamma h_inner (eqq W Z b d inner (chain W Z b c d binary_whisk beta))) ->
  derivable Sigma (j_tm Gamma h_outer (eqq W Z a d outer (chain W Z a b d binary_assoc inner))) ->
  derivable Sigma (j_tm Gamma (cancellation W Z a A G H L b c d d_a repair assoc d_b whisk d_c beta binary_assoc binary_whisk inner outer
      h_assoc h_whisk h_inner h_outer) (comparison_type W Z a A G H L c d d_a repair assoc whisk d_c beta outer)).
Proof.
  intros W_type Z_type a_type A_type G_type H_type L_type b_type c_type d_type da_type repair_type assoc_type db_type
    whisk_type dc_type beta_type b_assoc_type b_whisk_type inner_type outer_type h_assoc_type h_whisk_type h_inner_type h_outer_type.
  set (D := tel_ctx parameters).
  set (C := comparison_type (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 18) (v 16) (v 15)
    (v 14) (v 13) (v 12) (v 10) (v 9) (v 8) (v 4)).
  set (args := [h_outer; h_inner; h_whisk; h_assoc; outer; inner; binary_whisk; binary_assoc; beta; d_c; whisk; d_b; assoc;
    repair; d_a; d; c; b; L; H; G; A; a; Z; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 85 [] _ empty_context); vm_compute. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 80); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Module Projection.
Module P := BundledCylinderProjectionEndpoint.
Section Cone.
Context (W E S X p t m n c : tm) (side : side) (first which : bool).
Local Definition inputs := CylinderPostcomposition.shape side W I_.
Local Definition A0 := P.A W side.
Local Definition B0 := P.B W side.
Local Definition V := P.V W side.
Local Definition U := P.U E S X p t.
Local Definition Z := P.Z E S first.
Local Definition generator := P.g W side.
Local Definition k := P.k W E S X p t m n c side.
Local Definition r := P.r E S X p t first.
Local Definition kr := P.k_r W E S X p t m n c side first.
Local Definition leg := P.leg W E S m n side first.
Local Definition w := P.w m n first.
Local Definition x := P.x W E S X p t m n c side first.
Local Definition y := P.y W E S X p t m n c side first.
Local Definition z := P.z W E S m n side first.
Local Definition cylinder := P.cylinder W E S X p t m n c side.
Local Definition point := Iend which.
Local Definition ev T f := CylinderPostcomposition.eval side W I_ T f point.
Local Definition ap a b h := CylinderEndpointProjection.evaluated_equation side W I_ Z a b h point.
Local Definition a := ev Z x.
Local Definition b := ev Z y.
Local Definition d := ev Z z.
Local Definition value := ev Z w.
Local Definition g_end := ev V generator.
Local Definition cyl_end := ev U cylinder.
Local Definition k_end := thenm W V U g_end k.
Local Definition A := thenm W U Z cyl_end r.
Local Definition G := thenm W U Z k_end r.
Local Definition H := thenm W V Z g_end kr.
Local Definition L := thenm W V Z g_end leg.
Local Definition d_a := cylinder_post_endpoint side W I_ U Z cylinder r point.
Local Definition d_b := cylinder_post_endpoint side W I_ V Z generator kr point.
Local Definition d_c := cylinder_post_endpoint side W I_ V Z generator leg point.
Local Definition delta := cylinder_post_endpoint side W I_ V U generator k point.
Local Definition repair := CylinderEndpointPostcompositionCoherences.post_eq W U Z cyl_end k_end delta r.
Local Definition assoc := assoc3 W V U Z g_end k r.
Local Definition whisk := wh W V Z g_end kr leg (P.projection_beta W E S X p t m n c side first).
Local Definition beta := ap z w (P.beta W E S m n side first).
Local Definition b_assoc := ap x y (P.assoc W E S X p t m n c side first).
Local Definition b_whisk := ap y z (P.whisk W E S X p t m n c side first).
Local Definition inner := ap y w (P.inside W E S X p t m n c side first).
Local Definition outer := ap x w (bundled_cylinder_projection A0 B0 E S X p t m n c first).
Local Definition h_assoc := P.assoc_comp W E S X p t m n c side first which.
Local Definition h_whisk := P.whisk_comp W E S X p t m n c side first which.
Local Definition h_inner := bundled_cylinder_projection_endpoint_inner_chain W E S X p t m n c side first which.
Local Definition h_outer := bundled_cylinder_projection_endpoint_chain W E S X p t m n c side first which.

Definition bundled_projection_endpoint_cancellation :=
  cancellation W Z a A G H L b d value d_a repair assoc d_b whisk d_c beta b_assoc b_whisk inner outer
    h_assoc h_whisk h_inner h_outer.
Definition bundled_projection_endpoint_cancellation_type :=
  comparison_type W Z a A G H L d value d_a repair assoc whisk d_c beta outer.

Local Definition square := BundledCylinderProjections.square A0 B0 E S X p t m n c.
Local Definition left := BundledCylinderProjections.left_leg A0 B0 E m.
Local Definition right := BundledCylinderProjections.right_leg A0 B0 S n.

Local Opaque cancellation bundled_cylinder_projection wh thenm eqq assoc3 cylinder_endpoint_chain
  cylinder_post_endpoint CylinderEndpointProjection.evaluated_equation CylinderPostcomposition.eval.
Theorem bundled_projection_endpoint_cancellation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma m (maps inputs E)) -> derivable Sigma (j_tm Gamma n (maps inputs S)) ->
  derivable Sigma (j_tm Gamma square (eqm V X (thenm V E X left p) (thenm V S X right t))) ->
  derivable Sigma (j_tm Gamma bundled_projection_endpoint_cancellation bundled_projection_endpoint_cancellation_type).
Proof.
  intros registry W_type E_type S_type X_type p_type t_type m_type n_type square_type.
  destruct (bundled_cylinder_projection_endpoint_computations_typed W E S X p t m n c side first which Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_type n_type square_type) as (hO & hI & hA & hW).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hO))) as [outer_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hI))) as [inner_type hI_word].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hA))) as [b_assoc_type hA_word].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hW))) as [b_whisk_type hW_word].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z b d value b_whisk beta hI_word) as [_ beta_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z a H b (chain W Z a A H d_a (chain W Z A G H repair assoc)) (reverse W Z b H d_b) hA_word) as [assoc_prefix _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z a A H d_a (chain W Z A G H repair assoc) assoc_prefix) as [d_a_type assoc_suffix].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z A G H repair assoc assoc_suffix) as [repair_type assoc_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z b L d (chain W Z b H L d_b whisk) (reverse W Z d L d_c) hW_word) as [whisk_prefix rev_d_c].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W Z b H L d_b whisk whisk_prefix) as [d_b_type whisk_type].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W Z d L d_c rev_d_c) as d_c_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_a_type))) as [a_type A_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry assoc_type))) as [G_type H_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry whisk_type))) as [_ L_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry b_whisk_type))) as [b_type d_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type))) as [_ value_type].
  assert (Z_type : derivable Sigma (j_tm Gamma Z star)).
  { unfold Z, P.Z, BundledCylinderProjections.target. now destruct first. }
  exact (cancellation_typed Sigma Gamma W Z a A G H L b d value d_a repair assoc d_b whisk d_c beta b_assoc b_whisk inner outer
    h_assoc h_whisk h_inner h_outer W_type Z_type a_type A_type G_type H_type L_type b_type d_type value_type
    d_a_type repair_type assoc_type d_b_type whisk_type d_c_type beta_type b_assoc_type b_whisk_type inner_type outer_type hA hW hI hO).
Qed.
End Cone.
End Projection.
