(* Reconstruct a cylinder equation in any prescribed native arrow frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ConeSubstitution CylinderMoveLaws
  DirectedArrowEquality DirectedPrecompositionReadoutNaturality NamedTermSubstitution OrderedTensorEtaEndpoint
  PasteSubstitution SelfPullDataSubstitution SourceSubstitution SubstitutionContractions.
From CaTTExp.Facts Require Import ArrowIntervalFormation ContractionReflexivity EqualityTelescopeFormation CanonicalCylinderPostcomposition
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderEquationEvaluation CylinderEvaluationComparison CylinderEquationReconstruction
  DirectedPullbackCylinder OrderedTensorDirectBeta Presupposition ResidualFormation ResultTypeFormation
  UnaryArrowTransport UnaryCanonicalCylinder.
Import ListNotations.

Module R := CylinderEquationReconstruction.
Section Anchored.
Context (s : side) (W X m a b arrow left right witness : tm).
Local Definition T := maps (cylinder_inputs s W) X.
Local Definition point := unary_cylinder_part s W X a b arrow 0.
Local Definition stop n which := pullback_cylinder_end s W X n which.
Local Definition eval n := unary_cylinder_eval s W X n.
Local Definition id := reflT T m.
Local Definition chain := cylinder_endpoint_chain W X.
Local Definition end_path n e which := R.cylinder_forward_boundary s W X m n e which.

Definition cylinder_anchored_boundary n e (which : bool) :=
  if which
  then chain (stop n true) (stop m true) b (end_path n e true) right
  else chain (stop n false) (stop m false) a (end_path n e false) left.
Definition cylinder_anchored_witness n e :=
  cylinder_evaluation_comparison s W X (stop n false) (stop n true) (stop m false) (stop m true) a b
    (eval n) (eval m) arrow (end_path n e false) (end_path n e true) left right
    (R.cylinder_forward_comparison s W X m n e) witness.
Definition cylinder_anchored_to_center n e :=
  unary_cylinder_to_center s W X a b arrow n (cylinder_anchored_boundary n e false)
    (cylinder_anchored_boundary n e true) (cylinder_anchored_witness n e).
Definition cylinder_anchored_reconstruction n e :=
  equality_span_map (cylinder_inputs s W) X point n m
    (cylinder_anchored_to_center n e) (cylinder_anchored_to_center m id).

Theorem cylinder_anchored_to_center_typed Σ Γ n e :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ e (eqT T n m)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ arrow (cellT s W X a b)) ->
  derivable Σ (j_tm Γ left (eqm W X (stop m false) a)) ->
  derivable Σ (j_tm Γ right (eqm W X (stop m true) b)) ->
  derivable Σ (j_tm Γ witness (eqT (cellT s W X a b) (unary_cylinder_move s W X m a b left right) arrow)) ->
  derivable Σ (j_tm Γ (cylinder_anchored_to_center n e) (eqT T point n)).
Proof.
  intros registry Wt Xt mt nt et atype bt arrow_t lt rt wt.
  pose proof (unary_cylinder_eval_typed Σ Γ s W X n registry nt) as eval_n.
  pose proof (unary_cylinder_eval_typed Σ Γ s W X m registry mt) as eval_m.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eval_n)) as ntype.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry eval_m)) as mtype.
  assert (nends : derivable Σ (j_tm Γ (stop n false) (mapT W X)) /\
    derivable Σ (j_tm Γ (stop n true) (mapT W X))).
  { unfold stop in *. destruct s; now apply typed_cell_endpoints in ntype. }
  assert (mends : derivable Σ (j_tm Γ (stop m false) (mapT W X)) /\
    derivable Σ (j_tm Γ (stop m true) (mapT W X))).
  { unfold stop in *. destruct s; now apply typed_cell_endpoints in mtype. }
  destruct nends as [n0 n1]. destruct mends as [m0 m1].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & ends & Iarr_t).
  assert (compat : forall which,
    derivable Σ (j_tm Γ (end_path n e which) (eqm W X (stop n which) (stop m which)))).
  { intro which. unfold end_path, R.cylinder_forward_boundary, stop, T in *.
    destruct s.
    - destruct which; exact (CylinderEndpointProjection.evaluated_equation_typed Σ Γ After W I_ X n m e _
        Wt It Xt nt mt et (ends _)).
    - destruct which; exact (CylinderEndpointProjection.evaluated_equation_typed Σ Γ Before W I_ X n m e _
        Wt It Xt nt mt et (ends _)). }
  assert (observed : derivable Σ (j_tm Γ (R.cylinder_forward_comparison s W X m n e)
    (eqT (cellT s W X (stop m false) (stop m true))
      (mv (gap_at s) (cylinder_hom s W X) (stop n false) (stop n true) (stop m false) (stop m true)
        (eval n) (end_path n e false) (end_path n e true)) (eval m)))).
  { unfold T, stop, eval, end_path, R.cylinder_forward_comparison, R.cylinder_forward_boundary in *.
    destruct s.
    - exact (cylinder_equation_evaluation_typed Σ Γ After W I_ X n m e _ _ _
        Wt It Xt nt mt et (ends false) (ends true) Iarr_t).
    - exact (cylinder_equation_evaluation_typed Σ Γ Before W I_ X n m e _ _ _
        Wt It Xt nt mt et (ends false) (ends true) Iarr_t). }
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt n0 m0 atype (compat false) lt) as new_l.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt n1 m1 bt (compat true) rt) as new_r.
  rewrite unary_cylinder_to_move in wt.
  pose proof (cylinder_evaluation_comparison_typed s W X (stop n false) (stop n true) (stop m false) (stop m true)
    a b (eval n) (eval m) arrow (end_path n e false) (end_path n e true) left right _ _ Σ Γ
    registry Wt Xt n0 n1 m0 m1 atype bt eval_n eval_m arrow_t (compat false) (compat true) lt rt observed wt) as new_w.
  exact (unary_cylinder_to_center_typed Σ Γ s W X a b arrow n _ _ _
    registry atype bt arrow_t nt new_l new_r new_w).
Qed.

Theorem cylinder_anchored_reconstruction_typed Σ Γ n e :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ e (eqT T n m)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ arrow (cellT s W X a b)) ->
  derivable Σ (j_tm Γ left (eqm W X (stop m false) a)) ->
  derivable Σ (j_tm Γ right (eqm W X (stop m true) b)) ->
  derivable Σ (j_tm Γ witness (eqT (cellT s W X a b) (unary_cylinder_move s W X m a b left right) arrow)) ->
  derivable Σ (j_tm Γ (cylinder_anchored_reconstruction n e) (eqT T n m)).
Proof.
  intros registry Wt Xt mt nt et atype bt arrow_t lt rt wt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (idt : derivable Σ (j_tm Γ id (eqT T m m))).
  { unfold id, T in *. destruct s; exact
      (ContractionReflexivity.refl_at_typed Σ Γ 2 _ m m (equality_type_formation_at_last_gap _ _ _ _ _ Tt mt mt)). }
  pose proof (cylinder_anchored_to_center_typed Σ Γ n e registry Wt Xt mt nt et atype bt arrow_t lt rt wt) as start.
  pose proof (cylinder_anchored_to_center_typed Σ Γ m id registry Wt Xt mt mt idt atype bt arrow_t lt rt wt) as finish.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry finish)) as finish_type.
  apply typed_cell_endpoints in finish_type as [point_t _].
  exact (equality_span_map_typed Σ Γ _ _ _ _ _ _ _ registry Tt point_t nt mt start finish).
Qed.
End Anchored.

Local Lemma evaluation_move_sub rho s W X a b c d m l r :
  sub rho (mv (gap_at s) (cylinder_hom s W X) a b c d m l r) =
  mv (gap_at s) (cylinder_hom s (sub rho W) (sub rho X)) (sub rho a) (sub rho b)
    (sub rho c) (sub rho d) (sub rho m) (sub rho l) (sub rho r).
Proof. rewrite ArrowRuleSubstitution.mv_substitution by discriminate. now destruct s. Qed.

Local Lemma composition_sub rho s W X a b A B C D z l r L R0 :
  sub rho (cylinder_move_composition s W X a b A B C D z l r L R0) =
  cylinder_move_composition s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho A) (sub rho B)
    (sub rho C) (sub rho D) (sub rho z) (sub rho l) (sub rho r) (sub rho L) (sub rho R0).
Proof. unfold cylinder_move_composition. now rewrite subst_gencoh. Qed.

Local Lemma congruence_sub rho s W X a b A B l r L R0 z w p q t :
  sub rho (cylinder_move_congruence s W X a b A B l r L R0 z w p q t) =
  cylinder_move_congruence s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho A) (sub rho B)
    (sub rho l) (sub rho r) (sub rho L) (sub rho R0) (sub rho z) (sub rho w) (sub rho p) (sub rho q) (sub rho t).
Proof. unfold cylinder_move_congruence. now rewrite subst_gencoh. Qed.

Local Lemma reverse_sub rho v s W X a b z w h :
  sub rho (directed_arrow_equality_reverse v s W X a b z w h) =
  directed_arrow_equality_reverse v s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) (sub rho w) (sub rho h).
Proof.
  unfold directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain.
  rewrite subst_gencoh. cbn [sub_args List.map]. rewrite subst_reflT.
  now destruct v.
Qed.

Local Lemma chain_sub rho W X a b c h k :
  sub rho (cylinder_endpoint_chain W X a b c h k) =
  cylinder_endpoint_chain (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho c) (sub rho h) (sub rho k).
Proof.
  unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. reflexivity.
Qed.

Local Lemma evaluation_comparison_sub rho s W X a b A B C D z w u l r L R0 h k :
  sub rho (cylinder_evaluation_comparison s W X a b A B C D z w u l r L R0 h k) =
  cylinder_evaluation_comparison s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho A) (sub rho B)
    (sub rho C) (sub rho D) (sub rho z) (sub rho w) (sub rho u)
    (sub rho l) (sub rho r) (sub rho L) (sub rho R0) (sub rho h) (sub rho k).
Proof.
  cbv beta iota zeta delta [cylinder_evaluation_comparison CylinderEvaluationComparison.chord
    CylinderEvaluationComparison.step0 CylinderEvaluationComparison.step1 CylinderEvaluationComparison.e0
    CylinderEvaluationComparison.e1 CylinderEvaluationComparison.move CylinderEvaluationComparison.from
    CylinderEvaluationComparison.finish CylinderEvaluationComparison.start_path CylinderEvaluationComparison.finish_path].
  rewrite !DirectedPrecompositionReadoutNaturality.edge_sub, !reverse_sub, !congruence_sub, !composition_sub.
  rewrite !evaluation_move_sub, !chain_sub, !subst_reflT, !subst_eqm.
  reflexivity.
Qed.

Local Lemma anchored_boundary_sub rho s W X m a b left right n e which :
  sub rho (cylinder_anchored_boundary s W X m a b left right n e which) =
  cylinder_anchored_boundary s (sub rho W) (sub rho X) (sub rho m)
    (sub rho a) (sub rho b) (sub rho left) (sub rho right) (sub rho n) (sub rho e) which.
Proof.
  unfold cylinder_anchored_boundary, chain, end_path, stop.
  destruct which; rewrite chain_sub, R.forward_boundary_substitution;
    now rewrite !R.cylinder_endpoint_substitution.
Qed.

Local Lemma anchored_witness_sub rho s W X m a b arrow left right witness n e :
  sub rho (cylinder_anchored_witness s W X m a b arrow left right witness n e) =
  cylinder_anchored_witness s (sub rho W) (sub rho X) (sub rho m) (sub rho a) (sub rho b)
    (sub rho arrow) (sub rho left) (sub rho right) (sub rho witness) (sub rho n) (sub rho e).
Proof.
  unfold cylinder_anchored_witness, stop, eval, end_path.
  rewrite evaluation_comparison_sub, !R.forward_boundary_substitution, R.forward_comparison_substitution.
  now rewrite !R.cylinder_endpoint_substitution, !R.cylinder_arrow_substitution.
Qed.

Local Lemma anchored_to_center_sub rho s W X m a b arrow left right witness n e :
  sub rho (cylinder_anchored_to_center s W X m a b arrow left right witness n e) =
  cylinder_anchored_to_center s (sub rho W) (sub rho X) (sub rho m) (sub rho a) (sub rho b)
    (sub rho arrow) (sub rho left) (sub rho right) (sub rho witness) (sub rho n) (sub rho e).
Proof.
  unfold cylinder_anchored_to_center, unary_cylinder_to_center,
    CylinderUniqueness.cylinder_to_center, CylinderUniqueness.cylinder_equality_motive.
  rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient, subst_reflT.
  cbn [sub_args List.map].
  rewrite !anchored_boundary_sub, anchored_witness_sub.
  destruct s; reflexivity.
Qed.

Lemma cylinder_anchored_reconstruction_substitution rho s W X m a b arrow left right witness n e :
  sub rho (cylinder_anchored_reconstruction s W X m a b arrow left right witness n e) =
  cylinder_anchored_reconstruction s (sub rho W) (sub rho X) (sub rho m) (sub rho a) (sub rho b)
    (sub rho arrow) (sub rho left) (sub rho right) (sub rho witness) (sub rho n) (sub rho e).
Proof.
  unfold cylinder_anchored_reconstruction, id.
  rewrite OrderedTensorEtaEndpoint.equality_span_substitution, !anchored_to_center_sub, subst_reflT.
  unfold T, point, unary_cylinder_part.
  destruct s; reflexivity.
Qed.
