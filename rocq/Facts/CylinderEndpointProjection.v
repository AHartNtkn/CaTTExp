(* Projecting an evaluated cylinder endpoint using a binary projection equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointRules ArrowIntervalFormation ArrowMapShape CoherenceSound
  ContractionReflexivityTyping CylinderPostcomposition DirectedPullbackCylinder PlanarPostcompositionTyping
  Presupposition ProductProjectionTyping ResultTypeFormation RunSound SubstitutionJudgment TermFormation
  TensorUnit UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Local Definition shape (side : side) (W J : tm) := match side with After => [W; J] | Before => [J; W] end.
Local Definition evaluate side W J X m j :=
  term (at_end (Slot J j j (var 0) (gap_at side)) false
    (Cel (Hom (Some (shape side W J, X)) (gap_at side) []) m)).
Local Definition parameters side :=
  [star; star; star; maps (shape side (v 0) (v 1)) (v 2); maps (shape side (v 0) (v 1)) (v 2);
   eqT (maps (shape side (v 0) (v 1)) (v 2)) (v 3) (v 4); maps [] (v 1)].

Local Definition evaluated_equation_type side W J X m n j :=
  eqm W X (evaluate side W J X m j) (evaluate side W J X n j).
Local Definition evaluated_equation side W J X m n eq j :=
  gencoh (parameters side) (evaluated_equation_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6))
    [W; J; X; m; n; eq; j].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma evaluated_equation_typed Σ Γ side W J X m n eq j :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (shape side W J) X)) ->
  derivable Σ (j_tm Γ n (maps (shape side W J) X)) ->
  derivable Σ (j_tm Γ eq (eqT (maps (shape side W J) X) m n)) ->
  derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ (evaluated_equation side W J X m n eq j) (evaluated_equation_type side W J X m n j)).
Proof.
  intros W_type J_type X_type m_type n_type eq_type j_type.
  set (D := tel_ctx (parameters side)).
  set (C := evaluated_equation_type side (v 6) (v 5) (v 4) (v 3) (v 2) (v 0)).
  set (args := [j; eq; n; m; X; J; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  replace (evaluated_equation_type side W J X m n j) with (C[^ args]) by (destruct side; lazy; reflexivity).
  replace (evaluated_equation side W J X m n eq j) with (coh D C args) by (destruct side; lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Definition binary_post side W E X m p :=
  match side with After => binary_comp W I_ E X m p | Before => binary_comp I_ W E X m p end.

Local Definition endpoint side W X b m := pullback_cylinder_end side W X m b.

Local Lemma selected_endpoint side W X b m :
  evaluate side W I_ X m (Iend b) = endpoint side W X b m.
Proof.
  unfold evaluate, endpoint, pullback_cylinder_end, at_end.
  destruct side; cbn [gap_at the_I I_at I_0 I_1].
  all: replace (if b then Iend true else Iend false) with (Iend b) by (now destruct b).
  all: reflexivity.
Qed.

Local Lemma post_endpoint_type side W E X b m p :
  cylinder_post_endpoint_type side W I_ E X m p (Iend b) =
    eqm W X (endpoint side W X b (binary_post side W E X m p))
      (thenm W E X (endpoint side W E b m) p).
Proof.
  unfold cylinder_post_endpoint_type.
  change (eqm W X
    (evaluate side W I_ X (CylinderPostcomposition.post side W I_ E X m p) (Iend b))
    (thenm W E X (evaluate side W I_ E m (Iend b)) p) =
    eqm W X (endpoint side W X b (binary_post side W E X m p))
      (thenm W E X (endpoint side W E b m) p)).
  rewrite !selected_endpoint.
  destruct side; reflexivity.
Qed.

Local Lemma endpoint_typed Σ Γ side W X m b :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) X)) ->
  derivable Σ (j_tm Γ (endpoint side W X b m) (mapT W X)).
Proof.
  intros registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  destruct (arrow_at_end_typed Σ Γ (cylinder_before side W) (cylinder_after side W) X [] m b
    registry formed typed) as [_ typed_end].
  unfold arr_end in typed_end. rewrite arrow_endpoint_map_shape in typed_end.
  now destruct side.
Qed.

Definition cylinder_endpoint_projection_type side W E X m p b target :=
  eqm W X (thenm W E X (endpoint side W E b m) p) target.

Definition cylinder_endpoint_projection side W E X m p n eq b target beta :=
  let post := binary_post side W E X m p in
  let B := endpoint side W X b post in
  let C := thenm W E X (endpoint side W E b m) p in
  let D := endpoint side W X b n in
  let first := cylinder_post_endpoint side W I_ E X m p (Iend b) in
  let second := evaluated_equation side W I_ X post n eq (Iend b) in
  let projection := unary_map_span W X B C D first second in
  unary_map_span W X D C target (reverse_map_equality W X C D projection) beta.

Theorem cylinder_endpoint_projection_typed Σ Γ side W E X m p n eq b target beta :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ n (maps (cylinder_inputs side W) X)) ->
  derivable Σ (j_tm Γ eq (eqT (maps (cylinder_inputs side W) X) (binary_post side W E X m p) n)) ->
  derivable Σ (j_tm Γ target (mapT W X)) ->
  derivable Σ (j_tm Γ beta (eqm W X (endpoint side W X b n) target)) ->
  derivable Σ (j_tm Γ (cylinder_endpoint_projection side W E X m p n eq b target beta)
    (cylinder_endpoint_projection_type side W E X m p b target)).
Proof.
  intros registry W_type E_type X_type m_type p_type n_type eq_type target_type beta_type.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ W_type)) as (I_type & ends & _).
  pose proof (ends b) as end_type.
  assert (input_type : Forall (fun Y => derivable Σ (j_tm Γ Y star)) (cylinder_inputs side W)).
  { destruct side; cbn [cylinder_inputs cylinder_before cylinder_after]; now repeat constructor. }
  pose proof (endpoint_typed Σ Γ side W E m b registry m_type) as m_end.
  pose proof (endpoint_typed Σ Γ side W X n b registry n_type) as n_end.
  pose proof (thenm_typed Σ Γ W E X _ p W_type E_type X_type m_end p_type) as projected_end.
  assert (post_type : derivable Σ (j_tm Γ (binary_post side W E X m p) (maps (cylinder_inputs side W) X))).
  { destruct side; exact (planar_postcomposition_typed Σ Γ _ E X m p registry input_type E_type X_type m_type p_type). }
  pose proof (endpoint_typed Σ Γ side W X _ b registry post_type) as post_end.
  assert (first : derivable Σ (j_tm Γ (cylinder_post_endpoint side W I_ E X m p (Iend b))
    (eqm W X (endpoint side W X b (binary_post side W E X m p)) (thenm W E X (endpoint side W E b m) p)))).
  { rewrite <- post_endpoint_type.
    assert (m_shape : derivable Σ (j_tm Γ m (maps (CylinderPostcomposition.shape side W I_) E)))
      by (destruct side; exact m_type).
    exact (cylinder_post_endpoint_typed Σ Γ side W I_ E X m p (Iend b)
      W_type I_type E_type X_type m_shape p_type end_type). }
  assert (second : derivable Σ (j_tm Γ (evaluated_equation side W I_ X (binary_post side W E X m p) n eq (Iend b))
    (eqm W X (endpoint side W X b (binary_post side W E X m p)) (endpoint side W X b n)))).
  { rewrite <- !selected_endpoint.
    assert (shape_side : shape side W I_ = cylinder_inputs side W) by (destruct side; reflexivity).
    rewrite <- shape_side in post_type, n_type, eq_type.
    exact (evaluated_equation_typed Σ Γ side W I_ X _ n eq (Iend b)
      W_type I_type X_type post_type n_type eq_type end_type). }
  unfold cylinder_endpoint_projection, cylinder_endpoint_projection_type. cbv zeta.
  apply unary_map_span_typed; try assumption.
  apply reverse_map_equality_typed; try assumption.
  now apply unary_map_span_typed.
Qed.
