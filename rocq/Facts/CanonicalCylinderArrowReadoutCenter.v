(* The canonical-cylinder directed readout has the prescribed value at reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderArrowPathEndpoint CanonicalCylinderEndpointNormalization
  CoherenceSound CompleteSubstitution ContractionReflexivityTyping CylinderEndpointConjugationCancellation CylinderEndpointProjection
  CylinderEndpointSpanComputation CylinderEquationEvaluation CylinderEvaluationPostcomposition CylinderEvaluationRebase
  CylinderPostcomposition DirectedArrowEquality DirectedPullbackCylinder Presupposition PullbackConeComparison
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition T s W J X := maps (CylinderEndpointProjection.shape s W J) X.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition at_ := CylinderEndpointProjection.evaluate.
Local Definition chain := cylinder_endpoint_chain.
Local Definition interval s W J X m i j arrow :=
  term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X m)).

Section Endpoint.
Context (s : side) (W J X m g delta i a l : tm).
Local Definition r := reflT (T s W J X) m.
Local Definition endpoint_start := at_ s W J X m i.
Local Definition chosen := ap s W J X m m g i.
Local Definition identity := ap s W J X m m r i.
Local Definition wanted := chain W X endpoint_start a endpoint_start l (reverse_map_equality W X endpoint_start a l).
Definition canonical_cylinder_arrow_endpoint_center :=
  PullbackConeComparison.square_chain W X endpoint_start endpoint_start chosen identity wanted
    (CylinderEndpointSpanComputation.ap_higher s W J X m m g r delta i)
    (PullbackConeComparison.square_chain W X endpoint_start endpoint_start identity (reflT (mapT W X) endpoint_start) wanted
      (CanonicalCylinderEndpointNormalization.ap_refl s W J X m i)
      (CanonicalCylinderArrowPathEndpoint.center_fill W X endpoint_start a l)).
Definition canonical_cylinder_arrow_endpoint_center_type :=
  eqq W X endpoint_start endpoint_start chosen wanted.
End Endpoint.

Section Center.
Context (s : side) (W J X m i j arrow g a b z l r h e0 e1 : tm).
Local Definition start := at_ s W J X m i.
Local Definition finish := at_ s W J X m j.
Local Definition source := interval s W J X m i j arrow.
Local Definition left := ap s W J X m m g i.
Local Definition right := ap s W J X m m g j.
Local Definition d := cylinder_equation_evaluation s W J X m m g i j arrow.
Local Definition move := mv (gap_at s) (cylinder_hom s W X) start finish a b source l r.
Definition canonical_cylinder_arrow_readout_center :=
  cylinder_evaluation_rebase s W X start finish start finish a b source source z left right l r d h l r
    (cylinder_endpoint_conjugation_cancellation W X start start a left l l e0)
    (cylinder_endpoint_conjugation_cancellation W X finish finish b right r r e1).
Definition canonical_cylinder_arrow_readout_center_type :=
  eqT (eqT (cellT s W X a b) move z) canonical_cylinder_arrow_readout_center
    (directed_arrow_equality_chain Cocart s W X a b move z z h (reflT (cellT s W X a b) z)).
End Center.



Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma comparison_type_formed Σ Γ s W J X m i j arrow g a b z l r h e0 e1 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (T s W J X)) -> derivable Σ (j_tm Γ i (maps [] J)) ->
  derivable Σ (j_tm Γ j (maps [] J)) -> derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ g (eqT (T s W J X) m m)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X (at_ s W J X m i) a)) ->
  derivable Σ (j_tm Γ r (eqm W X (at_ s W J X m j) b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b)
    (mv (gap_at s) (cylinder_hom s W X) (at_ s W J X m i) (at_ s W J X m j) a b
      (interval s W J X m i j arrow) l r) z)) ->
  derivable Σ (j_tm Γ e0 (canonical_cylinder_arrow_endpoint_center_type s W J X m g i a l)) ->
  derivable Σ (j_tm Γ e1 (canonical_cylinder_arrow_endpoint_center_type s W J X m g j b r)) ->
  derivable Σ (j_ty Γ (canonical_cylinder_arrow_readout_center_type s W J X m i j arrow g a b z l r h e0 e1)).
Proof.
  intros registry Wt Jt Xt mt it jt art gt atype btype zt lt rt ht e0t e1t.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m m g i Wt Jt Xt mt mt gt it) as left_t.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X m m g j Wt Jt Xt mt mt gt jt) as right_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_t)) as left_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_t)) as right_type.
  unfold CylinderEndpointProjection.evaluated_equation_type in *.
  apply typed_cell_endpoints in left_type as [start_t _].
  apply typed_cell_endpoints in right_type as [end_t _].
  pose proof (cylinder_equation_evaluation_typed Σ Γ s W J X m m g i j arrow Wt Jt Xt mt mt gt it jt art) as d.
  unfold cylinder_equation_evaluation_type in d.
  assert (move_shape : forall a0 b0 a1 b1 z0 l0 r0,
    mv (gap_at s) (hom_of (CylinderPostcomposition.cyl s W J X m)) a0 b0 a1 b1 z0 l0 r0 =
    mv (gap_at s) (cylinder_hom s W X) a0 b0 a1 b1 z0 l0 r0)
    by (destruct s; reflexivity).
  rewrite move_shape in d.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry d)) as d_type.
  assert (source_t : derivable Σ (j_tm Γ (interval s W J X m i j arrow)
    (cellT s W X (at_ s W J X m i) (at_ s W J X m j)))).
  { destruct s; exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ d_type)). }
  pose proof (cylinder_endpoint_conjugation_cancellation_typed Σ Γ W X _ _ a _ l l e0
    Wt Xt start_t start_t atype left_t lt lt e0t) as left_aligned.
  pose proof (cylinder_endpoint_conjugation_cancellation_typed Σ Γ W X _ _ b _ r r e1
    Wt Xt end_t end_t btype right_t rt rt e1t) as right_aligned.
  pose proof (cylinder_evaluation_rebase_typed Σ Γ s W X _ _ _ _ a b _ _ z _ _ l r _ h l r _ _
    registry Wt Xt start_t end_t start_t end_t atype btype source_t source_t zt left_t right_t lt rt d ht lt rt
    left_aligned right_aligned) as readout_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ht)) as h_type.
  assert (move_t : derivable Σ (j_tm Γ
    (mv (gap_at s) (cylinder_hom s W X) (at_ s W J X m i) (at_ s W J X m j) a b
      (interval s W J X m i j arrow) l r) (cellT s W X a b))).
  { destruct s; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ h_type)). }
  pose proof (directed_arrow_equality_chain_typed Σ Γ Cocart s W X a b _ z z h _
    registry Wt Xt atype btype move_t zt zt ht
    (directed_arrow_refl_typed Σ Γ Cocart s W X a b z registry zt)) as rest_t.
  unfold canonical_cylinder_arrow_readout_center_type.
  destruct s; eapply derive; [apply r_cell | | apply r_cell |].
  all: constructor; [exact h_type|constructor; [exact readout_t | constructor; [exact rest_t|]]].
  all: constructor; [eapply derive; [apply r_side; split; [discriminate|reflexivity]|constructor]|constructor].
Qed.

Local Definition params s :=
  let B := T s (v 0) (v 1) (v 2) in
  let a := at_ s (v 0) (v 1) (v 2) (v 3) (v 4) in
  let b := at_ s (v 0) (v 1) (v 2) (v 3) (v 5) in
  let z := interval s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) in
  let E0 := canonical_cylinder_arrow_endpoint_center_type s (v 0) (v 1) (v 2) (v 3) (v 7) (v 4) (v 9) (v 12) in
  let E1 := canonical_cylinder_arrow_endpoint_center_type s (v 0) (v 1) (v 2) (v 3) (v 7) (v 5) (v 10) (v 13) in
  [star;star;star;B;maps [] (v 1);maps [] (v 1);cell To 0 (maps [] (v 1)) (v 4) (v 5);
    eqT B (v 3) (v 3);eqT (eqT B (v 3) (v 3)) (v 7) (reflT B (v 3));
    mapT (v 0) (v 2);mapT (v 0) (v 2);cellT s (v 0) (v 2) (v 9) (v 10);
    eqm (v 0) (v 2) a (v 9);eqm (v 0) (v 2) b (v 10);
    eqT (cellT s (v 0) (v 2) (v 9) (v 10))
      (mv (gap_at s) (cylinder_hom s (v 0) (v 2)) a b (v 9) (v 10) z (v 12) (v 13)) (v 11);
    E0; E1;
    eqT E0 (v 15) (canonical_cylinder_arrow_endpoint_center s (v 0) (v 1) (v 2) (v 3) (v 7) (v 8) (v 4) (v 9) (v 12));
    eqT E1 (v 16) (canonical_cylinder_arrow_endpoint_center s (v 0) (v 1) (v 2) (v 3) (v 7) (v 8) (v 5) (v 10) (v 13))].

Local Definition comparison_template s :=
  canonical_cylinder_arrow_readout_center_type s (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12)
    (v 11) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2).

Local Lemma comparison_template_formed s :
  derivable [] (j_ty (tel_ctx (params s)) (comparison_template s)).
Proof.
  set (D := tel_ctx (params s)).
  assert (ctx : derivable [] (j_ctx D)).
  { apply (run_sound [] 65 [] _ empty_context).
    destruct s; vm_compute; reflexivity. }
  unfold comparison_template.
  eapply comparison_type_formed.
  1: constructor.
  all: apply (run_at_sound [] 65 10 D _ ctx); destruct s; vm_compute; reflexivity.
Qed.

Local Lemma comparison_template_instance s W J X m i j arrow g delta a b z l r h e0 e1 f0 f1 :
  (comparison_template s)[^ [f1;f0;e1;e0;h;r;l;z;b;a;delta;g;arrow;j;i;m;X;J;W]] =
  canonical_cylinder_arrow_readout_center_type s W J X m i j arrow g a b z l r h e0 e1.
Proof.
  destruct s.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Definition canonical_cylinder_arrow_readout_center_comparison s W J X m i j arrow g delta a b z l r h e0 e1 f0 f1 :=
  coh (tel_ctx (params s)) (comparison_template s)
    [f1;f0;e1;e0;h;r;l;z;b;a;delta;g;arrow;j;i;m;X;J;W].

Theorem canonical_cylinder_arrow_readout_center_comparison_typed Σ Γ
  s W J X m i j arrow g delta a b z l r h e0 e1 f0 f1 :
  let B := T s W J X in let start := at_ s W J X m i in let finish := at_ s W J X m j in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ g (eqT B m m)) -> derivable Σ (j_tm Γ delta (eqT (eqT B m m) g (reflT B m))) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X start a)) -> derivable Σ (j_tm Γ r (eqm W X finish b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b)
    (mv (gap_at s) (cylinder_hom s W X) start finish a b (interval s W J X m i j arrow) l r) z)) ->
  derivable Σ (j_tm Γ e0 (canonical_cylinder_arrow_endpoint_center_type s W J X m g i a l)) ->
  derivable Σ (j_tm Γ e1 (canonical_cylinder_arrow_endpoint_center_type s W J X m g j b r)) ->
  derivable Σ (j_tm Γ f0 (eqT (canonical_cylinder_arrow_endpoint_center_type s W J X m g i a l)
    e0 (canonical_cylinder_arrow_endpoint_center s W J X m g delta i a l))) ->
  derivable Σ (j_tm Γ f1 (eqT (canonical_cylinder_arrow_endpoint_center_type s W J X m g j b r)
    e1 (canonical_cylinder_arrow_endpoint_center s W J X m g delta j b r))) ->
  derivable Σ (j_tm Γ (canonical_cylinder_arrow_readout_center_comparison s W J X m i j arrow g delta a b z l r h e0 e1 f0 f1)
    (canonical_cylinder_arrow_readout_center_type s W J X m i j arrow g a b z l r h e0 e1)).
Proof.
  intros B start finish Wt Jt Xt mt it jt arrow_t gt dt atype btype zt lt rt ht e0t e1t f0t f1t.
  set (D := tel_ctx (params s)).
  set (C := comparison_template s).
  set (args := [f1;f0;e1;e0;h;r;l;z;b;a;delta;g;arrow;j;i;m;X;J;W]).
  pose proof (derivable_registry_extension [] Σ _ (comparison_template_formed s)) as formed.
  change (derivable Σ (j_ty D C)) in formed.
  rewrite <- (comparison_template_instance s W J X m i j arrow g delta a b z l r h e0 e1 f0 f1).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 70). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    apply arguments_ext_iff. split; [|abstract (destruct s; exact f1t)].
    apply arguments_ext_iff. split; [|abstract (destruct s; exact f0t)].
    apply arguments_ext_iff. split; [|first [exact e1t | destruct s; exact e1t]].
    apply arguments_ext_iff. split; [|first [exact e0t | destruct s; exact e0t]].
    apply arguments_ext_iff. split; [|first [exact ht | destruct s; exact ht]].
    apply arguments_ext_iff. split; [|first [exact rt | destruct s; exact rt]].
    apply arguments_ext_iff. split; [|first [exact lt | destruct s; exact lt]].
    apply arguments_ext_iff. split; [|exact zt].
    apply arguments_ext_iff. split; [|exact btype].
    apply arguments_ext_iff. split; [|exact atype].
    apply arguments_ext_iff. split; [|first [exact dt | destruct s; exact dt]].
    apply arguments_ext_iff. split; [|first [exact gt | destruct s; exact gt]].
    apply arguments_ext_iff. split; [|exact arrow_t].
    apply arguments_ext_iff. split; [|exact jt].
    apply arguments_ext_iff. split; [|exact it].
    apply arguments_ext_iff. split; [|first [exact mt | destruct s; exact mt]].
    apply arguments_ext_iff. split; [|exact Xt].
    apply arguments_ext_iff. split; [|exact Jt].
    apply arguments_ext_iff. split; [|exact Wt].
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
