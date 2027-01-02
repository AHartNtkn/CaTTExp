(* Evaluating the binary pullback square at a point gives the unary pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPullbackSquarePath BinaryPullbackSquareEndpointPasting BinaryPostcompositionComparisons
  BinaryPostcompositionTyping BundledCylinderPullback CanonicalCylinderEndpointNormalization CoherenceSound
  ContractionReflexivity ContractionReflexivityTyping CylinderEndpointBinaryChain CylinderEndpointProjection CylinderEndpointSpanComputation
  CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition CylinderPostcomposition EqualityTelescopeFormation
  OrderedTensorDirectBeta Presupposition ProductProjectionTyping PullbackSquareAt ResultTypeFormation.
From CaTTExp.Facts Require Import RunSound SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TensorUnit TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Section Normalize.
Context (s : side) (W J U E S X e q p t sq m j : tm).
Local Definition A := match s with After => W | Before => J end.
Local Definition B := match s with After => J | Before => W end.
Local Definition at_ Z x := CylinderEndpointProjection.evaluate s W J Z x j.
Local Definition post := CylinderPostcomposition.post s W J.
Local Definition ep := post U E m e.
Local Definition qp := post U S m q.
Local Definition l := post E X ep p.
Local Definition r := post S X qp t.
Local Definition l' := thenm W E X (thenm W U E (at_ U m) e) p.
Local Definition r' := thenm W S X (thenm W U S (at_ U m) q) t.
Local Definition beta Z Y f g :=
  cylinder_post_endpoint s W J Z Y f g j.
Local Definition to_E :=
  cylinder_endpoint_chain W X (at_ X l) (thenm W E X (at_ E ep) p) l'
    (beta E X ep p) (term (postc (Cel (Hm W E (at_ E ep) (thenm W U E (at_ U m) e))
      (beta U E m e)) X p)).
Local Definition to_S :=
  cylinder_endpoint_chain W X (at_ X r) (thenm W S X (at_ S qp) t) r'
    (beta S X qp t) (term (postc (Cel (Hm W S (at_ S qp) (thenm W U S (at_ U m) q))
      (beta U S m q)) X t)).
Local Definition actual :=
  CylinderEndpointProjection.evaluated_equation s W J X l r
    (binary_pullback_square_path A B U E S X e q p t sq m) j.
Local Definition desired :=
  cylinder_endpoint_chain W X (at_ X l) r' (at_ X r)
    (cylinder_endpoint_chain W X (at_ X l) l' r' to_E
      (pullback_square_at W U E S X (at_ U m) e q p t sq))
    (reverse_map_equality W X (at_ X r) r' to_S).
Definition binary_pullback_square_endpoint_type := eqq W X (at_ X l) (at_ X r) actual desired.
End Normalize.

Local Definition reverse_params :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 2);
   eqq (v 0) (v 1) (v 2) (v 2) (v 5) (reflT (mapT (v 0) (v 1)) (v 2));
   eqq (v 0) (v 1) (v 3) (v 2) (v 6) (unary_map_span (v 0) (v 1) (v 2) (v 3) (v 2) (v 4) (v 5))].
Local Definition reverse_template :=
  eqq (v 8) (v 7) (v 5) (v 6) (v 2) (reverse_map_equality (v 8) (v 7) (v 6) (v 5) (v 4)).
Local Definition normalize_reverse W X a b h r rv id_cmp span_cmp :=
  coh (tel_ctx reverse_params) reverse_template [span_cmp;id_cmp;rv;r;h;b;a;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma normalize_reverse_typed Σ Γ W X a b h r rv id_cmp span_cmp :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) -> derivable Σ (j_tm Γ r (eqm W X a a)) ->
  derivable Σ (j_tm Γ rv (eqm W X b a)) ->
  derivable Σ (j_tm Γ id_cmp (eqq W X a a r (reflT (mapT W X) a))) ->
  derivable Σ (j_tm Γ span_cmp (eqq W X b a rv (unary_map_span W X a b a h r))) ->
  derivable Σ (j_tm Γ (normalize_reverse W X a b h r rv id_cmp span_cmp)
    (eqq W X b a rv (reverse_map_equality W X a b h))).
Proof.
  intros Wt Xt atype bt ht rt rvt idt spant.
  assert (formed : derivable Σ (j_ty (tel_ctx reverse_params) reverse_template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). vm_compute. reflexivity. }
  unfold normalize_reverse.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 30). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Section Proofs.
Context (s : side) (W J U E S X e q p t sq m j : tm).
Local Abbreviation inputs := (CylinderPostcomposition.shape s W J).
Local Abbreviation observe_end Z x := (CylinderEndpointProjection.evaluate s W J Z x j).
Local Abbreviation ap Z x y h := (CylinderEndpointProjection.evaluated_equation s W J Z x y h j).
Local Abbreviation post := (CylinderPostcomposition.post s W J).
Local Abbreviation on_E := (post U E m e).
Local Abbreviation on_S := (post U S m q).
Local Abbreviation left := (post E X on_E p).
Local Abbreviation right := (post S X on_S t).
Local Abbreviation e_p := (thenm U E X e p).
Local Abbreviation q_t := (thenm U S X q t).
Local Abbreviation composite_e := (post U X m e_p).
Local Abbreviation composite_s := (post U X m q_t).
Local Abbreviation assoc_e := (CylinderEndpointPostcompositionCoherences.binary_assoc_at s W J U E X m e p).
Local Abbreviation assoc_s := (CylinderEndpointPostcompositionCoherences.binary_assoc_at s W J U S X m q t).
Local Abbreviation whisk := (CylinderEndpointPostcompositionCoherences.binary_whisk_eq_at s W J U X m e_p q_t sq).
Local Abbreviation binary_chain := (CylinderEndpointBinaryChain.binary_chain s W J X).
Local Abbreviation first := (binary_chain left composite_e composite_s assoc_e whisk).
Local Abbreviation rid := (reflT (maps inputs X) right).
Local Abbreviation rev := (equality_span_map inputs X right composite_s right assoc_s rid).
Local Abbreviation full := (binary_chain left composite_s right first rev).
Local Abbreviation beta Z Y f g := (cylinder_post_endpoint s W J Z Y f g j).

Local Definition after_projection Z x f := thenm W Z X (observe_end Z x) f.
Local Definition projected_end Z f g := thenm W Z X (thenm W U Z (observe_end U m) f) g.
Local Definition via Z f g := thenm W U X (observe_end U m) (thenm U Z X f g).
Local Definition posted_eq Z f g :=
  term (postc (Cel (Hm W Z (observe_end Z (post U Z m f)) (thenm W U Z (observe_end U m) f)) (beta U Z m f)) X g).

Definition binary_pullback_square_endpoint :=
  binary_pullback_square_endpoint_pasting W X
    (observe_end X left) (after_projection E on_E p) (projected_end E e p) (via E e p)
    (observe_end X composite_e) (observe_end X composite_s) (via S q t) (projected_end S q t)
    (after_projection S on_S t) (observe_end X right)
    (beta E X on_E p) (posted_eq E e p) (assoc3 W U E X (observe_end U m) e p) (beta U X m e_p)
    (wh W U X (observe_end U m) e_p q_t sq) (beta U X m q_t)
    (beta S X on_S t) (posted_eq S q t) (assoc3 W U S X (observe_end U m) q t)
    (ap X left composite_e assoc_e) (ap X composite_e composite_s whisk) (ap X right composite_s assoc_s)
    (ap X composite_s right rev) (ap X left composite_s first) (ap X left right full)
    (cylinder_endpoint_assoc s W J U E X m e p j)
    (cylinder_endpoint_whisk_eq s W J U X m e_p q_t sq j)
    (cylinder_endpoint_assoc s W J U S X m q t j)
    (normalize_reverse W X (observe_end X right) (observe_end X composite_s) (ap X right composite_s assoc_s)
      (ap X right right rid) (ap X composite_s right rev)
      (CanonicalCylinderEndpointNormalization.ap_refl s W J X right j)
      (cylinder_endpoint_span_comparison s W J X right composite_s right assoc_s rid j))
    (cylinder_endpoint_binary_chain s W J X left composite_e composite_s assoc_e whisk j)
    (cylinder_endpoint_binary_chain s W J X left composite_s right first rev j).

Local Lemma endpoint_shape :
  full = binary_pullback_square_path (A s W J) (B s W J) U E S X e q p t sq m.
Proof.
  unfold binary_pullback_square_path, BinaryPullbackSquarePath.chain,
    BinaryPullbackSquarePath.left, BinaryPullbackSquarePath.right, BinaryPullbackSquarePath.left_composite,
    BinaryPullbackSquarePath.right_composite, BinaryPullbackSquarePath.on_E, BinaryPullbackSquarePath.on_S.
  assert (post_shape : forall Y Z a f, post Y Z a f = binary_comp (A s W J) (B s W J) Y Z a f).
  { intros. destruct s; reflexivity. }
  rewrite !post_shape.
  assert (chain_shape : binary_chain = BundledCylinderPullback.binary_eq_chain (A s W J) (B s W J) X).
  { now destruct s. }
  rewrite chain_shape.
  destruct s; reflexivity.
Qed.

Local Lemma eval_shape : CylinderPostcomposition.eval = CylinderEndpointProjection.evaluate.
Proof. reflexivity. Qed.

Local Lemma assoc_shape Z f g :
  cylinder_endpoint_assoc_type s W J U Z X m f g j =
  eqq W X (observe_end X (post Z X (post U Z m f) g))
    (observe_end X (post U X m (thenm U Z X f g)))
    (ap X (post Z X (post U Z m f) g) (post U X m (thenm U Z X f g))
      (CylinderEndpointPostcompositionCoherences.binary_assoc_at s W J U Z X m f g))
    (BinaryPullbackSquareEndpointPasting.route_e W X
      (observe_end X (post Z X (post U Z m f) g)) (after_projection Z (post U Z m f) g)
      (projected_end Z f g) (via Z f g) (observe_end X (post U X m (thenm U Z X f g)))
      (beta Z X (post U Z m f) g) (posted_eq Z f g) (assoc3 W U Z X (observe_end U m) f g)
      (beta U X m (thenm U Z X f g))).
Proof.
  cbv beta iota zeta delta [cylinder_endpoint_assoc_type
    CylinderEndpointPostcompositionCoherences.eval CylinderEndpointPostcompositionCoherences.post
    CylinderEndpointPostcompositionCoherences.ap CylinderEndpointPostcompositionCoherences.chain
    CylinderEndpointPostcompositionCoherences.endpoint CylinderEndpointPostcompositionCoherences.post_eq
    CylinderEndpointPostcompositionCoherences.reverse].
  unfold BinaryPullbackSquareEndpointPasting.route_e, after_projection, projected_end, via, posted_eq.
  now rewrite eval_shape.
Qed.

Local Lemma whisk_shape :
  cylinder_endpoint_whisk_eq_type s W J U X m e_p q_t sq j =
  eqq W X (observe_end X composite_e) (observe_end X composite_s)
    (ap X composite_e composite_s whisk)
    (BinaryPullbackSquareEndpointPasting.route_square W X (via E e p)
      (observe_end X composite_e) (observe_end X composite_s) (via S q t)
      (beta U X m e_p) (wh W U X (observe_end U m) e_p q_t sq) (beta U X m q_t)).
Proof.
  cbv beta iota zeta delta [cylinder_endpoint_whisk_eq_type
    CylinderEndpointPostcompositionCoherences.eval CylinderEndpointPostcompositionCoherences.post
    CylinderEndpointPostcompositionCoherences.ap CylinderEndpointPostcompositionCoherences.chain
    CylinderEndpointPostcompositionCoherences.endpoint CylinderEndpointPostcompositionCoherences.reverse].
  unfold BinaryPullbackSquareEndpointPasting.route_square, via.
  now rewrite eval_shape.
Qed.

Local Opaque thenm cylinder_endpoint_chain reverse_map_equality assoc3
  CylinderEndpointProjection.evaluated_equation CylinderEndpointProjection.evaluate.
Theorem binary_pullback_square_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X e_p q_t)) ->
  derivable Σ (j_tm Γ m (maps inputs U)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ binary_pullback_square_endpoint
    (binary_pullback_square_endpoint_type s W J U E S X e q p t sq m j)).
Proof.
  intros registry Wt Jt Ut Et St Xt et qt pt tt sqt mt jt.
  assert (post_t : forall Y Z x f, derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
    derivable Σ (j_tm Γ x (maps inputs Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
    derivable Σ (j_tm Γ (post Y Z x f) (maps inputs Z))).
  { intros. destruct s; apply binary_postcomposition_typed; assumption. }
  pose proof (post_t U E m e Ut Et mt et) as mE.
  pose proof (post_t U S m q Ut St mt qt) as mS.
  pose proof (post_t E X on_E p Et Xt mE pt) as left_t.
  pose proof (post_t S X on_S t St Xt mS tt) as right_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as e_pt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt qt tt) as q_tt.
  pose proof (post_t U X m e_p Ut Xt mt e_pt) as ep_t.
  pose proof (post_t U X m q_t Ut Xt mt q_tt) as qt_t.
  assert (assoc_et : derivable Σ (j_tm Γ assoc_e (eqT (maps inputs X) left composite_e))).
  { destruct s; apply binary_assoc_typed; assumption. }
  assert (assoc_st : derivable Σ (j_tm Γ assoc_s (eqT (maps inputs X) right composite_s))).
  { destruct s; apply binary_assoc_typed; assumption. }
  assert (whisk_t : derivable Σ (j_tm Γ whisk (eqT (maps inputs X) composite_e composite_s))).
  { destruct s; apply binary_whisk_equation_typed; assumption. }
  assert (refl_t : forall Z x, derivable Σ (j_tm Γ x (maps inputs Z)) ->
    derivable Σ (j_tm Γ (reflT (maps inputs Z) x) (eqT (maps inputs Z) x x))).
  { intros Z x xt. apply (refl_at_typed Σ Γ (length inputs) _ x x).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry xt)) xt xt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_t)) as shape.
  pose proof (equality_span_map_typed Σ Γ inputs X right composite_s right assoc_s rid registry
    shape right_t qt_t right_t assoc_st (refl_t X right right_t)) as rev_t.
  assert (first_t : derivable Σ (j_tm Γ first (eqT (maps inputs X) left composite_s))).
  { destruct s; apply BundledCylinderPullback.binary_eq_chain_typed; assumption. }
  assert (full_t : derivable Σ (j_tm Γ full (eqT (maps inputs X) left right))).
  { destruct s; apply BundledCylinderPullback.binary_eq_chain_typed; assumption. }
  pose proof (fun Z x y g Zt xt yt gt =>
    CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J Z x y g j Wt Jt Zt xt yt gt jt) as observe.
  assert (eval_t : forall Z x, derivable Σ (j_tm Γ Z star) -> derivable Σ (j_tm Γ x (maps inputs Z)) ->
    derivable Σ (j_tm Γ (observe_end Z x) (mapT W Z))).
  { intros Z x Zt xt.
    pose proof (observe Z x x _ Zt xt xt (refl_t Z x xt)) as eqt.
    exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry eqt)))). }
  pose proof (eval_t U m Ut mt) as at_m.
  pose proof (eval_t E on_E Et mE) as at_mE.
  pose proof (eval_t S on_S St mS) as at_mS.
  pose proof (eval_t X left Xt left_t) as at_l.
  pose proof (eval_t X right Xt right_t) as at_r.
  pose proof (eval_t X composite_e Xt ep_t) as at_ep.
  pose proof (eval_t X composite_s Xt qt_t) as at_qt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt at_mE pt) as left_nested_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt at_mS tt) as right_nested_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et at_m et) as e_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St at_m qt) as s_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt e_map pt) as left_flat_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt s_map tt) as right_flat_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt at_m e_pt) as e_composite.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt at_m q_tt) as s_composite.
  pose proof (fun Y Z x f Yt Zt xt ft =>
    cylinder_post_endpoint_typed Σ Γ s W J Y Z x f j Wt Jt Yt Zt xt ft jt) as beta_t.
  pose proof (sphere_post_equation_typed Σ Γ W E X (observe_end E on_E) _ _ p registry Wt Et Xt at_mE e_map
    (beta_t U E m e Ut Et mt et) pt) as posted_e.
  pose proof (sphere_post_equation_typed Σ Γ W S X (observe_end S on_S) _ _ t registry Wt St Xt at_mS s_map
    (beta_t U S m q Ut St mt qt) tt) as posted_s.
  pose proof (assoc3_typed Σ Γ W U E X (observe_end U m) e p Wt Ut Et Xt at_m et pt) as assoc_e_at.
  pose proof (assoc3_typed Σ Γ W U S X (observe_end U m) q t Wt Ut St Xt at_m qt tt) as assoc_s_at.
  pose proof (wh_typed Σ Γ W U X (observe_end U m) e_p q_t sq registry Wt Ut Xt at_m e_pt q_tt sqt) as sq_at.
  pose proof (observe X left composite_e assoc_e Xt left_t ep_t assoc_et) as eval_e.
  pose proof (observe X right composite_s assoc_s Xt right_t qt_t assoc_st) as eval_s.
  pose proof (observe X composite_e composite_s whisk Xt ep_t qt_t whisk_t) as eval_square.
  pose proof (observe X composite_s right rev Xt qt_t right_t rev_t) as eval_rev.
  pose proof (observe X left composite_s first Xt left_t qt_t first_t) as eval_first.
  pose proof (observe X left right full Xt left_t right_t full_t) as eval_full.
  pose proof (observe X right right rid Xt right_t right_t (refl_t X right right_t)) as eval_id.
  pose proof (CanonicalCylinderEndpointNormalization.ap_refl_typed Σ Γ s W J X right j Wt Jt Xt right_t jt) as id_cmp.
  pose proof (cylinder_endpoint_span_comparison_typed Σ Γ s W J X right composite_s right assoc_s rid j
    registry Wt Jt Xt right_t qt_t right_t assoc_st (refl_t X right right_t) jt) as span_cmp.
  pose proof (normalize_reverse_typed Σ Γ W X (observe_end X right) (observe_end X composite_s) _ _ _ _ _
    Wt Xt at_r at_qt eval_s eval_id eval_rev id_cmp span_cmp) as rev_cmp.
  pose proof (cylinder_endpoint_assoc_typed Σ Γ s W J U E X m e p j Wt Jt Ut Et Xt mt et pt jt) as e_cmp.
  pose proof (cylinder_endpoint_assoc_typed Σ Γ s W J U S X m q t j Wt Jt Ut St Xt mt qt tt jt) as s_cmp.
  pose proof (cylinder_endpoint_whisk_eq_typed Σ Γ s W J U X m e_p q_t sq j Wt Jt Ut Xt mt e_pt q_tt sqt jt) as sq_cmp.
  pose proof (cylinder_endpoint_binary_chain_typed s W J X left composite_e composite_s assoc_e whisk j Σ Γ
    registry Wt Jt Xt left_t ep_t qt_t assoc_et whisk_t jt) as first_cmp.
  pose proof (cylinder_endpoint_binary_chain_typed s W J X left composite_s right first rev j Σ Γ
    registry Wt Jt Xt left_t qt_t right_t first_t rev_t jt) as full_cmp.
  unfold binary_pullback_square_endpoint_type, actual.
  rewrite <- endpoint_shape.
  refine (binary_pullback_square_endpoint_pasting_typed Σ Γ W X
    (observe_end X left) (after_projection E on_E p) (projected_end E e p) (via E e p)
    (observe_end X composite_e) (observe_end X composite_s) (via S q t) (projected_end S q t)
    (after_projection S on_S t) (observe_end X right)
    (beta E X on_E p) (posted_eq E e p) (assoc3 W U E X (observe_end U m) e p) (beta U X m e_p)
    (wh W U X (observe_end U m) e_p q_t sq) (beta U X m q_t)
    (beta S X on_S t) (posted_eq S q t) (assoc3 W U S X (observe_end U m) q t)
    (ap X left composite_e assoc_e) (ap X composite_e composite_s whisk) (ap X right composite_s assoc_s)
    (ap X composite_s right rev) (ap X left composite_s first) (ap X left right full)
    (cylinder_endpoint_assoc s W J U E X m e p j)
    (cylinder_endpoint_whisk_eq s W J U X m e_p q_t sq j)
    (cylinder_endpoint_assoc s W J U S X m q t j)
    (normalize_reverse W X (observe_end X right) (observe_end X composite_s) (ap X right composite_s assoc_s)
      (ap X right right rid) (ap X composite_s right rev)
      (CanonicalCylinderEndpointNormalization.ap_refl s W J X right j)
      (cylinder_endpoint_span_comparison s W J X right composite_s right assoc_s rid j))
    (cylinder_endpoint_binary_chain s W J X left composite_e composite_s assoc_e whisk j)
    (cylinder_endpoint_binary_chain s W J X left composite_s right first rev j)
    Wt Xt at_l left_nested_t left_flat_t e_composite at_ep at_qt s_composite right_flat_t right_nested_t at_r
    (beta_t E X on_E p Et Xt mE pt) posted_e assoc_e_at (beta_t U X m e_p Ut Xt mt e_pt)
    sq_at (beta_t U X m q_t Ut Xt mt q_tt) (beta_t S X on_S t St Xt mS tt) posted_s assoc_s_at
    eval_e eval_square eval_s eval_rev eval_first eval_full _ _ _ _ _ _).
  - now rewrite assoc_shape in e_cmp.
  - now rewrite whisk_shape in sq_cmp.
  - now rewrite assoc_shape in s_cmp.
  - exact rev_cmp.
  - exact first_cmp.
  - exact full_cmp.
Qed.
End Proofs.
