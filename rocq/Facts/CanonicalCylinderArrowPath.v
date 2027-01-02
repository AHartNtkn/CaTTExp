(* A path between directed arrows induces a path between their canonical cylinders. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping DirectedPullbackCylinder
  EqualityTelescopeFormation InverseResidualSubstitution Presupposition RenamingSound RenamingSyntax
  ResultTypeFormation TermFormation SourceSubstitution SquareResultCongruence TypedRenaming UnaryCanonicalCylinder.
Import ListNotations.

Section Path.
Context (s : side) (W X a b z w h : tm).
Local Definition A := cellT s W X a b.
Local Definition B := maps (cylinder_inputs s W) X.
Local Definition body := unary_cylinder_part s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (var 0) 0.
Definition canonical_cylinder_arrow_path :=
  square_result_congruence (gap_at s) A B body z w h.
Definition canonical_cylinder_arrow_path_type :=
  eqT B (unary_cylinder_part s W X a b z 0) (unary_cylinder_part s W X a b w 0).

Local Lemma body_at u :
  body[! [u]] = unary_cylinder_part s W X a b u 0.
Proof.
  unfold body, unary_cylinder_part. destruct s; cbn [cylinder_before cylinder_after sub tr_tm map].
  all: fold sub; now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem canonical_cylinder_arrow_path_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z A) -> derivable Σ (j_tm Γ w A) ->
  derivable Σ (j_tm Γ h (eqT A z w)) ->
  derivable Σ (j_tm Γ canonical_cylinder_arrow_path canonical_cylinder_arrow_path_type).
Proof.
  intros registry Wt Xt atype btype zt wt ht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry zt)) as At.
  pose proof (reflexivity_context_extend _ _ _ At) as ctx.
  pose proof (fun x C typed => weaken_typed_term_aligned Σ Γ [A] x C registry ctx typed) as weak.
  pose proof (variable_derivable Σ (A :: Γ) 0 A ctx eq_refl) as fresh.
  assert (A_shape : wk_ty 1 A = cellT s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b)).
  { unfold A, cellT, wk_ty. destruct s; reflexivity. }
  assert (B_shape : wk_ty 1 B = maps (cylinder_inputs s (wk 1 W)) (wk 1 X)).
  { unfold B, cylinder_inputs, wk_ty. destruct s; reflexivity. }
  assert (map_shape : forall f g, wk_ty 1 (mapT f g) = mapT (wk 1 f) (wk 1 g)) by reflexivity.
  rewrite A_shape in fresh.
  pose proof (weak _ _ atype) as aw.
  pose proof (weak _ _ btype) as bw.
  change (length [A]) with 1 in aw, bw.
  rewrite map_shape in aw, bw.
  destruct (unary_canonical_cylinder_typed Σ (A :: Γ) s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (var 0)
    registry (weak _ _ Wt) (weak _ _ Xt) aw bw fresh) as (body_t & _).
  rewrite <- B_shape in body_t.
  destruct (unary_canonical_cylinder_typed Σ Γ s W X a b z registry Wt Xt atype btype zt) as (bt & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry bt)) as Bt.
  assert (gap : derivable Σ (j_side (s_gap Eq (gap_at s) A))).
  { eapply derive; [apply r_side|constructor]. unfold A, cellT. destruct s; split; try discriminate; reflexivity. }
  assert (eq_shape : eqT A z w = cell Eq (gap_at s) A z w) by (unfold A, cellT; destruct s; reflexivity).
  rewrite eq_shape in ht.
  assert (identity : forall r, derivable Σ (j_tm Γ r B) -> derivable Σ (j_tm Γ (reflT B r) (eqT B r r))).
  { intros r rt. assert (shape : reflT B r = refl_at 2 B r) by (unfold B, cylinder_inputs; destruct s; reflexivity).
    rewrite shape.
    assert (type_shape : eqT B r r = cell Eq 2 B r r) by (unfold B, cylinder_inputs; destruct s; reflexivity).
    rewrite type_shape. apply (refl_at_typed Σ Γ 2 B r r).
    rewrite <- type_shape. exact (equality_type_formation_at_last_gap _ _ _ _ _ Bt rt rt). }
  pose proof (constant_result_congruence_typed Σ Γ (gap_at s) A B body z w h
    registry At Bt gap identity body_t zt wt ht) as image.
  now rewrite !body_at in image.
Qed.
End Path.
