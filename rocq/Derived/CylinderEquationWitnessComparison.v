(* A comparison of the native arrow-contraction witnesses gives a cylinder equation comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution InverseResidualSubstitution ContractionReflexivityTyping ContractionReflexivity CylinderEquationReconstruction
  DirectedPullbackCylinder EqualityTelescopeFormation OrderedTensorDirectBeta OrderedTensorEtaEndpoint
  Presupposition ResultTypeFormation SourceSubstitution RenamingSound RenamingSyntax TypedRenaming.
From CaTTExp.Derived Require Import CylinderEquationComparison FixedTypePathCongruence.
Import ListNotations.

Module R := CylinderEquationReconstruction.
Section Comparison.
Context (s : side) (W X m n p q witness : tm).
Local Definition inputs := cylinder_inputs s W.
Local Definition T := maps inputs X.
Local Definition k := R.centre s W X m.
Local Definition id := reflT T m.
Local Definition start := R.via s W X m m id.
Local Definition l := R.via s W X m n p.
Local Definition r := R.via s W X m n q.
Local Definition A := eqT T k n.
Local Definition B := eqT T m n.
Local Definition F :=
  equality_span_map (map (wk 1) inputs) (wk 1 X) (wk 1 k) (wk 1 m) (wk 1 n) (wk 1 start) (var 0).
Local Definition r1 := cylinder_equation_reconstruction s W X m n p.
Local Definition identity := reflT B r1.
Definition cylinder_equation_witness_comparison :=
  cylinder_equation_comparison s W X m n p q (fixed_type_path_congruence 2 A B F l r witness identity).

Local Lemma function_at h :
  F[! [h]] = equality_span_map inputs X k m n start h.
Proof.
  unfold F. rewrite OrderedTensorEtaEndpoint.equality_span_substitution, map_map.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [h]).
  rewrite (map_ext (fun t => (wk 1 t)[! [h]]) (fun t => t)), map_id.
  - reflexivity.
  - intro t. exact (SourceSubstitution.subst_args_cancel_wk [h] t).
Qed.

Theorem cylinder_equation_witness_comparison_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ p B) -> derivable Σ (j_tm Γ q B) ->
  derivable Σ (j_tm Γ witness (eqT A l r)) ->
  derivable Σ (j_tm Γ cylinder_equation_witness_comparison (eqT B p q)).
Proof.
  intros registry Wt Xt mt nt pt qt wt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pt)) as Bt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (binary_shape : forall x y, eqT T x y = cell Eq 2 T x y).
  { unfold T, inputs. destruct s; reflexivity. }
  assert (id_t : derivable Σ (j_tm Γ id (eqT T m m))).
  { unfold id. replace (reflT T m) with (refl_at 2 T m) by (unfold T, inputs; destruct s; reflexivity).
    rewrite binary_shape. apply (refl_at_typed Σ Γ 2 T m m).
    rewrite <- binary_shape. exact (equality_type_formation_at_last_gap _ _ _ _ _ Tt mt mt). }
  destruct (cylinder_reconstruction_parts_typed s W X m Σ Γ m id registry Wt Xt mt mt id_t) as [kt start_t].
  destruct (cylinder_reconstruction_parts_typed s W X m Σ Γ n p registry Wt Xt mt nt pt) as [_ lt].
  destruct (cylinder_reconstruction_parts_typed s W X m Σ Γ n q registry Wt Xt mt nt qt) as [_ rt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lt)) as At.
  assert (gap : side_holds (s_gap Eq 2 A)).
  { unfold A. rewrite binary_shape. split; [discriminate|reflexivity]. }
  assert (shape : forall a b, eqT A a b = cell Eq 2 A a b).
  { unfold A. rewrite binary_shape. reflexivity. }
  assert (frame : derivable Σ (j_ctx (A :: Γ))) by now apply ContractionReflexivityTyping.reflexivity_context_extend.
  pose proof (fun x C typed => weaken_typed_term_aligned Σ Γ [A] x C registry frame typed) as weak.
  pose proof (variable_derivable Σ (A :: Γ) 0 A frame eq_refl) as h_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (weak _ _ mt))) as map_w.
  assert (map_shape : wk_ty 1 T = maps (map (wk 1) inputs) (wk 1 X)).
  { unfold T. reflexivity. }
  assert (path_shape : forall x y, wk_ty 1 (eqT T x y) =
    eqT (maps (map (wk 1) inputs) (wk 1 X)) (wk 1 x) (wk 1 y)).
  { intros x y. unfold wk_ty, T. rewrite ren_ty_as_sub, subst_eqT, InverseResidualSubstitution.subst_maps.
    unfold inputs. destruct s; cbn [cylinder_inputs cylinder_before cylinder_after app sub_args map];
      repeat rewrite <- SourceSubstitution.wk_as_sub; reflexivity. }
  assert (body : derivable Σ (j_tm (A :: Γ) F (wk_ty 1 B))).
  { pose proof (weak _ _ start_t) as beta_w.
    unfold F, B in *. unfold A in h_t.
    change (derivable Σ (j_ty (A :: Γ) (wk_ty 1 T))) in map_w.
    rewrite map_shape in map_w.
    rewrite !path_shape in beta_w, h_t |- *.
    exact (equality_span_map_typed Σ (A :: Γ) (map (wk 1) inputs) (wk 1 X) (wk 1 k) (wk 1 m) (wk 1 n)
      (wk 1 start) (var 0) registry map_w (weak _ _ kt) (weak _ _ mt) (weak _ _ nt) beta_w h_t). }
  pose proof (cylinder_equation_reconstruction_typed s W X m Σ Γ n p registry Wt Xt mt nt pt) as r1t.
  assert (idt : derivable Σ (j_tm Γ identity (eqT B (F[! [l]]) (F[! [l]])))).
  { rewrite function_at. change (derivable Σ (j_tm Γ identity (eqT B r1 r1))).
    unfold identity. replace (reflT B r1) with (refl_at 2 B r1)
      by (unfold B; rewrite binary_shape; reflexivity).
    assert (shape_B : eqT B r1 r1 = cell Eq 2 B r1 r1) by (unfold B; rewrite binary_shape; reflexivity).
    rewrite shape_B. apply (refl_at_typed Σ Γ 2 B r1 r1).
    rewrite <- shape_B. exact (equality_type_formation_at_last_gap _ _ _ _ _ Bt r1t r1t). }
  assert (valid : side_holds (s_cells (wk_ty 1 (FixedTypePathCongruence.family B F l))))
    by (unfold FixedTypePathCongruence.family; discriminate).
  rewrite shape in wt.
  pose proof (fixed_type_path_congruence_typed 2 A B F l Σ Γ r witness identity
    registry At Bt gap lt rt wt body idt valid) as compared.
  unfold FixedTypePathCongruence.image in compared. rewrite !function_at in compared.
  exact (cylinder_equation_comparison_typed s W X m n p q _ Σ Γ registry Wt Xt mt nt pt qt compared).
Qed.
End Comparison.
