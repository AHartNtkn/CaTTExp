(* The endpoint and evaluated-arrow observations reconstruct a binary cylinder path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation ConeSubstitution CylinderEquationReconstruction
  DirectedPullbackCylinder EqualityTelescopeFormation InverseResidualSubstitution PasteSubstitution
  Presupposition ProductProjectionTyping RenamingSound RenamingSyntax ResidualFormation
  ResultTypeFormation SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import BinaryEqualitySpanIdentity EqualityMapCongruence.
Import ListNotations.

Module R := CylinderEquationReconstruction.
Section Eta.
Context (s : side) (W X m : tm).
Local Definition inputs := cylinder_inputs s W.
Local Definition T := maps inputs X.
Local Definition D := equality_path_frame false 2 T m.
Local Definition id := reflT T m.
Local Definition left := match s with After => W | Before => I_ end.
Local Definition right := match s with After => I_ | Before => W end.
Local Definition centre := R.centre s W X m.
Local Definition base := R.evaluation_via s W X m m id.
Local Definition centre_beta := binary_equality_span_identity left right X centre m base.
Local Definition motive :=
  let carrier := maps (cylinder_inputs s (wk 2 W)) (wk 2 X) in
  let path := eqT carrier (var 1) (wk 2 m) in
  eqT path (cylinder_equation_forward_reconstruction s (wk 2 W) (wk 2 X) (wk 2 m) (var 1) (var 0)) (var 0).

Definition cylinder_equation_forward_eta n p :=
  con (ordinary_motive (ePt false 2 T m)) motive centre_beta [p;n].

Local Lemma input_shape : inputs = [left;right].
Proof. unfold inputs, left, right. now destruct s. Qed.
Local Lemma binary_path_type : forall n, eqT T n m = cell Eq 2 T n m.
Proof. unfold T. rewrite input_shape. reflexivity. Qed.
Local Lemma motive_at n p :
  motive[^ [p;n]] = eqT (eqT T n m) (cylinder_equation_forward_reconstruction s W X m n p) p.
Proof.
  unfold motive. cbv zeta.
  rewrite !subst_eqT, cylinder_equation_forward_reconstruction_substitution, InverseResidualSubstitution.subst_maps.
  unfold T, inputs; destruct s; cbn [cylinder_inputs cylinder_before cylinder_after app sub_args List.map];
    repeat rewrite (SourceSubstitution.subst_args_cancel_wk [p;n]); reflexivity.
Qed.

Theorem cylinder_equation_forward_eta_typed Σ Γ n p :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ p (eqT T n m)) ->
  derivable Σ (j_tm Γ (cylinder_equation_forward_eta n p)
    (eqT (eqT T n m) (cylinder_equation_forward_reconstruction s W X m n p) p)).
Proof.
  intros registry Wt Xt mt nt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as formed.
  assert (gap : side_holds (s_gap Eq 2 T)).
  { unfold T. rewrite input_shape. split; [discriminate|apply Nat.le_refl]. }
  pose proof (equality_path_contraction Σ Γ false 2 T m formed mt gap) as contract.
  destruct (equality_telescope_formation Σ Γ false 2 T m _ _ registry contract) as [frame _].
  change (derivable Σ (j_ctx (D ++ Γ))) in frame.
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ D x B registry frame typed) as weak.
  change (length D) with 2 in weak.
  pose proof (variable_derivable Σ (D ++ Γ) 1 T frame eq_refl) as target.
  pose proof (variable_derivable Σ (D ++ Γ) 0
    (equality_path_type false 2 (wk_ty 1 T) (wk 1 m) (var 0)) frame eq_refl) as path.
  change (derivable Σ (j_tm (D ++ Γ) (var 0)
    (cell Eq 2 (wk_ty 1 (wk_ty 1 T)) (var 1) (wk 1 (wk 1 m))))) in path.
  rewrite wk_ty_plus, wk_add in path.
  change (wk_ty (1 + 1) T) with (wk_ty 2 T) in path.
  assert (shape : wk_ty 2 T = maps (cylinder_inputs s (wk 2 W)) (wk 2 X)).
  { unfold T, inputs, wk_ty. rewrite ren_ty_as_sub, InverseResidualSubstitution.subst_maps.
    destruct s; cbn [cylinder_inputs cylinder_before cylinder_after app sub_args List.map];
      now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof (weak _ _ mt) as source.
  rewrite shape in target, path, source.
  change (derivable Σ (j_tm (D ++ Γ) (var 0)
    (cell Eq 2 (maps (cylinder_inputs s (wk 2 W)) (wk 2 X)) (var 1) (wk 2 m)))) in path.
  assert (shape_path : eqT (maps (cylinder_inputs s (wk 2 W)) (wk 2 X)) (var 1) (wk 2 m) =
    cell Eq 2 (maps (cylinder_inputs s (wk 2 W)) (wk 2 X)) (var 1) (wk 2 m)).
  { destruct s; reflexivity. }
  rewrite <- shape_path in path.
  pose proof (cylinder_equation_forward_reconstruction_typed s (wk 2 W) (wk 2 X) (wk 2 m) Σ (D ++ Γ) (var 1) (var 0)
    registry (weak _ _ Wt) (weak _ _ Xt) source target path) as body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path)) as path_type.
  assert (motive_t : derivable Σ (j_ty (D ++ Γ) motive)).
  { unfold motive. exact (equality_type_formation_at_last_gap _ _ _ _ _ path_type body path). }
  assert (id_shape : refl_at 2 T m = id).
  { unfold id, T. rewrite input_shape. reflexivity. }
  assert (idt : derivable Σ (j_tm Γ id (eqT T m m))).
  { rewrite <- id_shape, binary_path_type. apply (ContractionReflexivity.refl_at_typed Σ Γ 2 T m m).
    rewrite <- binary_path_type. exact (equality_type_formation_at_last_gap _ _ _ _ _ formed mt mt). }
  destruct (cylinder_forward_parts_typed s W X m Σ Γ m id registry Wt Xt mt mt idt) as [ct bt].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & _ & _).
  assert (lt : derivable Σ (j_tm Γ left star)) by (unfold left; destruct s; assumption).
  assert (rt : derivable Σ (j_tm Γ right star)) by (unfold right; destruct s; assumption).
  unfold R.T in ct, bt. unfold R.inputs in ct, bt.
  change (derivable Σ (j_tm Γ centre T)) in ct.
  change (derivable Σ (j_tm Γ base (eqT T centre m))) in bt.
  pose proof mt as m_binary.
  unfold T in m_binary, ct, bt. rewrite input_shape in m_binary, ct, bt.
  pose proof (binary_equality_span_identity_typed left right X centre Σ Γ m base registry lt rt Xt ct m_binary bt) as center.
  assert (point : derivable Σ (j_tm Γ centre_beta (motive[^ equality_path_point 2 T m]))).
  { unfold equality_path_point. rewrite motive_at, id_shape.
    change (derivable Σ (j_tm Γ centre_beta
      (eqT (eqT T m m) (OrderedTensorDirectBeta.equality_span_map inputs X centre m m base base) (reflT T m)))).
    unfold T. rewrite input_shape. exact center. }
  assert (valid : side_holds (s_cells motive)) by (unfold motive; destruct s; discriminate).
  assert (ph : derivable Σ (j_tm Γ p (equality_path_type false 2 T m n))) by (unfold equality_path_type; now rewrite <- binary_path_type).
  pose proof (equality_path_eliminate_typed Σ Γ false 2 T m motive centre_beta n p formed mt gap motive_t
    valid point nt ph) as out.
  rewrite motive_at in out. exact out.
Qed.
End Eta.
