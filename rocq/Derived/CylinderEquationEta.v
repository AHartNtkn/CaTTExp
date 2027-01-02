(* The endpoint and evaluated-arrow observations reconstruct a binary cylinder path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation ConeSubstitution CylinderEquationReconstruction
  DirectedPullbackCylinder EqualityTelescopeFormation InverseResidualSubstitution PasteSubstitution
  Presupposition ProductProjectionTyping RenamingSound RenamingSyntax ResidualFormation
  ResultTypeFormation SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import BinaryEqualitySpanIdentity CylinderEquationPathFrame EqualityMapCongruence.
Import ListNotations.

Module R := CylinderEquationReconstruction.
Definition cylinder_equation_path_reconstruction (outward : bool) s W X m n p :=
  if outward then cylinder_equation_reconstruction s W X m n p
  else cylinder_equation_forward_reconstruction s W X m n p.

Section Eta.
Context (outward : bool) (s : side) (W X m : tm).
Local Definition inputs := cylinder_inputs s W.
Local Definition T := maps inputs X.
Local Definition D := equality_path_frame outward 2 T m.
Local Definition id := reflT T m.
Local Definition left := match s with After => W | Before => I_ end.
Local Definition right := match s with After => I_ | Before => W end.
Local Definition centre := R.centre s W X m.
Local Definition base :=
  if outward then R.via s W X m m id else R.evaluation_via s W X m m id.
Local Definition centre_beta := binary_equality_span_identity left right X centre m base.
Local Definition rebuilt :=
  cylinder_equation_path_reconstruction outward s (wk 2 W) (wk 2 X) (wk 2 m) (var 1) (var 0).

Definition cylinder_equation_eta n p :=
  cylinder_equation_path_elimination outward s W X m rebuilt centre_beta n p.

Local Lemma input_shape : inputs = [left;right].
Proof. unfold inputs, left, right. now destruct s. Qed.
Local Lemma rebuilt_at n p :
  rebuilt[! [p;n]] = cylinder_equation_path_reconstruction outward s W X m n p.
Proof.
  unfold rebuilt, cylinder_equation_path_reconstruction.
  destruct outward;
    rewrite ?cylinder_equation_reconstruction_substitution, ?cylinder_equation_forward_reconstruction_substitution;
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;n]).
Qed.

Theorem cylinder_equation_eta_typed Σ Γ n p :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ p (cylinder_equation_path_type outward T m n)) ->
  derivable Σ (j_tm Γ (cylinder_equation_eta n p)
    (eqT (cylinder_equation_path_type outward T m n) (cylinder_equation_path_reconstruction outward s W X m n p) p)).
Proof.
  intros registry Wt Xt mt nt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as formed.
  destruct (cylinder_equation_path_frame_typed outward s W X m Σ Γ registry mt)
    as (frame & source & target & path).
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ D x B registry frame typed) as weak.
  change (length D) with 2 in weak.
  assert (body : derivable Σ (j_tm (D ++ Γ)
    rebuilt
    (cylinder_equation_path_type outward (maps (cylinder_inputs s (wk 2 W)) (wk 2 X)) (wk 2 m) (var 1)))).
  { unfold rebuilt, D in *. destruct outward.
    - exact (cylinder_equation_reconstruction_typed s (wk 2 W) (wk 2 X) (wk 2 m) Σ (equality_path_frame true 2 T m ++ Γ) (var 1) (var 0)
        registry (weak _ _ Wt) (weak _ _ Xt) source target path).
    - exact (cylinder_equation_forward_reconstruction_typed s (wk 2 W) (wk 2 X) (wk 2 m) Σ (equality_path_frame false 2 T m ++ Γ) (var 1) (var 0)
        registry (weak _ _ Wt) (weak _ _ Xt) source target path). }
  assert (id_shape : refl_at 2 T m = id).
  { unfold id, T. rewrite input_shape. reflexivity. }
  assert (idt : derivable Σ (j_tm Γ id (eqT T m m))).
  { rewrite <- id_shape.
    assert (identical : eqT T m m = cell Eq 2 T m m) by (unfold T; rewrite input_shape; reflexivity).
    rewrite identical. apply (ContractionReflexivity.refl_at_typed Σ Γ 2 T m m).
    rewrite <- identical. exact (equality_type_formation_at_last_gap _ _ _ _ _ formed mt mt). }
  assert (base_data : derivable Σ (j_tm Γ centre T) /\ derivable Σ (j_tm Γ base (eqT T centre m))).
  { unfold base. destruct outward.
    - exact (cylinder_reconstruction_parts_typed s W X m Σ Γ m id registry Wt Xt mt mt idt).
    - exact (cylinder_forward_parts_typed s W X m Σ Γ m id registry Wt Xt mt mt idt). }
  destruct base_data as [ct bt].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & _ & _).
  assert (lt : derivable Σ (j_tm Γ left star)) by (unfold left; destruct s; assumption).
  assert (rt : derivable Σ (j_tm Γ right star)) by (unfold right; destruct s; assumption).
  unfold R.T in ct, bt. unfold R.inputs in ct, bt.
  change (derivable Σ (j_tm Γ centre T)) in ct.
  change (derivable Σ (j_tm Γ base (eqT T centre m))) in bt.
  pose proof mt as m_binary.
  unfold T in m_binary, ct, bt. rewrite input_shape in m_binary, ct, bt.
  pose proof (binary_equality_span_identity_typed left right X centre Σ Γ m base registry lt rt Xt ct m_binary bt) as center.
  assert (point : derivable Σ (j_tm Γ centre_beta ((cylinder_equation_path_motive outward s W X m rebuilt)[^ equality_path_point 2 T m]))).
  { unfold equality_path_point. rewrite cylinder_equation_path_motive_at, rebuilt_at, id_shape.
    assert (center_shape : cylinder_equation_path_reconstruction outward s W X m m id =
      OrderedTensorDirectBeta.equality_span_map inputs X centre m m base base).
    { unfold cylinder_equation_path_reconstruction, base. destruct outward; reflexivity. }
    rewrite center_shape. unfold cylinder_equation_path_type, CylinderEquationPathFrame.T, T in *.
    fold inputs. repeat rewrite input_shape. unfold centre_beta, base in *.
    assert (id_binary : id = reflT (maps [left;right] X) m).
    { unfold id, T. now rewrite input_shape. }
    unfold BinaryEqualitySpanIdentity.T in center. rewrite <- id_binary in center. destruct outward; exact center. }
  pose proof (cylinder_equation_path_elimination_typed outward s W X m Σ Γ rebuilt centre_beta n p
    registry mt nt pt body point) as result.
  now rewrite rebuilt_at in result.
Qed.
End Eta.
