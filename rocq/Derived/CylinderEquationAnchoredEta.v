(* The endpoint and evaluated-arrow observations reconstruct a binary cylinder path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation ArrowRuleSubstitution ConeSubstitution CylinderEquationAnchoredReconstruction CylinderEquationReconstruction UnaryCanonicalCylinder
  DirectedPullbackCylinder EqualityTelescopeFormation InverseResidualSubstitution PasteSubstitution
  Presupposition ProductProjectionTyping RenamingSound RenamingSyntax ResidualFormation
  ResultTypeFormation SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import BinaryEqualitySpanIdentity CylinderEquationPathFrame EqualityMapCongruence.
Import ListNotations.

Module R := CylinderEquationAnchoredReconstruction.
Local Lemma cellT_substitution rho s W X a b :
  sub_ty rho (cellT s W X a b) = cellT s (sub rho W) (sub rho X) (sub rho a) (sub rho b).
Proof. now destruct s. Qed.
Local Lemma unary_move_substitution rho s W X m a b l r :
  sub rho (unary_cylinder_move s W X m a b l r) =
  unary_cylinder_move s (sub rho W) (sub rho X) (sub rho m) (sub rho a) (sub rho b) (sub rho l) (sub rho r).
Proof.
  unfold unary_cylinder_move. rewrite ArrowRuleSubstitution.arrow_move_substitution by discriminate.
  now destruct s.
Qed.
Section Eta.
Context (s : side) (W X m a b arrow left_path right_path witness : tm).
Local Definition inputs := cylinder_inputs s W.
Local Definition T := maps inputs X.
Local Definition D := equality_path_frame false 2 T m.
Local Definition id := reflT T m.
Local Definition left := match s with After => W | Before => I_ end.
Local Definition right := match s with After => I_ | Before => W end.
Local Definition centre := unary_cylinder_part s W X a b arrow 0.
Local Definition base :=
  cylinder_anchored_to_center s W X m a b arrow left_path right_path witness m id.
Local Definition centre_beta := binary_equality_span_identity left right X centre m base.
Local Definition rebuilt :=
  cylinder_anchored_reconstruction s (wk 2 W) (wk 2 X) (wk 2 m) (wk 2 a) (wk 2 b)
    (wk 2 arrow) (wk 2 left_path) (wk 2 right_path) (wk 2 witness) (var 1) (var 0).
Definition cylinder_equation_anchored_eta n p :=
  cylinder_equation_path_elimination false s W X m rebuilt centre_beta n p.

Local Lemma input_shape : inputs = [left;right].
Proof. unfold inputs, left, right. now destruct s. Qed.
Local Lemma binary_path_type : forall n, eqT T n m = cell Eq 2 T n m.
Proof. unfold T. rewrite input_shape. reflexivity. Qed.
Local Lemma rebuilt_at n p :
  rebuilt[! [p;n]] = cylinder_anchored_reconstruction s W X m a b arrow left_path right_path witness n p.
Proof.
  unfold rebuilt. rewrite cylinder_anchored_reconstruction_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;n]).
Qed.

Theorem cylinder_equation_anchored_eta_typed Σ Γ n p :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ p (eqT T n m)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ arrow (cellT s W X a b)) ->
  derivable Σ (j_tm Γ left_path (eqm W X (R.stop s W X m false) a)) ->
  derivable Σ (j_tm Γ right_path (eqm W X (R.stop s W X m true) b)) ->
  derivable Σ (j_tm Γ witness (eqT (cellT s W X a b) (unary_cylinder_move s W X m a b left_path right_path) arrow)) ->
  derivable Σ (j_tm Γ (cylinder_equation_anchored_eta n p)
    (eqT (eqT T n m) (cylinder_anchored_reconstruction s W X m a b arrow left_path right_path witness n p) p)).
Proof.
  intros registry Wt Xt mt nt pt atype bt arrow_t lpath rpath wit.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as formed.
  destruct (cylinder_equation_path_frame_typed false s W X m Σ Γ registry mt)
    as (frame & source & target & path).
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ D x B registry frame typed) as weak.
  change (length D) with 2 in weak.
  assert (body : derivable Σ (j_tm (D ++ Γ)
    (cylinder_anchored_reconstruction s (wk 2 W) (wk 2 X) (wk 2 m) (wk 2 a) (wk 2 b)
      (wk 2 arrow) (wk 2 left_path) (wk 2 right_path) (wk 2 witness) (var 1) (var 0))
    (eqT (maps (cylinder_inputs s (wk 2 W)) (wk 2 X)) (var 1) (wk 2 m)))).
  { pose proof (weak _ _ wit) as wwit.
    pose proof (weak _ _ lpath) as wleft. pose proof (weak _ _ rpath) as wright.
    pose proof (weak _ _ arrow_t) as warrow.
    unfold wk_ty in wwit, wleft, wright, warrow.
    rewrite !ren_ty_as_sub in wwit, wleft, wright, warrow.
    rewrite subst_eqT in wwit.
    rewrite !cellT_substitution in warrow, wwit.
    rewrite unary_move_substitution in wwit.
    unfold R.stop in wleft, wright.
    rewrite !subst_eqm, !CylinderEquationReconstruction.cylinder_endpoint_substitution in wleft, wright.
    repeat rewrite <- SourceSubstitution.wk_as_sub in wleft, wright, wwit, warrow.
    rewrite <- ?(SourceSubstitution.wk_as_sub 2 m) in wwit.
    rewrite <- ?(SourceSubstitution.wk_as_sub 2 left_path) in wwit.
    rewrite <- ?(SourceSubstitution.wk_as_sub 2 right_path) in wwit.
    rewrite <- ?(SourceSubstitution.wk_as_sub 2 arrow) in wwit.
    pose proof (cylinder_anchored_reconstruction_typed s (wk 2 W) (wk 2 X) (wk 2 m) (wk 2 a) (wk 2 b)
      (wk 2 arrow) (wk 2 left_path) (wk 2 right_path) (wk 2 witness)
      Σ (D ++ Γ) (var 1) (var 0) registry (weak _ _ Wt) (weak _ _ Xt) source target path
      (weak _ _ atype) (weak _ _ bt)) as build.
    unfold R.stop, R.T, R.cylinder_anchored_reconstruction in *.
    destruct s; exact (build warrow wleft wright wwit). }
  assert (id_shape : refl_at 2 T m = id).
  { unfold id, T. rewrite input_shape. reflexivity. }
  assert (idt : derivable Σ (j_tm Γ id (eqT T m m))).
  { rewrite <- id_shape, binary_path_type. apply (ContractionReflexivity.refl_at_typed Σ Γ 2 T m m).
    rewrite <- binary_path_type. exact (equality_type_formation_at_last_gap _ _ _ _ _ formed mt mt). }
  pose proof (cylinder_anchored_to_center_typed s W X m a b arrow left_path right_path witness Σ Γ m id
    registry Wt Xt mt mt idt atype bt arrow_t lpath rpath wit) as base_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_t)) as base_type.
  apply typed_cell_endpoints in base_type as [ct _].
  pose proof base_t as center_path_t.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & _ & _).
  assert (lt : derivable Σ (j_tm Γ left star)) by (unfold left; destruct s; assumption).
  assert (rt : derivable Σ (j_tm Γ right star)) by (unfold right; destruct s; assumption).
  unfold R.T in ct, center_path_t.
  change (derivable Σ (j_tm Γ centre T)) in ct.
  change (derivable Σ (j_tm Γ base (eqT T centre m))) in center_path_t.
  pose proof mt as m_binary.
  unfold T in m_binary, ct, center_path_t. rewrite input_shape in m_binary, ct, center_path_t.
  pose proof (binary_equality_span_identity_typed left right X centre Σ Γ m base registry lt rt Xt ct m_binary center_path_t) as center.
  assert (point : derivable Σ (j_tm Γ centre_beta ((cylinder_equation_path_motive false s W X m rebuilt)[^ equality_path_point 2 T m]))).
  { unfold equality_path_point. rewrite cylinder_equation_path_motive_at, rebuilt_at, id_shape.
    change (derivable Σ (j_tm Γ centre_beta
      (eqT (eqT T m m) (OrderedTensorDirectBeta.equality_span_map inputs X centre m m base base) (reflT T m)))).
    unfold CylinderEquationPathFrame.T, T. fold inputs. repeat rewrite input_shape. exact center. }
  pose proof (cylinder_equation_path_elimination_typed false s W X m Σ Γ rebuilt centre_beta n p
    registry mt nt pt body point) as result.
  now rewrite rebuilt_at in result.
Qed.
End Eta.
