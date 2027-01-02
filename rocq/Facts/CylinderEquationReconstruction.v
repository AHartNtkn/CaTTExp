(* Reconstruct a binary equality from its projected endpoint paths and evaluated arrow comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ConeSubstitution NamedTermSubstitution
  OrderedTensorEtaEndpoint PasteSubstitution SelfPullDataSubstitution SourceSubstitution SubstitutionContractions.
From CaTTExp.Facts Require Import ArrowIntervalFormation ContractionReflexivity ContractionReflexivityTyping
  CylinderEndpointProjection CylinderEquationEvaluation CylinderUniqueness DirectedPullbackCylinder
  EqualityTelescopeFormation EqualityPathTransport OrderedTensorDirectBeta Presupposition ProductProjectionTyping
  ResidualFormation ResultTypeFormation TermFormation.
Import ListNotations.

Definition cylinder_left_inputs s (W : tm) := match s with After => [W] | Before => [] end.
Definition cylinder_right_inputs s (W : tm) := match s with After => [] | Before => [W] end.
Section Reconstruction.
Context (s : side) (W X m : tm).
Local Definition inputs := cylinder_inputs s W.
Local Definition T := maps inputs X.
Local Definition H := arr_hom (cylinder_left_inputs s W) (cylinder_right_inputs s W) X [].
Local Definition I := the_I (gap_at s).
Local Definition endpoint (b : bool) := term (at_end I b (Cel H m)).
Local Definition arrow := term (at_arrow I (Cel H m)).
Local Definition reverse n path := equality_span_map inputs X m n m path (reflT T m).
Definition cylinder_forward_boundary n path which :=
  CylinderEndpointProjection.evaluated_equation s W I_ X n m path (Iend which).
Definition cylinder_forward_comparison n path :=
  cylinder_equation_evaluation s W I_ X n m path (Iend false) (Iend true) Iarr.
Definition cylinder_reconstruction_boundary n path which :=
  cylinder_forward_boundary n (reverse n path) which.
Definition cylinder_reconstruction_comparison n path :=
  cylinder_forward_comparison n (reverse n path).
Local Definition centre :=
  arr (cylinder_left_inputs s W) (cylinder_right_inputs s W) X [] (endpoint false) (endpoint true) arrow 0.
Local Definition evaluation_via n path :=
  cylinder_to_center (cylinder_left_inputs s W) (cylinder_right_inputs s W) X
    (endpoint false) (endpoint true) arrow n (cylinder_forward_boundary n path false)
    (cylinder_forward_boundary n path true) (cylinder_forward_comparison n path).
Local Definition via n path := evaluation_via n (reverse n path).
Definition cylinder_equation_reconstruction n path :=
  equality_span_map inputs X centre m n (via m (reflT T m)) (via n path).

Local Lemma refl_shape : eqT T m m = cell Eq 2 T m m.
Proof. unfold T, inputs. destruct s; reflexivity. Qed.
Local Lemma refl_term : reflT T m = refl_at 2 T m.
Proof. unfold T, inputs. destruct s; reflexivity. Qed.

Theorem cylinder_forward_parts_typed Σ Γ n path :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ path (eqT T n m)) ->
  derivable Σ (j_tm Γ centre T) /\ derivable Σ (j_tm Γ (evaluation_via n path) (eqT T centre n)).
Proof.
  intros registry Wt Xt mt nt pt.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & ends & Iarr_t).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (input_shape : inputs = CylinderEndpointProjection.shape s W I_).
  { unfold inputs. now destruct s. }
  pose proof nt as n_eval. pose proof mt as m_eval. pose proof pt as e_eval.
  unfold T in n_eval, m_eval, e_eval. rewrite input_shape in n_eval, m_eval, e_eval.
  assert (data : derivable Σ (j_tm Γ (cylinder_forward_boundary n path false)
      (arr_part (cylinder_left_inputs s W) (cylinder_right_inputs s W) X []
        (endpoint false) (endpoint true) arrow 1 n (var 0) (var 0))) /\
    derivable Σ (j_tm Γ (cylinder_forward_boundary n path true)
      (arr_part (cylinder_left_inputs s W) (cylinder_right_inputs s W) X []
        (endpoint false) (endpoint true) arrow 2 n (var 0) (var 0))) /\
    derivable Σ (j_tm Γ (cylinder_forward_comparison n path)
      (arr_part (cylinder_left_inputs s W) (cylinder_right_inputs s W) X []
        (endpoint false) (endpoint true) arrow 3 n
        (cylinder_forward_boundary n path false) (cylinder_forward_boundary n path true)))).
  { unfold cylinder_forward_boundary, cylinder_forward_comparison, endpoint, arrow, H, I in *.
    unfold T, inputs in *.
    split; [|split].
    - destruct s; exact (CylinderEndpointProjection.evaluated_equation_typed _ _ _ _ _ _ _ _ _ _ Wt It Xt n_eval m_eval e_eval (ends false)).
    - destruct s; exact (CylinderEndpointProjection.evaluated_equation_typed _ _ _ _ _ _ _ _ _ _ Wt It Xt n_eval m_eval e_eval (ends true)).
    - destruct s; exact (cylinder_equation_evaluation_typed _ _ _ _ _ _ _ _ _ _ _ _ Wt It Xt n_eval m_eval e_eval (ends false) (ends true) Iarr_t). }
  destruct data as (start_t & finish_t & compare_t).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry start_t)) as start_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry finish_t)) as finish_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare_t)) as compare_type.
  apply typed_cell_endpoints in start_type as [_ start].
  apply typed_cell_endpoints in finish_type as [_ finish].
  apply typed_cell_endpoints in compare_type as [_ arrow_t].
  assert (via_t : derivable Σ (j_tm Γ (evaluation_via n path) (eqT T centre n))).
  { unfold evaluation_via, T, inputs, centre, endpoint, arrow, H, I in *.
    destruct s; exact (cylinder_to_center_typed _ _ _ _ _ _ _ _ _ _ _ _
      registry Tt start finish arrow_t nt start_t finish_t compare_t). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry via_t)) as via_type.
  apply typed_cell_endpoints in via_type as [centre_t _]. exact (conj centre_t via_t).
Qed.

Theorem cylinder_reconstruction_parts_typed Σ Γ n path :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ path (eqT T m n)) ->
  derivable Σ (j_tm Γ centre T) /\ derivable Σ (j_tm Γ (via n path) (eqT T centre n)).
Proof.
  intros registry Wt Xt mt nt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (id : derivable Σ (j_tm Γ (reflT T m) (eqT T m m))).
  { rewrite refl_term, refl_shape. apply (refl_at_typed Σ Γ 2 T m m).
    rewrite <- refl_shape. exact (equality_type_formation_at_last_gap _ _ _ _ _ Tt mt mt). }
  pose proof (equality_span_map_typed Σ Γ inputs X m n m path (reflT T m) registry Tt mt nt mt pt id) as reversed.
  exact (cylinder_forward_parts_typed Σ Γ n (reverse n path) registry Wt Xt mt nt reversed).
Qed.

Definition cylinder_equation_forward_reconstruction n path :=
  equality_span_map inputs X centre n m (evaluation_via n path) (evaluation_via m (reflT T m)).

Theorem cylinder_equation_forward_reconstruction_typed Σ Γ n path :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ path (eqT T n m)) ->
  derivable Σ (j_tm Γ (cylinder_equation_forward_reconstruction n path) (eqT T n m)).
Proof.
  intros registry Wt Xt mt nt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (id : derivable Σ (j_tm Γ (reflT T m) (eqT T m m))).
  { rewrite refl_term, refl_shape. apply (refl_at_typed Σ Γ 2 T m m).
    rewrite <- refl_shape. exact (equality_type_formation_at_last_gap _ _ _ _ _ Tt mt mt). }
  destruct (cylinder_forward_parts_typed Σ Γ m (reflT T m) registry Wt Xt mt mt id) as [centre_t final].
  destruct (cylinder_forward_parts_typed Σ Γ n path registry Wt Xt mt nt pt) as [_ first].
  exact (equality_span_map_typed Σ Γ inputs X centre n m _ _ registry Tt centre_t nt mt first final).
Qed.

Theorem cylinder_equation_reconstruction_typed Σ Γ n path :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) -> derivable Σ (j_tm Γ path (eqT T m n)) ->
  derivable Σ (j_tm Γ (cylinder_equation_reconstruction n path) (eqT T m n)).
Proof.
  intros registry Wt Xt mt nt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Tt.
  assert (id : derivable Σ (j_tm Γ (reflT T m) (eqT T m m))).
  { rewrite refl_term, refl_shape. apply (refl_at_typed Σ Γ 2 T m m).
    rewrite <- refl_shape. exact (equality_type_formation_at_last_gap _ _ _ _ _ Tt mt mt). }
  destruct (cylinder_reconstruction_parts_typed Σ Γ m (reflT T m) registry Wt Xt mt mt id) as [centre_t first].
  destruct (cylinder_reconstruction_parts_typed Σ Γ n path registry Wt Xt mt nt pt) as [_ second].
  exact (equality_span_map_typed Σ Γ inputs X centre m n _ _ registry Tt centre_t mt nt first second).
Qed.
End Reconstruction.

Local Lemma cylinder_endpoint_substitution rho s W X m which :
  sub rho (endpoint s W X m which) = endpoint s (sub rho W) (sub rho X) (sub rho m) which.
Proof.
  unfold endpoint.
  pose proof (f_equal term (at_end_substitution rho (I s) which (H s W X) m ltac:(discriminate))) as image.
  destruct s; exact image.
Qed.

Local Lemma cylinder_arrow_substitution rho s W X m :
  sub rho (arrow s W X m) = arrow s (sub rho W) (sub rho X) (sub rho m).
Proof.
  unfold arrow.
  pose proof (f_equal term (at_arrow_substitution rho (I s) (H s W X) m ltac:(discriminate))) as image.
  destruct s; exact image.
Qed.

Local Lemma reconstruction_reverse_substitution rho s W X m n path :
  sub rho (reverse s W X m n path) =
  reverse s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof.
  unfold reverse, T, inputs.
  rewrite OrderedTensorEtaEndpoint.equality_span_substitution, subst_reflT.
  destruct s; reflexivity.
Qed.

Local Lemma forward_boundary_substitution rho s W X m n path which :
  sub rho (cylinder_forward_boundary s W X m n path which) =
  cylinder_forward_boundary s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path) which.
Proof.
  unfold cylinder_forward_boundary, CylinderEndpointProjection.evaluated_equation.
  rewrite subst_gencoh. cbn [sub_args List.map].
  now destruct which.
Qed.

Local Lemma forward_comparison_substitution rho s W X m n path :
  sub rho (cylinder_forward_comparison s W X m n path) =
  cylinder_forward_comparison s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof.
  unfold cylinder_forward_comparison, cylinder_equation_evaluation.
  rewrite subst_gencoh. cbn [sub_args List.map].
  reflexivity.
Qed.

Local Lemma evaluation_via_substitution rho s W X m n path :
  sub rho (evaluation_via s W X m n path) = evaluation_via s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof.
  unfold evaluation_via, cylinder_to_center, CylinderUniqueness.cylinder_equality_motive.
  rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient,
    subst_reflT.
  cbn [sub_args List.map].
  rewrite !forward_boundary_substitution, forward_comparison_substitution.
  unfold CylinderUniqueness.cylinder_center, CylinderUniqueness.cylinder_type.
  cbn [sub tr_tm tr_motive tr_tel].
  rewrite !cylinder_endpoint_substitution, !cylinder_arrow_substitution.
  destruct s; reflexivity.
Qed.

Local Lemma reconstruction_via_substitution rho s W X m n path :
  sub rho (via s W X m n path) = via s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof. unfold via. now rewrite evaluation_via_substitution, reconstruction_reverse_substitution. Qed.

Lemma cylinder_equation_reconstruction_substitution rho s W X m n path :
  sub rho (cylinder_equation_reconstruction s W X m n path) =
  cylinder_equation_reconstruction s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof.
  unfold cylinder_equation_reconstruction.
  rewrite OrderedTensorEtaEndpoint.equality_span_substitution, !reconstruction_via_substitution, subst_reflT.
  unfold centre, inputs, T.
  cbn [sub tr_tm].
  rewrite !cylinder_endpoint_substitution, cylinder_arrow_substitution.
  destruct s; reflexivity.
Qed.

Lemma cylinder_equation_forward_reconstruction_substitution rho s W X m n path :
  sub rho (cylinder_equation_forward_reconstruction s W X m n path) =
  cylinder_equation_forward_reconstruction s (sub rho W) (sub rho X) (sub rho m) (sub rho n) (sub rho path).
Proof.
  unfold cylinder_equation_forward_reconstruction.
  rewrite OrderedTensorEtaEndpoint.equality_span_substitution, !evaluation_via_substitution, subst_reflT.
  unfold centre, inputs, T.
  cbn [sub tr_tm].
  rewrite !cylinder_endpoint_substitution, cylinder_arrow_substitution.
  destruct s; reflexivity.
Qed.
