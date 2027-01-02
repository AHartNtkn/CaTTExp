(* Comparing reconstructed cylinder paths suffices to compare the original equations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEquationReconstruction DirectedPullbackCylinder
  EqualityPathTransport EqualityPointElimination Presupposition ResultTypeFormation TermFormation.
From CaTTExp.Derived Require Import CylinderEquationEta.
Import ListNotations.

Section Comparison.
Context (s : side) (W X m n p q h : tm).
Local Definition T := maps (cylinder_inputs s W) X.
Local Definition A := eqT T m n.
Local Definition rp := cylinder_equation_reconstruction s W X m n p.
Local Definition rq := cylinder_equation_reconstruction s W X m n q.
Local Definition first := cylinder_equation_eta true s W X m n p.
Local Definition last := cylinder_equation_eta true s W X m n q.
Local Definition start := equality_point_transport true 2 A rp p first (eq_point_type false 2 A rq) h.
Definition cylinder_equation_comparison :=
  equality_path_rebase true 2 A p rq q start last.

Theorem cylinder_equation_comparison_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m T) -> derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ p A) -> derivable Σ (j_tm Γ q A) ->
  derivable Σ (j_tm Γ h (eqT A rp rq)) ->
  derivable Σ (j_tm Γ cylinder_equation_comparison (eqT A p q)).
Proof.
  intros registry Wt Xt mt nt pt qt ht.
  pose proof (cylinder_equation_reconstruction_typed s W X m Σ Γ n p registry Wt Xt mt nt pt) as rpt.
  pose proof (cylinder_equation_reconstruction_typed s W X m Σ Γ n q registry Wt Xt mt nt qt) as rqt.
  pose proof (cylinder_equation_eta_typed true s W X m Σ Γ n p registry Wt Xt mt nt pt) as first_t.
  pose proof (cylinder_equation_eta_typed true s W X m Σ Γ n q registry Wt Xt mt nt qt) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pt)) as A_t.
  assert (shape : forall x y, eqT A x y = cell Eq 2 A x y).
  { unfold A, T. destruct s; reflexivity. }
  rewrite shape in first_t, last_t, ht.
  assert (gap : derivable Σ (j_side (s_gap Eq 2 A))).
  { eapply derive; [apply r_side|constructor].
    unfold A, T. destruct s; split; solve [discriminate | reflexivity]. }
  pose proof (equality_point_type_formed Σ Γ false 2 A rq registry A_t gap rqt) as type_body.
  assert (cells : derivable Σ (j_side (s_cells (wk_ty 1 (eq_point_type false 2 A rq))))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (seed : derivable Σ (j_tm Γ h ((eq_point_type false 2 A rq)[^ [rp]]))).
  { now rewrite EqualityPointElimination.point_argument_type. }
  pose proof (equality_point_transport_typed Σ Γ true 2 A rp p first (eq_point_type false 2 A rq) h
    registry A_t rpt gap type_body cells seed pt first_t) as start_t.
  rewrite EqualityPointElimination.point_argument_type in start_t.
  rewrite shape.
  exact (equality_path_rebase_typed Σ Γ true 2 A p rq q start last registry A_t gap pt rqt qt start_t last_t).
Qed.
End Comparison.
