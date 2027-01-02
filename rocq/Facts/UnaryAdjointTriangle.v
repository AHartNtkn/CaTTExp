(* Choose a left inverse path whose postcomposition agrees with the fixed right inverse path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DiagonalIdentitySquare
  ProductProjectionTyping SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences
  UnaryArrowTransport UnaryPostCoherentLift.

Local Opaque thenm postc glue reverse_map_equality unary_post_coherent_lift unary_post_coherent_lift_agrees.
Section Triangle.
Context (A B f g l r : tm).
Local Definition gf := thenm A B A f g.
Local Definition fg := thenm B A B g f.
Local Definition I := id_ob A.
Local Definition J := id_ob B.
Local Definition start := thenm A A B gf f.
Local Definition grouped := thenm A B B f fg.
Local Definition at_identity := thenm A B B f J.
Local Definition finish := thenm A A B I f.
Local Definition pg := wh A B B f fg J r.
Local Definition return_path := cylinder_endpoint_chain A B start grouped f (assoc3 A B A B f g f)
  (cylinder_endpoint_chain A B grouped at_identity f pg (unit_r A B f)).
Definition unary_right_triangle_at_forward :=
  cylinder_endpoint_chain A B start f finish return_path (reverse_map_equality A B finish f (unit_l A B f)).
Definition unary_adjoint_left_triangle :=
  unary_post_coherent_lift A A B f g l r gf I unary_right_triangle_at_forward.
Definition unary_adjoint_left_triangle_agreement :=
  unary_post_coherent_lift_agrees A A B f g l r gf I unary_right_triangle_at_forward.

Theorem unary_adjoint_left_triangle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ l (eqm A A gf I)) -> derivable Σ (j_tm Γ r (eqm B B fg J)) ->
  derivable Σ (j_tm Γ unary_adjoint_left_triangle (eqm A A gf I)) /\
  derivable Σ (j_tm Γ unary_adjoint_left_triangle_agreement
    (eqq A B start finish (term (postc (Cel (Hm A A gf I) unary_adjoint_left_triangle) B f))
      unary_right_triangle_at_forward)).
Proof.
  intros reg At Bt ft gt lt rt.
  pose proof (object_identity_typed _ _ _ At) as It.
  pose proof (object_identity_typed _ _ _ Bt) as Jt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as gft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Bt gt ft) as fgt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Bt gft ft) as start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Bt ft fgt) as grouped_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Bt ft Jt) as identity_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Bt It ft) as finish_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Bt Bt ft fgt Jt rt) as pg_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A B grouped at_identity f _ _ At Bt grouped_t identity_t ft pg_t
    (unit_r_typed _ _ _ _ _ At Bt ft)) as group_return.
  pose proof (cylinder_endpoint_chain_typed _ _ A B start grouped f _ _ At Bt start_t grouped_t ft
    (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Bt ft gt ft) group_return) as return_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ At Bt finish_t ft
    (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ reg At Bt ft)) as left_unit_back.
  pose proof (cylinder_endpoint_chain_typed _ _ A B start f finish _ _ At Bt start_t ft finish_t
    return_t left_unit_back) as right_t.
  exact (unary_post_coherent_lift_typed A A B f g l r gf I unary_right_triangle_at_forward Σ Γ
    reg At At Bt ft gt lt rt gft It right_t).
Qed.
End Triangle.
