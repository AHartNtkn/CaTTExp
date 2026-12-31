(* Canonical cylinders and their universal property for one external input. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFormation ArrowFuel ArrowMapCylinder ArrowMapShape CanonicalCylinderEvaluation
  CylinderUniqueness DirectedPullbackCylinder Presupposition ResultTypeFormation TermFormation.
Import ListNotations.

Definition unary_cylinder_part side W X a b z k :=
  arr (cylinder_before side W) (cylinder_after side W) X [] a b z k.

Definition unary_cylinder_move side W X m a b l r :=
  arrow_move (the_I (gap_at side)) (Cel (cylinder_hom side W X) m) a l b r.

Definition unary_cylinder_eval side W X m :=
  term (at_arrow (the_I (gap_at side)) (Cel (cylinder_hom side W X) m)).

Theorem unary_cylinder_eval_typed Σ Γ side W X m :
  definitions_ok Σ -> derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) X)) ->
  derivable Σ (j_tm Γ (unary_cylinder_eval side W X m)
    (cellT side W X (pullback_cylinder_end side W X m false) (pullback_cylinder_end side W X m true))).
Proof.
  intros registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  pose proof (arrow_at_arrow_typed Σ Γ (cylinder_before side W) (cylinder_after side W) X [] m
    registry formed typed) as value.
  cbv zeta in value. rewrite at_arrow_hom in value. cbn [hom_of] in value. rewrite arrow_tensor_map_shape in value.
  now destruct side.
Qed.

Lemma unary_cylinder_to_move side W X m a b l r :
  unary_cylinder_move side W X m a b l r =
  mv (gap_at side) (cylinder_hom side W X)
    (pullback_cylinder_end side W X m false) (pullback_cylinder_end side W X m true)
    a b (unary_cylinder_eval side W X m) l r.
Proof. now destruct side. Qed.

Theorem unary_canonical_cylinder_typed Sigma Gamma side W X a b z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (cellT side W X a b)) ->
  let m := unary_cylinder_part side W X a b z 0 in
  let l := unary_cylinder_part side W X a b z 1 in
  let r := unary_cylinder_part side W X a b z 2 in
  derivable Sigma (j_tm Gamma m (maps (cylinder_inputs side W) X)) /\
  derivable Sigma (j_tm Gamma l (eqm W X (pullback_cylinder_end side W X m false) a)) /\
  derivable Sigma (j_tm Gamma r (eqm W X (pullback_cylinder_end side W X m true) b)) /\
  derivable Sigma (j_tm Gamma (unary_cylinder_part side W X a b z 3)
    (eqT (cellT side W X a b) (unary_cylinder_move side W X m a b l r) z)).
Proof.
  intros registry W_type X_type a_type b_type z_type m l r.
  assert (inputs : Forall (fun Y => derivable Sigma (j_tm Gamma Y star)) [W]) by now constructor.
  destruct side.
  - destruct (directed_map_cylinder_typed Sigma Gamma [W] [] X a b z registry inputs X_type a_type b_type z_type)
      as (m_type & l_type & r_type).
    repeat split; try assumption.
    exact (canonical_cylinder_evaluation_typed Sigma Gamma [W] [] X a b z registry inputs X_type a_type b_type z_type).
  - destruct (directed_map_cylinder_typed Sigma Gamma [] [W] X a b z registry inputs X_type a_type b_type z_type)
      as (m_type & l_type & r_type).
    repeat split; try assumption.
    exact (canonical_cylinder_evaluation_typed Sigma Gamma [] [W] X a b z registry inputs X_type a_type b_type z_type).
Qed.

Definition unary_cylinder_to_center side W X a b z m l r h :=
  cylinder_to_center (cylinder_before side W) (cylinder_after side W) X a b z m l r h.

Theorem unary_cylinder_to_center_typed Sigma Gamma side W X a b z m l r h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (cellT side W X a b)) ->
  derivable Sigma (j_tm Gamma m (maps (cylinder_inputs side W) X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X (pullback_cylinder_end side W X m false) a)) ->
  derivable Sigma (j_tm Gamma r (eqm W X (pullback_cylinder_end side W X m true) b)) ->
  derivable Sigma (j_tm Gamma h (eqT (cellT side W X a b) (unary_cylinder_move side W X m a b l r) z)) ->
  derivable Sigma (j_tm Gamma (unary_cylinder_to_center side W X a b z m l r h)
    (eqT (maps (cylinder_inputs side W) X) (unary_cylinder_part side W X a b z 0) m)).
Proof.
  intros registry a_type b_type z_type m_type l_type r_type h_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry m_type)) as formed.
  destruct side.
  - exact (cylinder_to_center_typed Sigma Gamma [W] [] X a b z m l r h registry formed
      a_type b_type z_type m_type l_type r_type h_type).
  - exact (cylinder_to_center_typed Sigma Gamma [] [W] X a b z m l r h registry formed
      a_type b_type z_type m_type l_type r_type h_type).
Qed.
