(* The cylinder of two compatible arrows in the legs of an ordinary pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BundledCylinderProjections BundledCylinderPullback
  CylinderEndpointProjection DirectedPullbackCylinder Presupposition ProductProjectionTyping
  PullbackFormation PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointProjections PullbackLiftCylinderLegs.

Section Cylinder.
Context (variance : sign) (side : side) (W E S X p t a b z w left right comparison : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition onE k := thenm W U E k e.
Local Definition onS k := thenm W U S k q.
Local Definition m := PullbackLiftCylinderLegs.leg_part variance side W E (onE a) (onE b) z 0.
Local Definition n := PullbackLiftCylinderLegs.leg_part variance side W S (onS a) (onS b) w 0.
Local Definition A := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition B := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition compat := lift_cylinder_agreement variance side W E S X (onE a) (onE b) (onS a) (onS b)
  z w p t left right comparison.

Definition pullback_arrow_cylinder := bundled_binary_pullback_cylinder A B E S X p t m n compat.

Local Definition selected endpoint := PullbackLiftCylinderEndpointProjections.chosen variance endpoint a b.
Local Definition row := PullbackLiftCylinderEndpointProjections.row.
Local Definition E_eval endpoint := PullbackLiftCylinderLegs.leg_part variance side W E (onE a) (onE b) z (row endpoint).
Local Definition S_eval endpoint := PullbackLiftCylinderLegs.leg_part variance side W S (onS a) (onS b) w (row endpoint).
Local Definition E_beta := bundled_cylinder_projection A B E S X p t m n compat true.
Local Definition S_beta := bundled_cylinder_projection A B E S X p t m n compat false.
Local Definition at_end endpoint := pullback_cylinder_end side W U pullback_arrow_cylinder endpoint.

Definition pullback_arrow_cylinder_total_endpoint endpoint :=
  cylinder_endpoint_projection side W U E pullback_arrow_cylinder e m E_beta endpoint
    (onE (selected endpoint)) (E_eval endpoint).
Definition pullback_arrow_cylinder_base_endpoint endpoint :=
  cylinder_endpoint_projection side W U S pullback_arrow_cylinder q n S_beta endpoint
    (onS (selected endpoint)) (S_eval endpoint).

Local Lemma chosen_map_shape endpoint (f : tm -> tm) :
  PullbackLiftCylinderEndpointProjections.chosen variance endpoint (f a) (f b) = f (selected endpoint).
Proof. unfold selected. destruct variance, endpoint; reflexivity. Qed.

Local Definition Y (first : bool) := if first then E else S.
Local Definition pr (first : bool) := if first then e else q.
Local Definition leg (first : bool) := if first then m else n.
Local Definition leg_beta (first : bool) := if first then E_beta else S_beta.
Definition pullback_arrow_cylinder_projection_type first :=
  eqT (maps (cylinder_inputs side W) (Y first))
    (CylinderEndpointProjection.binary_post side W U (Y first) pullback_arrow_cylinder (pr first)) (leg first).

Theorem pullback_arrow_cylinder_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv variance side W E (onE a) (onE b))) ->
  derivable Σ (j_tm Γ w (arrv variance side W S (onS a) (onS b))) ->
  derivable Σ (j_tm Γ left (eqm W X (thenm W S X (onS a) t) (thenm W E X (onE a) p))) ->
  derivable Σ (j_tm Γ right (eqm W X (thenm W S X (onS b) t) (thenm W E X (onE b) p))) ->
  derivable Σ (j_tm Γ comparison
    (PullbackLiftCylinderAgreement.arrow_agrees variance side W E S X (onE a) (onE b) (onS a) (onS b) z w p t left right)) ->
  derivable Σ (j_tm Γ pullback_arrow_cylinder (maps (cylinder_inputs side W) U)) /\
  (forall first, derivable Σ (j_tm Γ (leg_beta first) (pullback_arrow_cylinder_projection_type first))) /\
  forall endpoint,
    derivable Σ (j_tm Γ (pullback_arrow_cylinder_total_endpoint endpoint)
      (eqm W E (onE (at_end endpoint)) (onE (selected endpoint)))) /\
    derivable Σ (j_tm Γ (pullback_arrow_cylinder_base_endpoint endpoint)
      (eqm W S (onS (at_end endpoint)) (onS (selected endpoint)))).
Proof.
  intros checked Wt Et St Xt pt tt atype btype zt wt lt rt ht.
  pose proof (pull_typed Σ Γ E S X p t checked Et St Xt pt tt) as Ut.
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et atype et) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et btype et) as bEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St atype qt) as aSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St btype qt) as bSt.
  pose proof (PullbackLiftCylinderLegs.leg_formed_from_cell Σ Γ variance side W E (onE a) (onE b) z
    checked Wt Et aEt bEt zt) as m_formed.
  pose proof (PullbackLiftCylinderLegs.leg_formed_from_cell Σ Γ variance side W S (onS a) (onS b) w
    checked Wt St aSt bSt wt) as n_formed.
  pose proof (PullbackLiftCylinderAgreement.lift_cylinder_agreement_typed Σ Γ variance side W E S X
    (onE a) (onE b) (onS a) (onS b) z w p t left right comparison
    checked Wt Et St Xt aEt bEt aSt bSt zt wt pt tt lt rt ht) as compatibility.
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as [It _].
  assert (At : derivable Σ (j_tm Γ A star)) by (unfold A; destruct side; assumption).
  assert (Bt : derivable Σ (j_tm Γ B star)) by (unfold B; destruct side; assumption).
  assert (inputs : cylinder_inputs side W = [A;B]) by (unfold A,B; destruct side; reflexivity).
  pose proof (Logic.proj1 m_formed) as mt.
  pose proof (Logic.proj1 n_formed) as nt.
  rewrite inputs in mt, nt.
  rewrite PullbackLiftCylinderAgreement.agrees_binary_shape in compatibility.
  pose proof (bundled_binary_pullback_cylinder_typed Σ Γ A B E S X p t m n compat
    checked At Bt Et St Xt pt tt mt nt compatibility) as cylinder_type.
  rewrite <- inputs in cylinder_type.
  split; [exact cylinder_type|].
  pose proof (bundled_cylinder_projection_typed A B E S X p t m n compat Σ Γ true
    checked At Bt Et St Xt pt tt mt nt compatibility) as e_beta.
  pose proof (bundled_cylinder_projection_typed A B E S X p t m n compat Σ Γ false
    checked At Bt Et St Xt pt tt mt nt compatibility) as q_beta.
  pose proof (PullbackLiftCylinderEndpointProjections.bundled_projection_type_at_interval side W E S X p t m n compat true)
    as E_shape.
  pose proof (PullbackLiftCylinderEndpointProjections.bundled_projection_type_at_interval side W E S X p t m n compat false)
    as S_shape.
  fold A B in E_shape, S_shape.
  rewrite E_shape in e_beta. rewrite S_shape in q_beta.
  split.
  { intros []; assumption. }
  intro endpoint.
  pose proof (PullbackLiftCylinderEndpointProjections.oriented_endpoint Σ Γ variance side W E
    (onE a) (onE b) z endpoint m_formed) as m_end.
  pose proof (PullbackLiftCylinderEndpointProjections.oriented_endpoint Σ Γ variance side W S
    (onS a) (onS b) w endpoint n_formed) as n_end.
  rewrite <- inputs in mt, nt.
  rewrite (chosen_map_shape endpoint onE) in m_end.
  rewrite (chosen_map_shape endpoint onS) in n_end.
  assert (stop : derivable Σ (j_tm Γ (selected endpoint) (mapT W U))).
  { unfold selected. destruct variance, endpoint; assumption. }
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et stop et) as to_E.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St stop qt) as to_S.
  split.
  - exact (cylinder_endpoint_projection_typed Σ Γ side W U E pullback_arrow_cylinder e m E_beta endpoint
      (onE (selected endpoint)) (E_eval endpoint) checked Wt Ut Et cylinder_type et mt e_beta to_E m_end).
  - exact (cylinder_endpoint_projection_typed Σ Γ side W U S pullback_arrow_cylinder q n S_beta endpoint
      (onS (selected endpoint)) (S_eval endpoint) checked Wt Ut St cylinder_type qt nt q_beta to_S n_end).
Qed.
End Cylinder.
