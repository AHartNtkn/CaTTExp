(* Combining endpoint transport with the comparison for a postcomposed interval evaluation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderMoveComposition CylinderMoveCongruence CylinderMovePostcomposition
  ContractionReflexivity DirectedArrowEquality DirectedPullbackCylinder EqualityTelescopeFormation
  FibrationUnaryWhiskering Presupposition ProductProjectionTyping ResultTypeFormation SphereBridgeTyping UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition move side W X a b A B z l r :=
  mv (gap_at side) (cylinder_hom side W X) a b A B z l r.
Local Definition post_cell side W E X a b z p :=
  term (postc (Cel (view (cellT side W E a b)) z) X p).
Local Definition post_path W E X a b h p := term (postc (Cel (Hm W E a b) h) X p).
Definition cylinder_endpoint_chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Local Definition original_agreement_type side W E a b A B z w l r :=
  eqT (cellT side W E A B) (move side W E a b A B z l r) w.
Local Definition evaluated_agreement_type side W E X p a b z u v' w l r :=
  let pa := thenm W E X a p in let pb := thenm W E X b p in
  eqT (cellT side W X pa pb) (move side W X u v' pa pb w l r) (post_cell side W E X a b z p).

Definition cylinder_evaluation_postcomposition_type side W E X p a b A B w l r u v' z L R :=
  let pa := thenm W E X a p in let pb := thenm W E X b p in
  let pA := thenm W E X A p in let pB := thenm W E X B p in
  eqT (cellT side W X pA pB)
    (move side W X u v' pA pB z (cylinder_endpoint_chain W X u pa pA L (post_path W E X a A l p))
      (cylinder_endpoint_chain W X v' pb pB R (post_path W E X b B r p)))
    (post_cell side W E X A B w p).

Section Evaluation.
Context (side : side) (W E X p a b A B z w l r same u v' z' L R post_same : tm).
Local Definition pa := thenm W E X a p.
Local Definition pb := thenm W E X b p.
Local Definition pA := thenm W E X A p.
Local Definition pB := thenm W E X B p.
Local Definition lX := post_path W E X a A l p.
Local Definition rX := post_path W E X b B r p.
Local Definition move0 := move side W E a b A B z l r.
Local Definition move1 := move side W X u v' pa pb z' L R.
Local Definition step0 := move side W X u v' pA pB z'
  (cylinder_endpoint_chain W X u pa pA L lX) (cylinder_endpoint_chain W X v' pb pB R rX).
Local Definition step1 := move side W X pa pb pA pB move1 lX rX.
Local Definition step2 := move side W X pa pb pA pB (post_cell side W E X a b z p) lX rX.
Local Definition step3 := post_cell side W E X A B move0 p.
Local Definition step4 := post_cell side W E X A B w p.
Local Definition chain z0 z1 z2 h1 h2 :=
  directed_arrow_equality_chain Cocart side W X pA pB z0 z1 z2 h1 h2.
Local Definition eq0 := directed_arrow_equality_reverse Cocart side W X pA pB step1 step0
  (cylinder_move_composition side W X u v' pa pb pA pB z' L R lX rX).
Local Definition eq1 := cylinder_move_congruence side W X pa pb pA pB lX rX lX rX move1 (post_cell side W E X a b z p)
  (reflT (eqm W X pa pA) lX) (reflT (eqm W X pb pB) rX) post_same.
Local Definition eq2 := directed_arrow_equality_reverse Cocart side W X pA pB step3 step2
  (cylinder_move_postcomposition side W E X a b A B l r z p).
Local Definition eq3 := post_lift_arrow_equation Cocart side W E X p A B move0 w same.

Definition cylinder_evaluation_postcomposition :=
  chain step0 step3 step4 (chain step0 step2 step3 (chain step0 step1 step2 eq0 eq1) eq2) eq3.

Local Lemma eq_endpoints Sigma Gamma variance slot_side Y f g z0 z1 :
  derivable Sigma (j_ty Gamma (eqT (arrv variance slot_side W Y f g) z0 z1)) ->
  derivable Sigma (j_tm Gamma z0 (arrv variance slot_side W Y f g)) /\
  derivable Sigma (j_tm Gamma z1 (arrv variance slot_side W Y f g)).
Proof.
  destruct variance, slot_side; intro formed; now apply typed_cell_endpoints in formed.
Qed.

Local Lemma chain_typed Sigma Gamma z0 z1 z2 h1 h2 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma pA (mapT W X)) -> derivable Sigma (j_tm Gamma pB (mapT W X)) ->
  derivable Sigma (j_tm Gamma h1 (eqT (cellT side W X pA pB) z0 z1)) ->
  derivable Sigma (j_tm Gamma h2 (eqT (cellT side W X pA pB) z1 z2)) ->
  derivable Sigma (j_tm Gamma (chain z0 z1 z2 h1 h2) (eqT (cellT side W X pA pB) z0 z2)).
Proof.
  intros registry W_type X_type pA_type pB_type h1_type h2_type.
  destruct (eq_endpoints Sigma Gamma Cocart side X pA pB _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h1_type)))
    as [z0_type z1_type].
  destruct (eq_endpoints Sigma Gamma Cocart side X pA pB _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h2_type)))
    as [_ z2_type].
  exact (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X pA pB z0 z1 z2 h1 h2
    registry W_type X_type pA_type pB_type z0_type z1_type z2_type h1_type h2_type).
Qed.

Theorem cylinder_evaluation_postcomposition_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ z (cellT side W E a b)) -> derivable Σ (j_tm Γ w (cellT side W E A B)) ->
  derivable Σ (j_tm Γ l (eqm W E a A)) -> derivable Σ (j_tm Γ r (eqm W E b B)) ->
  derivable Σ (j_tm Γ same (original_agreement_type side W E a b A B z w l r)) ->
  derivable Σ (j_tm Γ u (mapT W X)) -> derivable Σ (j_tm Γ v' (mapT W X)) ->
  derivable Σ (j_tm Γ z' (cellT side W X u v')) ->
  derivable Σ (j_tm Γ L (eqm W X u pa)) -> derivable Σ (j_tm Γ R (eqm W X v' pb)) ->
  derivable Σ (j_tm Γ post_same (evaluated_agreement_type side W E X p a b z u v' z' L R)) ->
  derivable Σ (j_tm Γ cylinder_evaluation_postcomposition
    (cylinder_evaluation_postcomposition_type side W E X p a b A B w l r u v' z' L R)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type A_type B_type z_type w_type l_type r_type
    same_type u_type v_type z'_type L_type R_type post_same_type.
  pose proof (ProductProjectionTyping.thenm_typed Σ Γ W E X a p W_type E_type X_type a_type p_type) as pa_type.
  pose proof (ProductProjectionTyping.thenm_typed Σ Γ W E X b p W_type E_type X_type b_type p_type) as pb_type.
  pose proof (ProductProjectionTyping.thenm_typed Σ Γ W E X A p W_type E_type X_type A_type p_type) as pA_type.
  pose proof (ProductProjectionTyping.thenm_typed Σ Γ W E X B p W_type E_type X_type B_type p_type) as pB_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X a A l p registry W_type E_type X_type a_type A_type l_type p_type)
    as lX_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X b B r p registry W_type E_type X_type b_type B_type r_type p_type)
    as rX_type.
  pose proof (cylinder_move_composition_typed Σ Γ side W X u v' pa pb pA pB z' L R lX rX
    W_type X_type u_type v_type pa_type pb_type pA_type pB_type z'_type L_type R_type lX_type rX_type) as compose_type.
  destruct (eq_endpoints Σ Γ Cocart side X pA pB _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry compose_type)))
    as [step1_type step0_type].
  pose proof (directed_arrow_refl_typed Σ Γ Cocart side W X pA pB step1 registry step1_type) as step1_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ Cocart side W X pA pB step1 step0 step1 _ _
    W_type X_type pA_type pB_type step1_type step0_type step1_type compose_type step1_refl) as eq0_type.
  destruct (eq_endpoints Σ Γ Cocart side X pa pb _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry post_same_type)))
    as [move1_type post_z_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lX_type)) as left_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rX_type)) as right_formed.
  pose proof (equality_type_formation_at_last_gap Σ Γ (eqm W X pa pA) lX lX left_formed lX_type lX_type) as ll.
  pose proof (equality_type_formation_at_last_gap Σ Γ (eqm W X pb pB) rX rX right_formed rX_type rX_type) as rr.
  pose proof (refl_at_typed Σ Γ 1 (eqm W X pa pA) lX lX ll) as ll_type.
  pose proof (refl_at_typed Σ Γ 1 (eqm W X pb pB) rX rX rr) as rr_type.
  pose proof (cylinder_move_congruence_typed Σ Γ side W X pa pb pA pB lX rX lX rX move1 _
    _ _ post_same W_type X_type pa_type pb_type pA_type pB_type lX_type rX_type lX_type rX_type
    move1_type post_z_type ll_type rr_type post_same_type) as eq1_type.
  pose proof (cylinder_move_postcomposition_typed Σ Γ side W E X a b A B l r z p
    W_type E_type X_type a_type b_type A_type B_type l_type r_type z_type p_type) as post_move_type.
  destruct (eq_endpoints Σ Γ Cocart side X pA pB _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry post_move_type)))
    as [step3_type step2_type].
  pose proof (directed_arrow_refl_typed Σ Γ Cocart side W X pA pB step3 registry step3_type) as step3_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ Cocart side W X pA pB step3 step2 step3 _ _
    W_type X_type pA_type pB_type step3_type step2_type step3_type post_move_type step3_refl) as eq2_type.
  destruct (eq_endpoints Σ Γ Cocart side E A B _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry same_type)))
    as [move0_type _].
  pose proof (post_lift_arrow_equation_typed Σ Γ Cocart side W E X p A B move0 w same
    W_type E_type X_type p_type A_type B_type move0_type w_type same_type) as eq3_type.
  pose proof (chain_typed Σ Γ _ _ _ _ _ registry W_type X_type pA_type pB_type eq0_type eq1_type) as eq01.
  pose proof (chain_typed Σ Γ _ _ _ _ _ registry W_type X_type pA_type pB_type eq01 eq2_type) as eq012.
  exact (chain_typed Σ Γ _ _ _ _ _ registry W_type X_type pA_type pB_type eq012 eq3_type).
Qed.
End Evaluation.
