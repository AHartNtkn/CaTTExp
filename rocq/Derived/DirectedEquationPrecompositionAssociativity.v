(* Reassociating precomposition respects the equation between the two arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  FibrationUnaryWhiskering DirectedEndpointTransportLaws DirectedPostcompositionEquality LiftArrowTransformEquations PullbackLiftTotalArrow RunSound UnaryWhiskeringEquations.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution PasteSubstitution Presupposition SelfPullDataSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConePrecompositionSubstitution DirectedFactoringPrecompositionNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Associativity.
Context (variance : sign) (side : side) (W V U X f g a b z w r : tm).
Local Definition composite := thenm W V U f g.
Local Definition flat x := thenm W U X composite x.
Local Definition pre_g x := thenm V U X g x.
Local Definition nested x := thenm W V X f (pre_g x).
Local Definition once x := pre_lift_cell variance side W U X composite a b x.
Local Definition inner x := pre_lift_cell variance side V U X g a b x.
Local Definition twice x := pre_lift_cell variance side W V X f (pre_g a) (pre_g b) (inner x).
Local Definition assoc x := assoc3 W V U X f g x.
Local Definition moved x := PullbackLiftTotalArrow.move_lift_leg variance side W X (nested a) (nested b) (flat a) (flat b)
  (assoc a) (assoc b) (twice x).
Local Definition inside := pre_lift_arrow_equation variance side V U X g a b z w r.
Local Definition shifted := pre_lift_arrow_equation variance side W V X f (pre_g a) (pre_g b) (inner z) (inner w) inside.
Local Definition moved_eq := lift_transport_arrow_equation variance side W X (nested a) (nested b) (flat a) (flat b)
  (assoc a) (assoc b) (twice z) (twice w) shifted.
Local Definition once_eq := pre_lift_arrow_equation variance side W U X composite a b z w r.
Local Definition compare x := ChiRestrictionEquation.chi_precompose_comparison variance side W V U X f g a b x.
Local Definition chain := directed_arrow_equality_chain variance side W X (flat a) (flat b).
Definition directed_equation_precomposition_associativity_type :=
  eqT (eqT (arrv variance side W X (flat a) (flat b)) (moved z) (once w))
    (chain (moved z) (moved w) (once w) moved_eq (compare w))
    (chain (moved z) (once z) (once w) (compare z) once_eq).
End Associativity.

Local Definition params variance s :=
  [star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);
   mapT (v 2) (v 3);mapT (v 2) (v 3);arrv variance s (v 2) (v 3) (v 6) (v 7);
   arrv variance s (v 2) (v 3) (v 6) (v 7);eqT (arrv variance s (v 2) (v 3) (v 6) (v 7)) (v 8) (v 9)].
Local Definition template variance s :=
  directed_equation_precomposition_associativity_type variance s (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma formed v s : derivable [] (j_ty (tel_ctx (params v s)) (template v s)).
Proof. apply (run_sound [] 50 [] _ empty_context). destruct v, s; vm_compute; reflexivity. Qed.
Local Lemma coherent v s : side_holds (s_coherent (tel_ctx (params v s)) (template v s)).
Proof. apply (coherent_b_sound 45). destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma comparison_substitution rho variance side W V U X f g a b z :
  sub rho (ChiRestrictionEquation.chi_precompose_comparison variance side W V U X f g a b z) =
  ChiRestrictionEquation.chi_precompose_comparison variance side (sub rho W) (sub rho V)
    (sub rho U) (sub rho X) (sub rho f) (sub rho g) (sub rho a) (sub rho b) (sub rho z).
Proof. unfold ChiRestrictionEquation.chi_precompose_comparison. now rewrite subst_gencoh. Qed.

Local Lemma transport_equation_substitution rho variance side W X a b A B l r z w h :
  sub rho (lift_transport_arrow_equation variance side W X a b A B l r z w h) =
  lift_transport_arrow_equation variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho A) (sub rho B) (sub rho l) (sub rho r) (sub rho z) (sub rho w) (sub rho h).
Proof.
  unfold lift_transport_arrow_equation, directed_endpoint_transport_congruence.
  rewrite subst_gencoh. cbn [sub_args List.map]. now rewrite !subst_reflT, !subst_eqm.
Qed.

Local Lemma type_substitution rho variance side W V U X f g a b z w r :
  sub_ty rho (directed_equation_precomposition_associativity_type variance side W V U X f g a b z w r) =
  directed_equation_precomposition_associativity_type variance side (sub rho W) (sub rho V) (sub rho U) (sub rho X)
    (sub rho f) (sub rho g) (sub rho a) (sub rho b) (sub rho z) (sub rho w) (sub rho r).
Proof.
  cbv beta iota zeta delta [directed_equation_precomposition_associativity_type moved_eq moved shifted inside
    compare once_eq chain once twice inner flat nested pre_g assoc composite].
  rewrite !subst_eqT, !DirectedFactoringPrecompositionNaturality.chain_substitution.
  rewrite transport_equation_substitution, !DirectedPostcompositionEquality.move_lift_leg_substitution,
    !comparison_substitution.
  rewrite !ChiRightConePrecompositionSubstitution.pre_equation_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  now rewrite !DirectedFactoringPrecompositionNaturality.arrow_type_substitution, !subst_assoc3, !subst_thenm.
Qed.

Definition directed_equation_precomposition_associativity variance side W V U X f g a b z w r :=
  coh (tel_ctx (params variance side)) (template variance side) [r;w;z;b;a;g;f;X;U;V;W].

Theorem directed_equation_precomposition_associativity_typed Σ Γ variance side W V U X f g a b z w r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W V)) -> derivable Σ (j_tm Γ g (mapT V U)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) ->
  derivable Σ (j_tm Γ z (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ w (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ r (eqT (arrv variance side U X a b) z w)) ->
  derivable Σ (j_tm Γ (directed_equation_precomposition_associativity variance side W V U X f g a b z w r)
    (directed_equation_precomposition_associativity_type variance side W V U X f g a b z w r)).
Proof.
  intros Wt Vt Ut Xt ft gt atype bt zt wt rt.
  set (args := [r;w;z;b;a;g;f;X;U;V;W]).
  pose proof (derivable_registry_extension [] Σ _ (formed variance side)) as target_type.
  replace (directed_equation_precomposition_associativity_type variance side W V U X f g a b z w r)
    with ((template variance side)[^ args]) by (unfold template, args; now rewrite type_substitution).
  unfold directed_equation_precomposition_associativity.
  apply reflexivity_apply_coherence; [exact target_type|apply coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ target_type)|].
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
