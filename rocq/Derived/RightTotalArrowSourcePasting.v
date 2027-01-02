(* Normalize the source endpoint through the change of the projected lift target. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition LiftArrowTransformEquations DiagonalPathComparison ProductProjectionTyping PullbackConeComparison ResidualFormation ResultTypeFormation CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms GenericTemplateInstantiation JudgmentPresentations PasteSubstitution Presupposition
  PullbackChiPrefixProjection PullbackConeBaseNaturality PullbackEndpointProjectionPasting RunSound SelfPullDataSubstitution
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import RightBaseArrowEndpointPasting ChiRightCoordinatePostcomposition RoundtripCoordinatePosting.
Import ListNotations.
Local Abbreviation v := var.

Section Source.
Context (W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta : tm).
Local Definition aq := aE.
Local Definition p_aq := thenm B V S p aq.
Local Definition form D t := thenm D U S (thenm D V U t a) q.
Local Definition associated D t := thenm D V S t aq.
Local Definition source := thenm W B S (thenm W H B f leg) p_aq.
Local Definition nested := thenm W H S f (thenm H B S leg p_aq).
Local Definition old_associated := thenm W H S f (associated H old).
Local Definition old_under := thenm W H S f (form H old).
Local Definition on_leg := thenm H B V leg p.
Local Definition on_leg_aq := thenm H V S on_leg aq.
Local Definition leg_source :=
  glue (mH H S) [thenm H B S leg p_aq; on_leg_aq; associated H old]
    [(1, 0, assoc3 H B V S leg p aq);
      (1, 2, PullbackEndpointProjectionPasting.post_path H V S aq on_leg old leg_beta)] 0 2.
Local Definition reassociate D t := pullback_chi_source_change D V U S t a aE q cmp.
Local Definition before :=
  three_endpoint_paths W S old_under old_associated nested source
    (wh W H S f (associated H old) (form H old) (reassociate H old))
    (wh W H S f (thenm H B S leg p_aq) (associated H old) leg_source)
    (assoc3 W H B S f leg p_aq).
Local Definition comma_return :=
  three_endpoint_paths W V new (thenm W H V f old) (thenm W H V f on_leg)
    (thenm W B V (thenm W H B f leg) p) coord_beta
    (wh W H V f on_leg old natural_beta) (assoc3 W H B V f leg p).
Local Definition returned :=
  post_chi_coordinate W B V S (thenm W H B f leg) p aq new comma_return.

Local Definition left_route :=
  cylinder_endpoint_chain W S source old_under (form W new) before
    (RightBaseArrowEndpointPasting.base_arrow_source_return_path W H V U S f a q old new coord_beta).
Local Definition right_route :=
  cylinder_endpoint_chain W S source (associated W new) (form W new) returned (reassociate W new).
Definition total_arrow_source_pasting_type := eqq W S source (form W new) left_route right_route.
End Source.

Local Definition parameters :=
  [star;star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4);mapT (v 4) (v 5);
   mapT (v 1) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 11);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 6) (v 11)) (v 12); mapT (v 3) (v 5);
   eqm (v 3) (v 5) (thenm (v 3) (v 4) (v 5) (v 9) (v 10)) (v 15);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 11);
   eqq (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 11) (v 17) (v 13)].
Local Definition goal :=
  total_arrow_source_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17).
Definition total_arrow_source_pasting W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta same :=
  gencoh parameters goal [W;H;B;V;U;S;f;leg;p;a;q;old;new;leg_beta;coord_beta;aE;cmp;natural_beta;same].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_typed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 55 62 _ _ frame_typed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Local Lemma source_type_substitution ρ W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta :
  sub_ty ρ (total_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta) =
  total_arrow_source_pasting_type (sub ρ W) (sub ρ H) (sub ρ B) (sub ρ V) (sub ρ U) (sub ρ S)
    (sub ρ f) (sub ρ leg) (sub ρ p) (sub ρ a) (sub ρ q) (sub ρ old) (sub ρ new)
    (sub ρ leg_beta) (sub ρ coord_beta) (sub ρ aE) (sub ρ cmp) (sub ρ natural_beta).
Proof.
  unfold total_arrow_source_pasting_type, left_route, right_route, before, returned, RightBaseArrowEndpointPasting.base_arrow_source_return_path,
    comma_return, leg_source, reassociate, old_associated, old_under, source, nested, on_leg_aq, on_leg, p_aq,
    associated, form, aq, pullback_chi_source_change, unary_map_span, cylinder_endpoint_chain, three_endpoint_paths, PullbackEndpointProjectionPasting.post_path.
  repeat first [rewrite subst_eqq | rewrite subst_glue | rewrite subst_mH |
    rewrite RoundtripCoordinatePosting.post_chi_coordinate_substitution |
    rewrite PullbackConeBaseNaturality.unary_post_path_substitution |
    rewrite reverse_map_equality_substitution | rewrite subst_wh | rewrite subst_assoc3 |
    rewrite subst_thenm | progress cbn [sub_args map]].
  reflexivity.
Qed.
Local Opaque thenm.

Theorem total_arrow_source_pasting_typed Σ Γ W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta same :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ leg (mapT H B)) ->
  derivable Σ (j_tm Γ p (mapT B V)) -> derivable Σ (j_tm Γ a (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U S)) -> derivable Σ (j_tm Γ old (mapT H V)) ->
  derivable Σ (j_tm Γ new (mapT W V)) ->
  derivable Σ (j_tm Γ leg_beta (eqm H V (thenm H B V leg p) old)) ->
  derivable Σ (j_tm Γ coord_beta (eqm W V (thenm W H V f old) new)) ->
  derivable Σ (j_tm Γ aE (mapT V S)) ->
  derivable Σ (j_tm Γ cmp (eqm V S (thenm V U S a q) aE)) ->
  derivable Σ (j_tm Γ natural_beta (eqm H V (thenm H B V leg p) old)) ->
  derivable Σ (j_tm Γ same (eqq H V (thenm H B V leg p) old natural_beta leg_beta)) ->
  derivable Σ (j_tm Γ (total_arrow_source_pasting W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta same)
    (total_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta)).
Proof.
  intros Wt Ht Bt Vt Ut St ft legt pt atype qt oldt newt lbt cbt aEt cmpt nbt same_t.
  pose proof (derivable_registry_extension [] Σ _ goal_typed) as formed.
  set (args := [W;H;B;V;U;S;f;leg;p;a;q;old;new;leg_beta;coord_beta;aE;cmp;natural_beta;same]).
  assert (instance :
    ((lower_ty (length parameters) goal)[^ rev args]) =
    total_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta aE cmp natural_beta).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal. rewrite source_type_substitution. reflexivity. }
  rewrite <- instance. unfold total_arrow_source_pasting, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
