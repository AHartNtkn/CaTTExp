(* Normalize the source endpoint for the return of a right cone's base arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition LiftArrowTransformEquations DiagonalPathComparison ProductProjectionTyping PullbackConeComparison ResidualFormation ResultTypeFormation CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms GenericTemplateInstantiation JudgmentPresentations PasteSubstitution Presupposition
  PullbackConeBaseNaturality PullbackEndpointProjectionPasting RunSound SelfPullDataSubstitution
  SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiPostMapPasting ChiRightCoordinatePostcomposition RoundtripCoordinatePosting.
Import ListNotations.
Local Abbreviation v := var.

Section Source.
Context (W H B V U S f leg p a q old new leg_beta coord_beta : tm).
Local Definition aq := thenm V U S a q.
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
Local Definition reassociate D t :=
  reverse_map_equality D S (form D t) (associated D t) (assoc3 D V U S t a q).
Local Definition before :=
  three_endpoint_paths W S old_under old_associated nested source
    (wh W H S f (associated H old) (form H old) (reassociate H old))
    (wh W H S f (thenm H B S leg p_aq) (associated H old) leg_source)
    (assoc3 W H B S f leg p_aq).
Local Definition comma_return :=
  three_endpoint_paths W V new (thenm W H V f old) (thenm W H V f on_leg)
    (thenm W B V (thenm W H B f leg) p) coord_beta
    (wh W H V f on_leg old leg_beta) (assoc3 W H B V f leg p).
Local Definition returned :=
  post_chi_coordinate W B V S (thenm W H B f leg) p aq new comma_return.

Definition base_arrow_source_return_path :=
  post_chi_coordinate W H U S f (thenm H V U old a) q (thenm W V U new a)
    (post_chi_coordinate W H V U f old a new coord_beta).

Local Definition left_route :=
  cylinder_endpoint_chain W S source old_under (form W new) before base_arrow_source_return_path.
Local Definition right_route :=
  cylinder_endpoint_chain W S source (associated W new) (form W new) returned (reassociate W new).
Definition base_arrow_source_pasting_type := eqq W S source (form W new) left_route right_route.
End Source.

Local Definition parameters :=
  [star;star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4);mapT (v 4) (v 5);
   mapT (v 1) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 11);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 6) (v 11)) (v 12)].
Local Definition goal :=
  base_arrow_source_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11) (v 12) (v 13) (v 14).
Definition base_arrow_source_pasting W H B V U S f leg p a q old new leg_beta coord_beta :=
  gencoh parameters goal [W;H;B;V;U;S;f;leg;p;a;q;old;new;leg_beta;coord_beta].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_typed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 55 62 _ _ frame_typed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Local Lemma source_type_substitution ρ W H B V U S f leg p a q old new leg_beta coord_beta :
  sub_ty ρ (base_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta) =
  base_arrow_source_pasting_type (sub ρ W) (sub ρ H) (sub ρ B) (sub ρ V) (sub ρ U) (sub ρ S)
    (sub ρ f) (sub ρ leg) (sub ρ p) (sub ρ a) (sub ρ q) (sub ρ old) (sub ρ new)
    (sub ρ leg_beta) (sub ρ coord_beta).
Proof.
  unfold base_arrow_source_pasting_type, left_route, right_route, before, returned, base_arrow_source_return_path,
    comma_return, leg_source, reassociate, old_associated, old_under, source, nested, on_leg_aq, on_leg, p_aq,
    associated, form, aq, cylinder_endpoint_chain, three_endpoint_paths, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq.
  rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !RoundtripCoordinatePosting.post_chi_coordinate_substitution.
  rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !subst_wh, !reverse_map_equality_substitution, !subst_assoc3.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite subst_assoc3, PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm.
Qed.
Local Opaque thenm.

Theorem base_arrow_source_pasting_typed Σ Γ W H B V U S f leg p a q old new leg_beta coord_beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ leg (mapT H B)) ->
  derivable Σ (j_tm Γ p (mapT B V)) -> derivable Σ (j_tm Γ a (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U S)) -> derivable Σ (j_tm Γ old (mapT H V)) ->
  derivable Σ (j_tm Γ new (mapT W V)) ->
  derivable Σ (j_tm Γ leg_beta (eqm H V (thenm H B V leg p) old)) ->
  derivable Σ (j_tm Γ coord_beta (eqm W V (thenm W H V f old) new)) ->
  derivable Σ (j_tm Γ (base_arrow_source_pasting W H B V U S f leg p a q old new leg_beta coord_beta)
    (base_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta)).
Proof.
  intros Wt Ht Bt Vt Ut St ft legt pt atype qt oldt newt lbt cbt.
  pose proof (derivable_registry_extension [] Σ _ goal_typed) as formed.
  set (args := [W;H;B;V;U;S;f;leg;p;a;q;old;new;leg_beta;coord_beta]).
  assert (instance :
    ((lower_ty (length parameters) goal)[^ rev args]) =
    base_arrow_source_pasting_type W H B V U S f leg p a q old new leg_beta coord_beta).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal. rewrite source_type_substitution. reflexivity. }
  rewrite <- instance. unfold base_arrow_source_pasting, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Module Target.
Section Target.
Context (W H B S f leg p source target beta ret : tm).
Local Definition flat := thenm W B S (thenm W H B f leg) p.
Local Definition carried := thenm H B S leg p.
Local Definition nested := thenm W H S f carried.
Local Definition old := thenm W H S f source.
Local Definition along := assoc3 W H B S f leg p.
Local Definition whisk := wh W H S f carried source beta.
Local Definition keep D x := reflT (mapT D S) x.
Local Definition before :=
  three_endpoint_paths W S old old nested flat (wh W H S f source source (keep H source)) whisk along.
Local Definition returned :=
  three_endpoint_paths W S target old nested flat ret whisk along.
Local Definition left := cylinder_endpoint_chain W S flat old target before ret.
Local Definition right := cylinder_endpoint_chain W S flat target target returned (keep W target).

Definition base_arrow_target_pasting_type := eqq W S flat target left right.
End Target.

Local Definition parameters :=
  [star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);
   mapT (v 1) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 7)) (v 8)].
Local Definition goal :=
  base_arrow_target_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10).
Definition base_arrow_target_pasting W H B S f leg p source target beta ret :=
  gencoh parameters goal [W;H;B;S;f;leg;p;source;target;beta;ret].

Theorem base_arrow_target_pasting_typed Σ Γ W H B S f leg p source target beta ret :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ f (mapT W H)) ->
  derivable Σ (j_tm Γ leg (mapT H B)) -> derivable Σ (j_tm Γ p (mapT B S)) ->
  derivable Σ (j_tm Γ source (mapT H S)) -> derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ beta (eqm H S (thenm H B S leg p) source)) ->
  derivable Σ (j_tm Γ ret (eqm W S (thenm W H S f source) target)) ->
  derivable Σ (j_tm Γ (base_arrow_target_pasting W H B S f leg p source target beta ret)
    (base_arrow_target_pasting_type W H B S f leg p source target beta ret)).
Proof.
  intros Wt Ht Bt St ft legt pt source_t target_t bt rt.
  set (D := tel_ctx parameters).
  set (C := lower_ty 11 goal).
  set (args := [ret;beta;target;source;p;leg;f;S;B;H;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 54 [] _ empty). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 36); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
End Target.

Module Replace.
Section Replace.
Context (W X a b c fixed raw normalized suffix normalization comparison : tm).
Local Definition before := cylinder_endpoint_chain W X a b c normalized suffix.
Local Definition after := cylinder_endpoint_chain W X a b c raw suffix.
Local Definition reversed := reverse_path_comparison W X a b raw normalized normalization.
Local Definition replace_edge :=
  chi_map_paste_congruence W X a b c normalized raw suffix suffix reversed
    (reflT (eqm W X b c) suffix).
Definition replace_endpoint_prefix :=
  PullbackConeComparison.square_chain W X a c fixed before after comparison replace_edge.

Theorem replace_endpoint_prefix_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ normalization (eqq W X a b raw normalized)) ->
  derivable Σ (j_tm Γ suffix (eqm W X b c)) ->
  derivable Σ (j_tm Γ comparison (eqq W X a c fixed before)) ->
  derivable Σ (j_tm Γ replace_endpoint_prefix (eqq W X a c fixed after)).
Proof.
  intros registry Wt Xt nt st ct.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry nt)) as nt_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ nt_type) as (ab & raw_t & normalized_t & _).
  apply typed_cell_endpoints in ab as [at_ bt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ct)) as ct_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ ct_type) as (ac & fixed_t & before_t & _).
  apply typed_cell_endpoints in ac as [_ c_type].
  pose proof (reverse_path_comparison_typed Σ Γ W X a b raw normalized normalization Wt Xt at_ bt raw_t normalized_t nt) as reversed_t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W X b c suffix registry st) as suffix_refl.
  pose proof (chi_map_paste_congruence_typed Σ Γ W X a b c normalized raw suffix suffix reversed _
    Wt Xt at_ bt c_type normalized_t raw_t st st reversed_t suffix_refl) as change_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X a b c raw suffix Wt Xt at_ bt c_type raw_t st) as after_t.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W X a c fixed before after comparison replace_edge
    Wt Xt at_ c_type fixed_t before_t after_t ct change_t).
Qed.
End Replace.
End Replace.
