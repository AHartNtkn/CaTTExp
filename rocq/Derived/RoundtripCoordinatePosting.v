(* Post the two coordinate edges of a composite readback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution CoherenceSound ContractionReflexivityTyping GenericTemplateInstantiation
  JudgmentPresentations PasteSubstitution Presupposition PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport
  CylinderEvaluationPostcomposition.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiRightCoordinatePostcomposition.
Import ListNotations.
Local Abbreviation v := var.

Section Post.
Context (W J H U E inv fwd source middle target p first second : tm).
Local Definition composite := thenm W J H inv fwd.
Local Definition source_post := thenm H U E source p.
Local Definition middle_post := thenm J U E middle p.
Local Definition target_post := thenm W U E target p.
Local Definition first_post := post_chi_coordinate W J U E inv middle p target first.
Local Definition second_post := post_chi_coordinate J H U E fwd source p middle second.
Local Definition readout := BaseRoundtripCoordinatePasting.readback W J H U inv fwd source middle target first second.

Definition roundtrip_coordinate_posting_type :=
  eqq W E (thenm W H E composite source_post) target_post
    (BaseRoundtripCoordinatePasting.readback W J H E inv fwd source_post middle_post target_post first_post second_post)
    (post_chi_coordinate W H U E composite source p target readout).
End Post.

Local Definition parameters :=
  [star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 1) (v 3);mapT (v 0) (v 3);
   mapT (v 3) (v 4);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 5) (v 8)) (v 9);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)) (v 8)].
Local Definition goal :=
  roundtrip_coordinate_posting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12).

Definition roundtrip_coordinate_posting W J H U E inv fwd source middle target p first second :=
  gencoh parameters goal [W;J;H;U;E;inv;fwd;source;middle;target;p;first;second].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_typed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 55 62 _ _ frame_typed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Local Lemma post_chi_coordinate_substitution ρ W H U E k source p target path :
  sub ρ (post_chi_coordinate W H U E k source p target path) =
  post_chi_coordinate (sub ρ W) (sub ρ H) (sub ρ U) (sub ρ E) (sub ρ k) (sub ρ source)
    (sub ρ p) (sub ρ target) (sub ρ path).
Proof.
  unfold post_chi_coordinate, ChiRightCoordinatePostcomposition.reassociate,
    cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite reverse_map_equality_substitution, subst_assoc3, PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm.
Qed.

Local Lemma roundtrip_post_type_substitution ρ W J H U E inv fwd source middle target p first second :
  sub_ty ρ (roundtrip_coordinate_posting_type W J H U E inv fwd source middle target p first second) =
  roundtrip_coordinate_posting_type (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ U) (sub ρ E) (sub ρ inv)
    (sub ρ fwd) (sub ρ source) (sub ρ middle) (sub ρ target) (sub ρ p) (sub ρ first) (sub ρ second).
Proof.
  unfold roundtrip_coordinate_posting_type, composite, source_post, middle_post, target_post,
    first_post, second_post, readout.
  rewrite subst_eqq, !BaseRoundtripCoordinatePasting.readback_substitution, !post_chi_coordinate_substitution.
  now rewrite !BaseRoundtripCoordinatePasting.readback_substitution, !subst_thenm.
Qed.

Local Opaque thenm.
Theorem roundtrip_coordinate_posting_typed Σ Γ W J H U E inv fwd source middle target p first second :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ inv (mapT W J)) -> derivable Σ (j_tm Γ fwd (mapT J H)) ->
  derivable Σ (j_tm Γ source (mapT H U)) -> derivable Σ (j_tm Γ middle (mapT J U)) ->
  derivable Σ (j_tm Γ target (mapT W U)) -> derivable Σ (j_tm Γ p (mapT U E)) ->
  derivable Σ (j_tm Γ first (eqm W U (thenm W J U inv middle) target)) ->
  derivable Σ (j_tm Γ second (eqm J U (thenm J H U fwd source) middle)) ->
  derivable Σ (j_tm Γ (roundtrip_coordinate_posting W J H U E inv fwd source middle target p first second)
    (roundtrip_coordinate_posting_type W J H U E inv fwd source middle target p first second)).
Proof.
  intros Wt Jt Ht Ut Et inv_t fwd_t source_t middle_t target_t pt first_t second_t.
  pose proof (derivable_registry_extension [] Σ _ goal_typed) as formed.
  set (args := [W;J;H;U;E;inv;fwd;source;middle;target;p;first;second]).
  assert (instance :
    ((lower_ty (length parameters) goal)[^ rev args]) =
    roundtrip_coordinate_posting_type W J H U E inv fwd source middle target p first second).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal. rewrite roundtrip_post_type_substitution. reflexivity. }
  rewrite <- instance. unfold roundtrip_coordinate_posting, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
