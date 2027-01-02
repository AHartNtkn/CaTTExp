(* Post the source coordinate route through the base endpoint map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  GenericTemplateInstantiation JudgmentPresentations PasteSubstitution Presupposition PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition RoundtripCoordinatePosting.
Import ListNotations.
Local Abbreviation v := var.

Section Post.
Context (W B V S f r p a h beta br return_path : tm).
Local Definition projected := thenm B V S p a.
Local Definition start := thenm W B S f projected.
Local Definition stop := thenm W B S r projected.
Local Definition final := thenm W V S h a.
Local Definition post_c := PullbackEndpointProjectionPasting.post_path W B S projected f r beta.
Local Definition on_coordinate x := thenm W B V x p.
Local Definition beta_post := PullbackEndpointProjectionPasting.post_path W B V p f r beta.
Local Definition route := cylinder_endpoint_chain W V (on_coordinate f) (on_coordinate r) h beta_post br.
Local Definition flat := thenm W V S (on_coordinate r) a.
Local Definition cone_source :=
  glue (mH W S) [stop; flat; final]
    [(1, 0, assoc3 W B V S r p a);
     (1, 2, PullbackEndpointProjectionPasting.post_path W V S a (on_coordinate r) h br)] 0 2.
Local Definition raw := cylinder_endpoint_chain W S start stop final post_c cone_source.
Local Definition normalized := post_chi_coordinate W B V S f p a h return_path.
Definition base_source_coordinate_posting_type :=
  eqq W S start final raw normalized.
End Post.

Local Definition parameters :=
  [star;star;star;star;
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (v 8);
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (v 8)
     (route (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 8) (v 9) (v 10)) (v 11)].
Local Definition goal :=
  base_source_coordinate_posting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11).
Definition base_source_coordinate_posting W B V S f r p a h beta br return_path same :=
  gencoh parameters goal [W;B;V;S;f;r;p;a;h;beta;br;return_path;same].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_typed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 55 62 _ _ frame_typed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Local Lemma source_type_substitution ρ W B V S f r p a h beta br return_path :
  sub_ty ρ (base_source_coordinate_posting_type W B V S f r p a h beta br return_path) =
  base_source_coordinate_posting_type (sub ρ W) (sub ρ B) (sub ρ V) (sub ρ S) (sub ρ f) (sub ρ r)
    (sub ρ p) (sub ρ a) (sub ρ h) (sub ρ beta) (sub ρ br) (sub ρ return_path).
Proof.
  unfold base_source_coordinate_posting_type, raw, normalized, start, stop, final, projected,
    post_c, cone_source, flat, on_coordinate, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq, !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !RoundtripCoordinatePosting.post_chi_coordinate_substitution.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution.
  now rewrite !subst_thenm, SelfPullDataSubstitution.subst_assoc3.
Qed.
Local Opaque thenm.

Theorem base_source_coordinate_posting_typed Σ Γ W B V S f r p a h beta br return_path same :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (mapT W B)) -> derivable Σ (j_tm Γ r (mapT W B)) ->
  derivable Σ (j_tm Γ p (mapT B V)) -> derivable Σ (j_tm Γ a (mapT V S)) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ beta (eqm W B f r)) ->
  derivable Σ (j_tm Γ br (eqm W V (thenm W B V r p) h)) ->
  derivable Σ (j_tm Γ return_path (eqm W V (thenm W B V f p) h)) ->
  derivable Σ (j_tm Γ same (eqq W V (thenm W B V f p) h (route W B V f r p h beta br) return_path)) ->
  derivable Σ (j_tm Γ (base_source_coordinate_posting W B V S f r p a h beta br return_path same)
    (base_source_coordinate_posting_type W B V S f r p a h beta br return_path)).
Proof.
  intros Wt Bt Vt St ft rt pt atype ht betat brt return_t same_t.
  pose proof (derivable_registry_extension [] Σ _ goal_typed) as formed.
  set (args := [W;B;V;S;f;r;p;a;h;beta;br;return_path;same]).
  assert (instance :
    ((lower_ty (length parameters) goal)[^ rev args]) =
    base_source_coordinate_posting_type W B V S f r p a h beta br return_path).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal. rewrite source_type_substitution. reflexivity. }
  rewrite <- instance. unfold base_source_coordinate_posting, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
