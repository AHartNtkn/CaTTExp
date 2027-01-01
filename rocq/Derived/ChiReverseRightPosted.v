(* Project the reverse comma path along the pullback comma map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition ConeSubstitution PasteSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiRightCoordinatePostcomposition ChiRightEndpointReturn.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Projection.
Context (A W B H V T b f e q h chi j z beta chi_beta b_beta : tm).
Local Definition m := thenm A W B b f.
Local Definition first_coord := thenm B H V e q.
Local Definition composite := thenm A H V (thenm A B H m e) q.
Local Definition via_f := thenm W B V f first_coord.
Local Definition via_fe := thenm W H V (thenm W B H f e) q.
Local Definition via_chi := thenm W H V chi q.
Local Definition via_b := thenm A W V b j.
Local Definition edge_f :=
  chain_three_maps W V via_f via_fe via_chi j
    (reverse_map_equality W V via_fe via_f (assoc3 W B H V f e q))
    (post W H V q (thenm W B H f e) chi beta) chi_beta.
Local Definition comma_route :=
  chain_three_maps A V composite (thenm A B V m first_coord) (thenm A W V b via_f) z
    (assoc3 A B H V m e q) (assoc3 A W B V b f first_coord)
    (chain A V (thenm A W V b via_f) via_b z (wh A W V b via_f j edge_f) b_beta).
Local Definition start := thenm A V T composite h.
Local Definition finish := thenm A V T z h.
Local Definition target_coord := thenm B V T first_coord h.
Local Definition mid := thenm A B T m target_coord.
Local Definition expected := thenm W V T j h.
Definition chi_reverse_right_posted_prefix :=
  chain A T start (thenm A V T (thenm A B V m first_coord) h) mid
    (post A V T h composite (thenm A B V m first_coord) (assoc3 A B H V m e q))
    (assoc3 A B V T m first_coord h).
Local Definition return_f :=
  chi_right_forward_coordinate_return W B H V T f e q h j chi beta chi_beta.
Local Definition return_b :=
  post_chi_coordinate A W V T b j h z b_beta.
Definition chi_reverse_right_posted_middle :=
  chain_three_maps A T mid (thenm A W T b (thenm W B T f target_coord)) (thenm A W T b expected) finish
    (assoc3 A W B T b f target_coord) (wh A W T b (thenm W B T f target_coord) expected return_f) return_b.
Local Definition posted_source := post A V T h composite z comma_route.
Local Definition posted_target := chain A T start mid finish chi_reverse_right_posted_prefix chi_reverse_right_posted_middle.
Definition chi_reverse_right_posted_type := eqq A T start finish posted_source posted_target.
End Projection.

Local Definition parameters :=
  [star; star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 3) (v 4); mapT (v 4) (v 5);
   mapT (v 1) (v 3); mapT (v 1) (v 4); mapT (v 0) (v 4);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 11);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 11) (v 9)) (v 12);
   eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 6) (v 12)) (v 13)].
Local Definition template :=
  chi_reverse_right_posted_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 110). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 95 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 95 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_right_posted A W B H V T b f e q h chi j z beta chi_beta b_beta :=
  coh (tel_ctx parameters) template [b_beta;chi_beta;beta;z;j;chi;h;q;e;f;b;T;V;H;B;W;A].
Local Lemma posted_source_instance A W B H V T b f e q h chi j z beta chi_beta b_beta :
  (posted_source (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [b_beta;chi_beta;beta;z;j;chi;h;q;e;f;b;T;V;H;B;W;A]] =
  posted_source A W B H V T b f e q h chi j z beta chi_beta b_beta.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma posted_target_instance A W B H V T b f e q h chi j z beta chi_beta b_beta :
  (posted_target (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [b_beta;chi_beta;beta;z;j;chi;h;q;e;f;b;T;V;H;B;W;A]] =
  posted_target A W B H V T b f e q h chi j z beta chi_beta b_beta.
Proof.
  lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end.
Qed.

Local Lemma template_instance A W B H V T b f e q h chi j z beta chi_beta b_beta :
  template[^ [b_beta;chi_beta;beta;z;j;chi;h;q;e;f;b;T;V;H;B;W;A]] = chi_reverse_right_posted_type A W B H V T b f e q h chi j z beta chi_beta b_beta.
Proof.
  unfold template, chi_reverse_right_posted_type.
  rewrite subst_eqq, posted_source_instance, posted_target_instance.
  reflexivity.
Qed.

Theorem chi_reverse_right_posted_typed Sigma Gamma A W B H V T b f e q h chi j z beta chi_beta b_beta :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W B)) ->
  derivable Sigma (j_tm Gamma e (mapT B H)) -> derivable Sigma (j_tm Gamma q (mapT H V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma chi (mapT W H)) ->
  derivable Sigma (j_tm Gamma j (mapT W V)) -> derivable Sigma (j_tm Gamma z (mapT A V)) ->
  derivable Sigma (j_tm Gamma beta (eqm W H (thenm W B H f e) chi)) ->
  derivable Sigma (j_tm Gamma chi_beta (eqm W V (thenm W H V chi q) j)) ->
  derivable Sigma (j_tm Gamma b_beta (eqm A V (thenm A W V b j) z)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_right_posted A W B H V T b f e q h chi j z beta chi_beta b_beta)
    (chi_reverse_right_posted_type A W B H V T b f e q h chi j z beta chi_beta b_beta)).
Proof.
  intros A_type W_type B_type H_type V_type T_type b_type f_type e_type q_type h_type chi_type j_type z_type
    beta_type chi_beta_type b_beta_type.
  rewrite <- (template_instance A W B H V T b f e q h chi j z beta chi_beta b_beta).
  set (args := [b_beta;chi_beta;beta;z;j;chi;h;q;e;f;b;T;V;H;B;W;A]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.
