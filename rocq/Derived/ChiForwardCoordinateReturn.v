(* Coordinate returns along the second projection β path of the forward χ map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition RunSound SubstitutionJudgment TermFormation PullbackEndpointProjectionPasting UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiProjectedPullbackReturn.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Left.
Context (W A L R T F d chi t p expected point eta projection_beta point_beta : tm).
Local Definition project m := thenm W R T m p.
Local Definition raw_left := thenm W A L F d.
Local Definition before := project (thenm W L R raw_left chi).
Local Definition after := project (thenm W L R point chi).
Local Definition prestart := thenm W A T F (thenm A L T d t).
Local Definition left_chi_path :=
  chain_three_maps W T after (thenm W L T point (thenm L R T chi p)) (thenm W L T point t) expected
    (assoc3 W L R T point chi p) (wh W L T point (thenm L R T chi p) t eta) point_beta.
Local Definition left_projected_beta :=
  post W R T p (thenm W L R raw_left chi) (thenm W L R point chi)
    (post W L R chi raw_left point projection_beta).
Definition chi_left_forward_coordinate_return :=
  chain_three_maps W T prestart (thenm W L T raw_left t) (thenm W L T point t) expected
    (reverse_map_equality W T (thenm W L T raw_left t) prestart (assoc3 W A L T F d t))
    (post W L T t raw_left point projection_beta) point_beta.
Definition chi_left_forward_coordinate_return_type :=
  eqq W T before expected (cylinder_endpoint_chain W T before after expected left_projected_beta left_chi_path)
    (cylinder_endpoint_chain W T before prestart expected
      (chi_projected_left_return W A L R T F d chi t p eta) chi_left_forward_coordinate_return).
End Left.

Local Definition left_parameters :=
  [star; star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 4); mapT (v 3) (v 4);
   mapT (v 0) (v 4); mapT (v 0) (v 2); eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 7) (v 9)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 11); eqm (v 0) (v 4) (thenm (v 0) (v 2) (v 4) (v 11) (v 8)) (v 10)].
Local Definition left_template_type :=
  chi_left_forward_coordinate_return_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma left_coherent : side_holds (s_coherent (tel_ctx left_parameters) left_template_type).
Proof. apply (coherent_b_sound 46). vm_compute. reflexivity. Qed.


Definition chi_left_forward_coordinate_return_comparison W A L R T F d chi t p expected point eta projection_beta point_beta :=
  coh (tel_ctx left_parameters) left_template_type
    [point_beta; projection_beta; eta; point; expected; p; t; chi; d; F; T; R; L; A; W].

Local Lemma left_template_instance W A L R T F d chi t p expected point eta projection_beta point_beta :
  left_template_type[^ [point_beta; projection_beta; eta; point; expected; p; t; chi; d; F; T; R; L; A; W]] =
  chi_left_forward_coordinate_return_type W A L R T F d chi t p expected point eta projection_beta point_beta.
Proof. lazy. reflexivity. Qed.

Local Lemma left_formed : derivable [] (j_ty (tel_ctx left_parameters) left_template_type).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 54 [] _ empty). vm_compute. reflexivity.
Qed.

Theorem chi_left_forward_coordinate_return_comparison_typed Sigma Gamma W A L R T F d chi t p expected point eta projection_beta point_beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma d (mapT A L)) -> derivable Sigma (j_tm Gamma chi (mapT L R)) ->
  derivable Sigma (j_tm Gamma t (mapT L T)) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma expected (mapT W T)) -> derivable Sigma (j_tm Gamma point (mapT W L)) ->
  derivable Sigma (j_tm Gamma eta (eqm L T (thenm L R T chi p) t)) ->
  derivable Sigma (j_tm Gamma projection_beta (eqm W L (thenm W A L F d) point)) ->
  derivable Sigma (j_tm Gamma point_beta (eqm W T (thenm W L T point t) expected)) ->
  derivable Sigma (j_tm Gamma
    (chi_left_forward_coordinate_return_comparison W A L R T F d chi t p expected point eta projection_beta point_beta)
    (chi_left_forward_coordinate_return_type W A L R T F d chi t p expected point eta projection_beta point_beta)).
Proof.
  intros W_type A_type L_type R_type T_type F_type d_type chi_type t_type p_type
    expected_type point_type eta_type projection_type point_beta_type.
  set (D := tel_ctx left_parameters).
  set (args := [point_beta; projection_beta; eta; point; expected; p; t; chi; d; F; T; R; L; A; W]).
  assert (formed : derivable Sigma (j_ty D left_template_type))
    by exact (derivable_registry_extension [] Sigma _ left_formed).
  assert (input : derivable Sigma (j_sub Gamma args D)).
  { apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  rewrite <- (left_template_instance W A L R T F d chi t p expected point eta projection_beta point_beta).
  change (derivable Sigma (j_tm Gamma (coh D left_template_type args) (left_template_type[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|exact left_coherent|exact input].
Qed.
