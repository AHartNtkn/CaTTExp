(* Computation of the cone comparison at the canonical pullback cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation ContractionReflexivity JudgmentPresentations
  Presupposition PullbackConeUniqueness PullbackFormation PullbackMorphismFormation RecordedSignatureFormation
  RecordedSignatureSyntax SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ProductProjectionTyping
  PullbackConeComparison ResultTypeFormation RunSound SphereBridgeTyping UnaryMapEquations.
Import ListNotations.

Local Lemma ordinary_contraction_computation Sigma Gamma E C p delta :
  (exists K, contracts_to Gamma E = Some K /\ point_ K = delta) ->
  derivable Sigma (j_tm Gamma (con (ordinary_motive E) C p delta) (C[^ delta])) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive E) C p)
    (eqT (C[^ delta]) (con (ordinary_motive E) C p delta) p)).
Proof.
  intros (K & row & <-) typed.
  apply term_derivation_iff in typed as (ps & computed & ps_typed).
  destruct (con_uses_telescope_contraction Sigma Gamma (ordinary_motive E) C p (point_ K) _ ps computed)
    as (K' & selected & inputs).
  change (contracts_to Gamma E = Some K') in selected.
  rewrite row in selected. injection selected as <-.
  apply inputs in ps_typed as [contracted data].
  apply (computed_telescope_contracts_iff Sigma Gamma E K row) in contracted.
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact contracted|].
  constructor; [exact (Forall_inv data)|].
  constructor; [exact (Forall_inv (Forall_inv_tail data))|].
  constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail data)))|constructor].
Qed.

Local Abbreviation v := var.
Local Definition on W E X p a := thenm W E X a p.
Local Definition post_path W E X p a b h := term (postc (Cel (Hm W E a b) h) X p).
Local Definition refl_parameters := [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1)].
Local Definition post_refl_type W E X p a :=
  eqq W X (on W E X p a) (on W E X p a)
    (post_path W E X p a a (reflT (mapT W E) a)) (reflT (mapT W X) (on W E X p a)).
Local Definition post_refl W E X p a :=
  gencoh refl_parameters (post_refl_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W; E; X; p; a].

Local Definition equation_parameters :=
  refl_parameters ++ [mapT (v 0) (v 1); eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
    eqq (v 0) (v 1) (v 4) (v 5) (v 6) (v 7)].
Local Definition post_equation_type W E X p a b h k :=
  eqq W X (on W E X p a) (on W E X p b) (post_path W E X p a b h) (post_path W E X p a b k).
Local Definition post_equation W E X p a b h k same :=
  gencoh equation_parameters
    (post_equation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; E; X; p; a; b; h; k; same].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma post_refl_typed Sigma Gamma W E X p a :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma (post_refl W E X p a) (post_refl_type W E X p a)).
Proof.
  intros W_type E_type X_type p_type a_type.
  set (D := tel_ctx refl_parameters).
  set (C := post_refl_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [a; p; X; E; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma post_equation_typed Sigma Gamma W E X p a b h k same :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma h (eqm W E a b)) -> derivable Sigma (j_tm Gamma k (eqm W E a b)) ->
  derivable Sigma (j_tm Gamma same (eqq W E a b h k)) ->
  derivable Sigma (j_tm Gamma (post_equation W E X p a b h k same) (post_equation_type W E X p a b h k)).
Proof.
  intros W_type E_type X_type p_type a_type b_type h_type k_type same_type.
  set (D := tel_ctx equation_parameters).
  set (C := post_equation_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [same; k; h; b; a; p; X; E; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Section Computation.
Context (E S X p t W e x square : tm).
Local Definition P := pull_sg E S X p t.
Local Definition args := [square; x; e; W].
Local Definition U := gen P 0.
Local Definition center := into_pull E S X p t W e x square.
Local Definition point := lifts P args 4.
Local Definition C := PullbackConeUniqueness.motive E S X p t W e x square.
Local Definition r := reflT (mapT W U) center.
Local Definition center_path := pullback_cone_to_center E S X p t W e x square point.

Definition pullback_cone_center_computation := conb (ordinary_motive (eLift P args)) C r.
Definition pullback_cone_center_computation_type := eqq W U center center center_path r.

Theorem pullback_cone_center_computation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma e (mapT W E)) -> derivable Sigma (j_tm Gamma x (mapT W S)) ->
  derivable Sigma (j_tm Gamma square (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Sigma (j_tm Gamma pullback_cone_center_computation pullback_cone_center_computation_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type square_type.
  pose proof (into_pull_typed Sigma Gamma E S X p t W e x square registry E_type S_type X_type p_type t_type
    W_type e_type x_type square_type) as center_type.
  destruct (pullback_cone_lift_inputs_typed E S X p t W e x square Sigma Gamma center_type)
    as [signature args_typed].
  pose proof (operation_lift_prefix_typed Sigma Gamma Last (entries P) args registry
    (pullback_operation_entries E S X p t) signature args_typed 4) as typing.
  cbv zeta in typing.
  change (4 <= sg_mor P -> derivable Sigma (j_args Gamma point
    (morphism_prefix P args (gens P) (one_mor Last (entries P) args) 4))) in typing.
  assert (bound : 4 <= sg_mor P) by exact (Nat.le_refl 4).
  pose proof (typing bound) as point_type.
  pose proof (pullback_cone_to_center_typed E S X p t W e x square Sigma Gamma point
    registry E_type S_type X_type p_type t_type W_type e_type x_type square_type point_type) as comparison.
  assert (computation : exists K, contracts_to Gamma (eLift P args) = Some K /\ point_ K = point).
  { apply arguments_premises_iff in args_typed as (ps & computed & _).
    change (subst_ok Gamma args (sg_ctx (entries P)) = Some ps) in computed.
    cbn [contracts_to]. rewrite computed. eexists. split; reflexivity. }
  assert (shape : C[^ point] = eqm W U center center).
  { unfold C. rewrite PullbackConeUniqueness.motive_instance by reflexivity. reflexivity. }
  unfold pullback_cone_center_computation, pullback_cone_center_computation_type.
  change (derivable Sigma (j_tm Gamma (conb (ordinary_motive (eLift P args)) C r)
    (eqT (eqm W U center center) center_path r))).
  rewrite <- shape.
  apply ordinary_contraction_computation; [exact computation|].
  rewrite shape. exact comparison.
Qed.
Local Definition center_image Z q := on W U Z q center.
Local Definition image_path Z q := post_path W U Z q center center center_path.
Local Definition image_of_reflexivity Z q := post_path W U Z q center center r.
Local Definition image_reflexivity Z q := reflT (mapT W Z) (center_image Z q).

Definition pullback_cone_center_postcomputation Z q :=
  PullbackConeComparison.square_chain W Z (center_image Z q) (center_image Z q)
    (image_path Z q) (image_of_reflexivity Z q) (image_reflexivity Z q)
    (post_equation W U Z q center center center_path r pullback_cone_center_computation)
    (post_refl W U Z q center).

Theorem pullback_cone_center_postcomputation_typed Sigma Gamma Z q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma e (mapT W E)) -> derivable Sigma (j_tm Gamma x (mapT W S)) ->
  derivable Sigma (j_tm Gamma square (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Sigma (j_tm Gamma Z star) -> derivable Sigma (j_tm Gamma q (mapT U Z)) ->
  derivable Sigma (j_tm Gamma (pullback_cone_center_postcomputation Z q)
    (eqq W Z (center_image Z q) (center_image Z q) (image_path Z q) (image_reflexivity Z q))).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type square_type Z_type q_type.
  pose proof (into_pull_typed Sigma Gamma E S X p t W e x square registry E_type S_type X_type p_type t_type
    W_type e_type x_type square_type) as center_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (thenm_typed Sigma Gamma W U Z center q W_type U_type Z_type center_type q_type) as center_image_type.
  pose proof (pullback_cone_center_computation_typed Sigma Gamma registry E_type S_type X_type p_type t_type
    W_type e_type x_type square_type) as computed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry computed)))
    as [center_path_type r_type].
  pose proof (post_equation_typed Sigma Gamma W U Z q center center center_path r pullback_cone_center_computation
    W_type U_type Z_type q_type center_type center_type center_path_type r_type computed) as post_eq.
  pose proof (post_refl_typed Sigma Gamma W U Z q center W_type U_type Z_type q_type center_type) as post_r.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry post_eq)))
    as [a0_type b0_type].
  pose proof (unary_map_refl_typed Sigma Gamma W Z (center_image Z q) W_type Z_type center_image_type) as c0_type.
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W Z (center_image Z q) (center_image Z q) (image_path Z q) (image_of_reflexivity Z q) (image_reflexivity Z q) _ _
    W_type Z_type center_image_type center_image_type a0_type b0_type c0_type post_eq post_r).
Qed.

End Computation.
