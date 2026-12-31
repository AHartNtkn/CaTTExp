(* Cancelling the carrier and planar comparisons after restricting to an endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition span := unary_map_span.
Local Definition carrier_path W X C P Q D delta post leg :=
  chain W X Q C D (reverse W X C Q (chain W X C P Q delta post)) leg.
Local Definition planar_path W X P Q D post leg := chain W X Q P D (reverse W X P Q post) leg.
Local Definition reverse_parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 2); eqm (v 0) (v 1) (v 3) (v 2);
  eqq (v 0) (v 1) (v 2) (v 2) (v 5) (reflT (mapT (v 0) (v 1)) (v 2));
  eqq (v 0) (v 1) (v 3) (v 2) (v 6) (span (v 0) (v 1) (v 2) (v 3) (v 2) (v 4) (v 5))].
Local Definition reverse_type W X C P delta rev := eqq W X P C rev (reverse W X C P delta).
Local Definition carrier_parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
  eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 2) (v 5);
  eqq (v 0) (v 1) (v 3) (v 2) (v 9) (reverse (v 0) (v 1) (v 2) (v 3) (v 6));
  eqq (v 0) (v 1) (v 2) (v 5) (v 10) (span (v 0) (v 1) (v 3) (v 2) (v 5) (v 9) (v 8))].
Local Definition beta_parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
  eqm (v 0) (v 1) (v 2) (v 5); eqm (v 0) (v 1) (v 3) (v 5);
  eqq (v 0) (v 1) (v 3) (v 5) (v 9) (span (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8))].
Local Definition normalize_type W X C P Q D delta post carrier_leg planar_leg :=
  eqq W X Q D (carrier_path W X C P Q D delta post carrier_leg) (planar_path W X P Q D post planar_leg).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac prove_pasting Sigma Gamma D C args W_type :=
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 55 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 45); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Definition endpoint_reverse_cancellation W X C P delta reflexive rev unit comparison :=
  gencoh reverse_parameters (reverse_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 6))
    [W; X; C; P; delta; reflexive; rev; unit; comparison].
Lemma endpoint_reverse_cancellation_typed Sigma Gamma W X C P delta reflexive rev unit comparison :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) -> derivable Sigma (j_tm Gamma P (mapT W X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W X C P)) -> derivable Sigma (j_tm Gamma reflexive (eqm W X C C)) ->
  derivable Sigma (j_tm Gamma rev (eqm W X P C)) ->
  derivable Sigma (j_tm Gamma unit (eqq W X C C reflexive (reflT (mapT W X) C))) ->
  derivable Sigma (j_tm Gamma comparison (eqq W X P C rev (span W X C P C delta reflexive))) ->
  derivable Sigma (j_tm Gamma (endpoint_reverse_cancellation W X C P delta reflexive rev unit comparison)
    (reverse_type W X C P delta rev)).
Proof.
  intros W_type X_type C_type P_type delta_type refl_type rev_type unit_type comparison_type.
  set (D := tel_ctx reverse_parameters).
  set (K := reverse_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 2)).
  set (args := [comparison; unit; rev; reflexive; delta; P; C; X; W]).
  prove_pasting Sigma Gamma D K args W_type.
Qed.

Definition carrier_path_cancellation W X C P Q D delta post planar_leg inverse carrier_leg inverse_eq carrier_eq :=
  gencoh carrier_parameters (normalize_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 10) (v 8))
    [W; X; C; P; Q; D; delta; post; planar_leg; inverse; carrier_leg; inverse_eq; carrier_eq].
Lemma carrier_path_cancellation_typed Sigma Gamma W X C P Q D delta post planar_leg inverse carrier_leg inverse_eq carrier_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) -> derivable Sigma (j_tm Gamma P (mapT W X)) ->
  derivable Sigma (j_tm Gamma Q (mapT W X)) -> derivable Sigma (j_tm Gamma D (mapT W X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W X C P)) -> derivable Sigma (j_tm Gamma post (eqm W X P Q)) ->
  derivable Sigma (j_tm Gamma planar_leg (eqm W X P D)) -> derivable Sigma (j_tm Gamma inverse (eqm W X P C)) ->
  derivable Sigma (j_tm Gamma carrier_leg (eqm W X C D)) ->
  derivable Sigma (j_tm Gamma inverse_eq (eqq W X P C inverse (reverse W X C P delta))) ->
  derivable Sigma (j_tm Gamma carrier_eq (eqq W X C D carrier_leg (span W X P C D inverse planar_leg))) ->
  derivable Sigma (j_tm Gamma (carrier_path_cancellation W X C P Q D delta post planar_leg inverse carrier_leg inverse_eq carrier_eq)
    (normalize_type W X C P Q D delta post carrier_leg planar_leg)).
Proof.
  intros W_type X_type C_type P_type Q_type D_type delta_type post_type planar_type inverse_type carrier_type inverse_eq_type carrier_eq_type.
  set (K := tel_ctx carrier_parameters).
  set (U := normalize_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 2) (v 4)).
  set (args := [carrier_eq; inverse_eq; carrier_leg; inverse; planar_leg; post; delta; D; Q; P; C; X; W]).
  prove_pasting Sigma Gamma K U args W_type.
Qed.

Definition carrier_beta_cancellation W X C P Q D delta post carrier_leg planar_leg planar_eq :=
  gencoh beta_parameters (normalize_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; X; C; P; Q; D; delta; post; carrier_leg; planar_leg; planar_eq].
Lemma carrier_beta_cancellation_typed Sigma Gamma W X C P Q D delta post carrier_leg planar_leg planar_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) -> derivable Sigma (j_tm Gamma P (mapT W X)) ->
  derivable Sigma (j_tm Gamma Q (mapT W X)) -> derivable Sigma (j_tm Gamma D (mapT W X)) ->
  derivable Sigma (j_tm Gamma delta (eqm W X C P)) -> derivable Sigma (j_tm Gamma post (eqm W X P Q)) ->
  derivable Sigma (j_tm Gamma carrier_leg (eqm W X C D)) -> derivable Sigma (j_tm Gamma planar_leg (eqm W X P D)) ->
  derivable Sigma (j_tm Gamma planar_eq (eqq W X P D planar_leg (span W X C P D delta carrier_leg))) ->
  derivable Sigma (j_tm Gamma (carrier_beta_cancellation W X C P Q D delta post carrier_leg planar_leg planar_eq)
    (normalize_type W X C P Q D delta post carrier_leg planar_leg)).
Proof.
  intros W_type X_type C_type P_type Q_type D_type delta_type post_type carrier_type planar_type planar_eq_type.
  set (K := tel_ctx beta_parameters).
  set (U := normalize_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [planar_eq; planar_leg; carrier_leg; post; delta; D; Q; P; C; X; W]).
  prove_pasting Sigma Gamma K U args W_type.
Qed.

Local Definition replace_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
  eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 2) (v 4);
  eqq (v 0) (v 1) (v 2) (v 4) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 8);
  eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7);
  eqq (v 0) (v 1) (v 2) (v 4) (v 8) (v 9)].
Local Definition replace_type W X a b c h right whole :=
  eqq W X a c (chain W X a b c h right) whole.
Definition replace_endpoint_beta_paths W X a b c h old_right right old_whole whole natural right_eq whole_eq :=
  gencoh replace_parameters (replace_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 9))
    [W; X; a; b; c; h; old_right; right; old_whole; whole; natural; right_eq; whole_eq].
Lemma replace_endpoint_beta_paths_typed Sigma Gamma W X a b c h old_right right old_whole whole natural right_eq whole_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma old_right (eqm W X b c)) -> derivable Sigma (j_tm Gamma right (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma old_whole (eqm W X a c)) -> derivable Sigma (j_tm Gamma whole (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma natural (replace_type W X a b c h old_right old_whole)) ->
  derivable Sigma (j_tm Gamma right_eq (eqq W X b c old_right right)) ->
  derivable Sigma (j_tm Gamma whole_eq (eqq W X a c old_whole whole)) ->
  derivable Sigma (j_tm Gamma (replace_endpoint_beta_paths W X a b c h old_right right old_whole whole natural right_eq whole_eq)
    (replace_type W X a b c h right whole)).
Proof.
  intros W_type X_type a_type b_type c_type h_type old_right_type right_type old_whole_type whole_type
    natural_type right_eq_type whole_eq_type.
  set (D := tel_ctx replace_parameters).
  set (K := replace_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 5) (v 3)).
  set (args := [whole_eq; right_eq; natural; whole; old_whole; right; old_right; h; c; b; a; X; W]).
  prove_pasting Sigma Gamma D K args W_type.
Qed.
Local Definition solve_eta_type W X center a d eta beta common :=
  eqq W X center a eta (chain W X center d a common (reverse W X a d beta)).
Local Definition solve_eta_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7)].
Definition solve_eta W X center a d eta beta common natural :=
  gencoh solve_eta_parameters (solve_eta_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; X; center; a; d; eta; beta; common; natural].
Lemma solve_eta_typed Sigma Gamma W X center a d eta beta common natural :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma center (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma eta (eqm W X center a)) -> derivable Sigma (j_tm Gamma beta (eqm W X a d)) ->
  derivable Sigma (j_tm Gamma common (eqm W X center d)) ->
  derivable Sigma (j_tm Gamma natural (eqq W X center d (chain W X center a d eta beta) common)) ->
  derivable Sigma (j_tm Gamma (solve_eta W X center a d eta beta common natural) (solve_eta_type W X center a d eta beta common)).
Proof.
  intros W_type X_type center_type a_type d_type eta_type beta_type common_type natural_type.
  set (D := tel_ctx solve_eta_parameters).
  set (C := solve_eta_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [natural; common; beta; eta; d; a; center; X; W]).
  prove_pasting Sigma Gamma D C args W_type.
Qed.

Local Definition cancel_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 2) (v 5); eqm (v 0) (v 1) (v 3) (v 4);
   eqq (v 0) (v 1) (v 3) (v 4) (v 11) (unary_map_span (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7));
   solve_eta_type (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 10);
   solve_eta_type (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 9) (v 10)].
Local Definition cancel_type W X a b d beta_a beta_b square :=
  eqq W X a b square (chain W X a d b beta_a (reverse W X b d beta_b)).
Definition cancel_eta_span W X center a b d eta_a eta_b beta_a beta_b common square comparison natural_a natural_b :=
  gencoh cancel_parameters (cancel_type (v 0) (v 1) (v 3) (v 4) (v 5) (v 8) (v 9) (v 11))
    [W; X; center; a; b; d; eta_a; eta_b; beta_a; beta_b; common; square; comparison; natural_a; natural_b].
Lemma cancel_eta_span_typed Sigma Gamma W X center a b d eta_a eta_b beta_a beta_b common square comparison natural_a natural_b :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma center (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma eta_a (eqm W X center a)) -> derivable Sigma (j_tm Gamma eta_b (eqm W X center b)) ->
  derivable Sigma (j_tm Gamma beta_a (eqm W X a d)) -> derivable Sigma (j_tm Gamma beta_b (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma common (eqm W X center d)) -> derivable Sigma (j_tm Gamma square (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma comparison (eqq W X a b square (unary_map_span W X center a b eta_a eta_b))) ->
  derivable Sigma (j_tm Gamma natural_a (solve_eta_type W X center a d eta_a beta_a common)) ->
  derivable Sigma (j_tm Gamma natural_b (solve_eta_type W X center b d eta_b beta_b common)) ->
  derivable Sigma (j_tm Gamma (cancel_eta_span W X center a b d eta_a eta_b beta_a beta_b common square comparison natural_a natural_b)
    (cancel_type W X a b d beta_a beta_b square)).
Proof.
  intros W_type X_type center_type a_type b_type d_type eta_a_type eta_b_type beta_a_type beta_b_type common_type
    square_type comparison_type natural_a_type natural_b_type.
  set (D := tel_ctx cancel_parameters).
  set (C := cancel_type (v 14) (v 13) (v 11) (v 10) (v 9) (v 6) (v 5) (v 3)).
  set (args := [natural_b; natural_a; comparison; square; common; beta_b; beta_a; eta_b; eta_a; d; b; a; center; X; W]).
  prove_pasting Sigma Gamma D C args W_type.
Qed.
