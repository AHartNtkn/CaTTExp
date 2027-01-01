(* Compare the chosen coordinate transports with the cone morphism’s paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition Presupposition PullbackConeComparison
  PullbackEndpointProjectionPasting PullbackSquarePastingLaws SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Definition chi_comma_source_back W U V E k t a e beta :=
  let flat := thenm W V E (thenm W U V k t) a in
  let old := thenm W V E e a in
  let new := thenm W U E k (thenm U V E t a) in
  cylinder_endpoint_chain W E old flat new
    (reverse_map_equality W E flat old (post W V E a (thenm W U V k t) e beta)) (assoc3 W U V E k t a).

Local Definition source_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (v 7) (v 8); eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 8)].
Local Definition source_loop_type W U V E k t a carried e drop beta :=
  let nt := thenm W U V k t in
  let new := thenm W U E k (thenm U V E t a) in
  let old := thenm W V E e a in
  let component := PullbackConeComparison.projection_to_morphism W V e carried nt drop beta in
  let forward := Lc W U V E k t a carried e component drop in
  eqq W E new new (cylinder_endpoint_chain W E new old new forward (chi_comma_source_back W U V E k t a e beta))
    (reflT (mapT W E) new).

Definition chi_comma_source_loop W U V E k t a carried e drop beta :=
  gencoh source_parameters
    (source_loop_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; V; E; k; t; a; carried; e; drop; beta].

Theorem chi_comma_source_loop_typed Sigma Gamma W U V E k t a carried e drop beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) -> derivable Sigma (j_tm Gamma t (mapT U V)) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma carried (mapT W V)) ->
  derivable Sigma (j_tm Gamma e (mapT W V)) -> derivable Sigma (j_tm Gamma drop (eqm W V carried e)) ->
  derivable Sigma (j_tm Gamma beta (eqm W V (thenm W U V k t) e)) ->
  derivable Sigma (j_tm Gamma (chi_comma_source_loop W U V E k t a carried e drop beta)
    (source_loop_type W U V E k t a carried e drop beta)).
Proof.
  intros W_type U_type V_type E_type k_type t_type a_type carried_type e_type drop_type beta_type.
  set (D := tel_ctx source_parameters).
  set (C := source_loop_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta; drop; e; carried; a; t; k; E; V; U; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 64 42).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition target_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition target_loop_type W E c u x drop beta :=
  let component := PullbackConeComparison.projection_to_morphism W E x c u drop beta in
  let forward := span (mH W E) c u x component drop in
  eqq W E u u (cylinder_endpoint_chain W E u x u forward (reverse_map_equality W E u x beta))
    (reflT (mapT W E) u).
Definition chi_comma_target_loop W E c u x drop beta :=
  gencoh target_parameters (target_loop_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; E; c; u; x; drop; beta].

Theorem chi_comma_target_loop_typed Sigma Gamma W E c u x drop beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma u (mapT W E)) ->
  derivable Sigma (j_tm Gamma x (mapT W E)) -> derivable Sigma (j_tm Gamma drop (eqm W E c x)) ->
  derivable Sigma (j_tm Gamma beta (eqm W E u x)) ->
  derivable Sigma (j_tm Gamma (chi_comma_target_loop W E c u x drop beta) (target_loop_type W E c u x drop beta)).
Proof.
  intros W_type E_type c_type u_type x_type drop_type beta_type.
  set (D := tel_ctx target_parameters).
  set (C := target_loop_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta; drop; x; u; c; E; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 56 38).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
