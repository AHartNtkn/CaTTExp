(* Cancel the endpoint paths in the flattened base-directed readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightSecondPrecompositionReadout.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation paste3 := ChiRightSecondPrecompositionReadout.paste3.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Source.
Context (W E X p f d a n assoc boundary beta : tm).
Local Definition on x := thenm W E X x p.
Local Definition leg := chain W X n (on f) (on a) (inv W X (on f) n boundary)
  (post W E X p f a (chain W E f d a (inv W E d f assoc) beta)).
Local Definition source_comparison_type := eqq W X (on d) (on a)
  (paste3 W X (on a) n (on f) (on d) leg boundary (post W E X p d f assoc))
  (post W E X p d a beta).
End Source.

Local Definition source_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 2) (on (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7);
   eqm (v 0) (v 1) (v 5) (v 6)].
Local Definition source_template := lower_ty 11
 (source_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)).
Local Lemma source_coherent : side_holds (s_coherent (tel_ctx source_parameters) source_template).
Proof. apply (coherent_b_sound 90). vm_compute. reflexivity. Qed.

Section Target.
Context (W E X p g b n boundary beta : tm).
Local Definition target_leg := chain W X n (on W E X p g) (on W E X p b)
  (inv W X (on W E X p g) n boundary) (post W E X p g b beta).
Local Definition target_comparison_type := eqq W X (on W E X p g) (on W E X p b)
  (paste3 W X (on W E X p b) n (on W E X p g) (on W E X p g)
    target_leg boundary (post W E X p g g (reflT (mapT W E) g)))
  (post W E X p g b beta).
End Target.

Local Definition target_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 2);
   eqm (v 0) (v 2) (on (v 0) (v 1) (v 2) (v 3) (v 4)) (v 6);eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition target_template := lower_ty 9
 (target_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Local Lemma target_coherent : side_holds (s_coherent (tel_ctx target_parameters) target_template).
Proof. apply (coherent_b_sound 90). vm_compute. reflexivity. Qed.

Local Lemma source_formed : derivable [] (j_ty (tel_ctx source_parameters) source_template).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma target_formed : derivable [] (j_ty (tel_ctx target_parameters) target_template).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Definition second_precomposition_source_comparison W E X p f d a n assoc boundary beta :=
  coh (tel_ctx source_parameters) source_template [beta;boundary;assoc;n;a;d;f;p;X;E;W].
Theorem second_precomposition_source_comparison_typed Sigma Gamma W E X p f d a n assoc boundary beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma n (mapT W X)) ->
  derivable Sigma (j_tm Gamma assoc (eqm W E d f)) ->
  derivable Sigma (j_tm Gamma boundary (eqm W X (on W E X p f) n)) ->
  derivable Sigma (j_tm Gamma beta (eqm W E d a)) ->
  derivable Sigma (j_tm Gamma (second_precomposition_source_comparison W E X p f d a n assoc boundary beta)
    (source_comparison_type W E X p f d a n assoc boundary beta)).
Proof.
  intros W_type E_type X_type p_type f_type d_type a_type n_type assoc_type boundary_type beta_type.
  set (args := [beta;boundary;assoc;n;a;d;f;p;X;E;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx source_parameters) source_template args) (source_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ source_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact source_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Definition second_precomposition_target_comparison W E X p g b n boundary beta :=
  coh (tel_ctx target_parameters) target_template [beta;boundary;n;b;g;p;X;E;W].
Theorem second_precomposition_target_comparison_typed Sigma Gamma W E X p g b n boundary beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma g (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma n (mapT W X)) ->
  derivable Sigma (j_tm Gamma boundary (eqm W X (on W E X p g) n)) ->
  derivable Sigma (j_tm Gamma beta (eqm W E g b)) ->
  derivable Sigma (j_tm Gamma (second_precomposition_target_comparison W E X p g b n boundary beta)
    (target_comparison_type W E X p g b n boundary beta)).
Proof.
  intros W_type E_type X_type p_type g_type b_type n_type boundary_type beta_type.
  set (args := [beta;boundary;n;b;g;p;X;E;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx target_parameters) target_template args) (target_template[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ target_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact target_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
