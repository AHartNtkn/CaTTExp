(* Flatten a three-step transport of the precomposed base-directed field. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation chain := cylinder_endpoint_chain.

Local Definition paste3 W X a b c d l m n := chain W X d c a n (chain W X c b a m l).

Section Flatten.
Context (variance : sign) (side : side) (W X a b c d e f g h l1 r1 l2 r2 l3 r3 L R z raw : tm).
Local Definition readout := move variance side W X a b c d l1 r1 z.
Local Definition flattened := move variance side W X c d e f l2 r2 raw.
Local Definition reassociated := move variance side W X e f g h l3 r3 flattened.
Local Definition resulting := move variance side W X a b g h L R z.
Definition second_precomposition_flatten_type := eqT (arrv variance side W X g h) reassociated resulting.
End Flatten.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 6) (v 4);eqm (v 0) (v 1) (v 7) (v 5);
   eqm (v 0) (v 1) (v 8) (v 6);eqm (v 0) (v 1) (v 9) (v 7);
   eqm (v 0) (v 1) (v 8) (v 2);eqm (v 0) (v 1) (v 9) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 4) (v 5);
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 5)) (v 19)
     (readout variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 10) (v 11) (v 18));
   eqq (v 0) (v 1) (v 8) (v 2) (paste3 (v 0) (v 1) (v 2) (v 4) (v 6) (v 8) (v 10) (v 12) (v 14)) (v 16);
   eqq (v 0) (v 1) (v 9) (v 3) (paste3 (v 0) (v 1) (v 3) (v 5) (v 7) (v 9) (v 11) (v 13) (v 15)) (v 17)].
Local Definition template variance side := lower_ty 23
  (second_precomposition_flatten_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19)).
Local Lemma template_coherent variance side :
  side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 95). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma template_typed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition second_precomposition_flatten variance side W X a b c d e f g h l1 r1 l2 r2 l3 r3 L R z raw
  readout_comparison source_comparison target_comparison :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [target_comparison;source_comparison;readout_comparison;raw;z;R;L;r3;l3;r2;l2;r1;l1;h;g;f;e;d;c;b;a;X;W].

Theorem second_precomposition_flatten_typed Sigma Gamma variance side W X a b c d e f g h l1 r1 l2 r2 l3 r3 L R z raw
  readout_comparison source_comparison target_comparison :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (mapT W X)) -> derivable Sigma (j_tm Gamma f (mapT W X)) ->
  derivable Sigma (j_tm Gamma g (mapT W X)) -> derivable Sigma (j_tm Gamma h (mapT W X)) ->
  derivable Sigma (j_tm Gamma l1 (eqm W X c a)) -> derivable Sigma (j_tm Gamma r1 (eqm W X d b)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X e c)) -> derivable Sigma (j_tm Gamma r2 (eqm W X f d)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X g e)) -> derivable Sigma (j_tm Gamma r3 (eqm W X h f)) ->
  derivable Sigma (j_tm Gamma L (eqm W X g a)) -> derivable Sigma (j_tm Gamma R (eqm W X h b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma raw (arrv variance side W X c d)) ->
  derivable Sigma (j_tm Gamma readout_comparison
    (eqT (arrv variance side W X c d) raw (readout variance side W X a b c d l1 r1 z))) ->
  derivable Sigma (j_tm Gamma source_comparison (eqq W X g a (paste3 W X a c e g l1 l2 l3) L)) ->
  derivable Sigma (j_tm Gamma target_comparison (eqq W X h b (paste3 W X b d f h r1 r2 r3) R)) ->
  derivable Sigma (j_tm Gamma
    (second_precomposition_flatten variance side W X a b c d e f g h l1 r1 l2 r2 l3 r3 L R z raw
      readout_comparison source_comparison target_comparison)
    (second_precomposition_flatten_type variance side W X a b c d e f g h l2 r2 l3 r3 L R z raw)).
Proof.
  intros W_type X_type a_type b_type c_type d_type e_type f_type g_type h_type l1_type r1_type l2_type r2_type
    l3_type r3_type L_type R_type z_type raw_type readout_type source_type target_type.
  set (args := [target_comparison;source_comparison;readout_comparison;raw;z;R;L;r3;l3;r2;l2;r1;l1;h;g;f;e;d;c;b;a;X;W]).
  assert (instance : (template variance side)[^args] =
    second_precomposition_flatten_type variance side W X a b c d e f g h l2 r2 l3 r3 L R z raw).
  { unfold template, args. destruct variance, side; reflexivity. }
  rewrite <- instance. unfold second_precomposition_flatten. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (template_typed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply template_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, parameters. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
