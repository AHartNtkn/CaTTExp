(* The map of the transported object equality is the first pullback projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution NamedTermSubstitution ObjectArrowTyping Presupposition
  PullbackFormation ResultTypeFormation RunSound SourceSubstitution StructurePairSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiPullbackObjectEquality ChiPullbackSection.
Import ListNotations.
Local Abbreviation v := var.
Local Notation projection_equality := ChiPullbackObjectEquality.projection_equality.
Local Notation change_leg := ChiPullbackObjectEquality.change_leg.
Local Notation carrier_change := ChiPullbackObjectEquality.carrier_change.
Local Notation reflexive_object_arrow := ChiPullbackObjectEquality.reflexive_object_arrow.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition projection_comparison S A B h m e :=
  let P := pull_sg S A B h m in Inv2 (gen P 0) S (gen P 1) e.

Local Lemma projection_comparison_substitution f S A B h m e :
  sub_ty f (projection_comparison S A B h m e) =
  projection_comparison (sub f S) (sub f A) (sub f B) (sub f h) (sub f m) (sub f e).
Proof. unfold projection_comparison. now rewrite inv2_substitution, !subst_pull_part. Qed.

(* At the reflexivity point, the first component computes by conb. Use that
   computation to give the second component the first component's exact type. *)
Local Definition rebase_map_comparison U S q initial actual beta comparison :=
  con (ordinary_motive (ePt false 0 (Inv1 U S) initial))
    (Inv2 (wk 2 U) (wk 2 S) (wk 2 q) (v 1)) comparison [beta; actual].

Local Definition leg_point S A B h m e d :=
  let P := pull_sg S A B h m in
  let telescope := ChiPullbackObjectEquality.leg_telescope A B m in
  let motive := ChiPullbackObjectEquality.leg_motive S A B h in
  let computed := change_leg S A B h m e m (reflT (mapT A B) m) in
  rebase_map_comparison (gen P 0) S (gen P 1) e computed (conb telescope motive e) d.

Local Definition leg_comparison_motive S A B h m e :=
  let w := wk 2 in
  projection_comparison (w S) (w A) (w B) (w h) (v 1)
    (change_leg (w S) (w A) (w B) (w h) (w m) (w e) (v 1) (v 0)).

Local Definition leg_comparison_context :=
  tel_ctx [star; star; star; mapT (v 0) (v 2); mapT (v 1) (v 2);
    projection_equality (v 0) (v 1) (v 2) (v 3) (v 4);
    projection_comparison (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
    mapT (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 7)].
Local Definition leg_comparison_template :=
  con (ChiPullbackObjectEquality.leg_telescope (v 7) (v 6) (v 4))
    (leg_comparison_motive (v 8) (v 7) (v 6) (v 5) (v 4) (v 3))
    (leg_point (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) [v 0; v 1].

Local Lemma leg_comparison_context_typed : derivable [] (j_ctx leg_comparison_context).
Proof. apply (run_sound [] 75 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma leg_comparison_template_typed :
  derivable [] (j_tm leg_comparison_context leg_comparison_template
    (projection_comparison (v 8) (v 7) (v 6) (v 5) (v 1)
      (change_leg (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1) (v 0)))).
Proof. apply (run_sound [] 95 _ _ leg_comparison_context_typed). vm_compute. reflexivity. Qed.

Local Definition leg_comparison S A B h m e d g r :=
  leg_comparison_template[! [r; g; d; e; m; h; B; A; S]].

Local Lemma leg_comparison_typed Sigma Gamma S A B h m e d g r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma e (projection_equality S A B h m)) ->
  derivable Sigma (j_tm Gamma d (projection_comparison S A B h m e)) ->
  derivable Sigma (j_tm Gamma g (mapT A B)) ->
  derivable Sigma (j_tm Gamma r (eqm A B m g)) ->
  derivable Sigma (j_tm Gamma (leg_comparison S A B h m e d g r)
    (projection_comparison S A B h g (change_leg S A B h m e g r))).
Proof.
  intros registry S_type A_type B_type h_type m_type e_type d_type g_type r_type.
  pose proof (derivable_registry_extension [] Sigma _ leg_comparison_template_typed) as template.
  set (args := [r; g; d; e; m; h; B; A; S]).
  assert (input : derivable Sigma (j_sub Gamma args leg_comparison_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, leg_comparison_context. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ S_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as instance.
  rewrite projection_comparison_substitution, ChiPullbackObjectEquality.change_leg_substitution in instance.
  exact instance.
Qed.

Local Definition reflexive_leg_comparison S B h :=
  let unit := ChiPullbackObjectEquality.reflexive_object_arrow_unit B in
  let first := ChiPullbackObjectEquality.identity_leg_part false S B h in
  let second := ChiPullbackObjectEquality.identity_leg_part true S B h in
  leg_comparison S B B h (id_ob B) first second (reflexive_object_arrow B) unit.

Local Lemma reflexive_leg_comparison_typed Sigma Gamma S B h :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma (reflexive_leg_comparison S B h)
    (projection_comparison S B B h (reflexive_object_arrow B) (ChiPullbackObjectEquality.reflexive_leg S B h))).
Proof.
  intros registry S_type B_type h_type.
  pose proof (ChiPullbackObjectEquality.reflexive_object_arrow_unit_typed Sigma Gamma B registry B_type) as unit.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry unit))) as [one arrow].
  pose proof (ChiPullbackObjectEquality.identity_leg_part_typed Sigma Gamma false S B h
    registry S_type B_type h_type) as first.
  pose proof (ChiPullbackObjectEquality.identity_leg_part_typed Sigma Gamma true S B h
    registry S_type B_type h_type) as second.
  exact (leg_comparison_typed Sigma Gamma S B B h _ _ _ _ _
    registry S_type B_type B_type h_type one first second arrow unit).
Qed.

Local Definition carrier_point S B h e d :=
  let P := pull_sg S B B h (reflexive_object_arrow B) in
  let telescope := ChiPullbackObjectEquality.carrier_telescope B in
  let motive := ChiPullbackObjectEquality.carrier_motive S B h in
  let computed := carrier_change S B B h e (reflT star B) in
  rebase_map_comparison (gen P 0) S (gen P 1) e computed (conb telescope motive e) d.

Local Definition carrier_comparison_motive S B h e :=
  let w := wk 2 in
  projection_comparison (w S) (v 1) (w B) (w h) (cong_T star (v 1) (w B) (v 0))
    (carrier_change (w S) (v 1) (w B) (w h) (w e) (v 0)).

Local Definition carrier_comparison_context :=
  tel_ctx [star; star; mapT (v 0) (v 1);
    projection_equality (v 0) (v 1) (v 1) (v 2) (reflexive_object_arrow (v 1));
    projection_comparison (v 0) (v 1) (v 1) (v 2) (reflexive_object_arrow (v 1)) (v 3);
    star; Inv1 (v 5) (v 1)].
Local Definition carrier_comparison_template :=
  con (ChiPullbackObjectEquality.carrier_telescope (v 5))
    (carrier_comparison_motive (v 6) (v 5) (v 4) (v 3))
    (carrier_point (v 6) (v 5) (v 4) (v 3) (v 2)) [v 0; v 1].

Local Lemma carrier_comparison_context_typed : derivable [] (j_ctx carrier_comparison_context).
Proof. apply (run_sound [] 75 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma carrier_comparison_template_typed :
  derivable [] (j_tm carrier_comparison_context carrier_comparison_template
    (projection_comparison (v 6) (v 1) (v 5) (v 4) (cong_T star (v 1) (v 5) (v 0))
      (carrier_change (v 6) (v 1) (v 5) (v 4) (v 3) (v 0)))).
Proof. apply (run_sound [] 95 _ _ carrier_comparison_context_typed). vm_compute. reflexivity. Qed.

Local Definition carrier_comparison S A B h i :=
  carrier_comparison_template[! [i; A; reflexive_leg_comparison S B h;
    ChiPullbackObjectEquality.reflexive_leg S B h; h; B; S]].

Local Lemma carrier_comparison_typed Sigma Gamma S A B h i :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma (carrier_comparison S A B h i)
    (projection_comparison S A B h (cong_T star A B i) (ChiPullbackObjectEquality.change_carrier S A B h i))).
Proof.
  intros registry S_type A_type B_type h_type i_type.
  pose proof (derivable_registry_extension [] Sigma _ carrier_comparison_template_typed) as template.
  pose proof (ChiPullbackObjectEquality.reflexive_leg_typed Sigma Gamma S B h registry S_type B_type h_type) as first.
  pose proof (reflexive_leg_comparison_typed Sigma Gamma S B h registry S_type B_type h_type) as second.
  set (args := [i; A; reflexive_leg_comparison S B h;
    ChiPullbackObjectEquality.reflexive_leg S B h; h; B; S]).
  assert (input : derivable Sigma (j_sub Gamma args carrier_comparison_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, carrier_comparison_context. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ S_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as instance.
  rewrite projection_comparison_substitution, ChiPullbackObjectEquality.carrier_change_substitution in instance.
  unfold cong_T in instance. rewrite subst_arrow_of in instance. exact instance.
Qed.

Definition pullback_inverse_map_comparison S A B h m i j :=
  leg_comparison S A B h (cong_T star A B i) (ChiPullbackObjectEquality.change_carrier S A B h i)
    (carrier_comparison S A B h i) m j.

Theorem pullback_inverse_map_comparison_typed Sigma Gamma S A B h m i j :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma j (Inv2 A B m i)) ->
  let P := pull_sg S A B h m in
  derivable Sigma (j_tm Gamma (pullback_inverse_map_comparison S A B h m i j)
    (Inv2 (gen P 0) S (gen P 1) (pullback_inverse_object_equality S A B h m i j))).
Proof.
  intros registry S_type A_type B_type h_type m_type i_type j_type P.
  exact (leg_comparison_typed Sigma Gamma S A B h (cong_T star A B i) _ _ m j
    registry S_type A_type B_type h_type (object_arrow_typed Sigma Gamma A B i A_type B_type i_type)
    (ChiPullbackObjectEquality.change_carrier_typed Sigma Gamma S A B h i registry S_type A_type B_type h_type i_type)
    (carrier_comparison_typed Sigma Gamma S A B h i registry S_type A_type B_type h_type i_type) m_type j_type).
Qed.

Section ChosenLift.
Context (variance : sign) (side : side) (X : tm) (G : list tm).
Local Definition L := chosen_chi_left variance side X G.
Local Definition R := chosen_chi_right variance side X G.
Local Definition forward := chosen_chi_forward variance side X G.

Definition chosen_chi_pullback_map_comparison S h :=
  pullback_inverse_map_comparison S L R h forward (part_of G 6) (part_of G 7).

Theorem chosen_chi_pullback_map_comparison_typed Sigma Gamma S h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma h (mapT S R)) ->
  let P := pull_sg S L R h forward in
  derivable Sigma (j_tm Gamma (chosen_chi_pullback_map_comparison S h)
    (Inv2 (gen P 0) S (gen P 1) (chosen_chi_pullback_object_equality variance side X G S h))).
Proof.
  intros registry X_type family S_type h_type P.
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & i_type & j_type).
  exact (pullback_inverse_map_comparison_typed Sigma Gamma S L R h forward (part_of G 6) (part_of G 7)
    registry S_type L_type R_type h_type chi_type i_type j_type).
Qed.
End ChosenLift.
