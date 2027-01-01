From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CompleteSubstitution.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require IdentityPullbackComparison.
From CaTTExp.Facts Require NamedTermSubstitution.
From CaTTExp.Facts Require ObjectArrowTyping.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require PullbackFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SelfPullFormation.
From CaTTExp.Facts Require SourceSubstitution.
From CaTTExp.Facts Require StructurePairSubstitution.
From CaTTExp.Facts Require SubstitutionContractions.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Derived Require ChiPullbackSection.

Module ChiPullbackObjectEquality.
(* The object equality of the pullback projection of an invertible χ. *)
Import Judgments.
Import CompleteSubstitution FibrationPremiseTyping IdentityPullbackComparison NamedTermSubstitution ObjectArrowTyping Presupposition PullbackFormation ResultTypeFormation RunSound SelfPullFormation SourceSubstitution StructurePairSubstitution SubstitutionContractions SubstitutionJudgment TermFormation.
Import ChiPullbackSection.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Definition projection_equality S A B h f := Inv1 (pull S A B h f) S.
Local Lemma projection_equality_substitution f S A B h m :
  sub_ty f (projection_equality S A B h m) = projection_equality (sub f S) (sub f A) (sub f B) (sub f h) (sub f m).
Proof. unfold projection_equality. now rewrite inv1_substitution, pull_substitution. Qed.

(* Vary the right leg along an equality of maps, keeping the other leg fixed. *)
Local Definition leg_context :=
  tel_ctx [star; star; star; mapT (v 0) (v 2); mapT (v 1) (v 2);
    projection_equality (v 0) (v 1) (v 2) (v 3) (v 4);
    mapT (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 6)].
Definition leg_motive S A B h :=
  projection_equality (wk 2 S) (wk 2 A) (wk 2 B) (wk 2 h) (v 1).
Definition leg_telescope A B f := ordinary_motive (ePt true 1 (mapT A B) f).
Definition change_leg S A B h f e g r :=
  con (leg_telescope A B f) (leg_motive S A B h) e [r; g].
Local Definition leg_template := change_leg (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Lemma change_leg_substitution f S A B h m e g r :
  sub f (change_leg S A B h m e g r) =
  change_leg (sub f S) (sub f A) (sub f B) (sub f h) (sub f m) (sub f e) (sub f g) (sub f r).
Proof.
  unfold change_leg, leg_telescope, leg_motive.
  rewrite SubstitutionContractions.substitute_con_syntax. cbn [motive_tel tel_size].
  rewrite projection_equality_substitution, !sub_wk_ambient. reflexivity.
Qed.

Local Lemma leg_context_typed : derivable [] (j_ctx leg_context).
Proof. apply (run_sound [] 65 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma leg_template_typed :
  derivable [] (j_tm leg_context leg_template (projection_equality (v 7) (v 6) (v 5) (v 4) (v 1))).
Proof. apply (run_sound [] 74 _ _ leg_context_typed). vm_compute. reflexivity. Qed.

Local Lemma change_leg_typed Sigma Gamma S A B h f e g r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma f (mapT A B)) ->
  derivable Sigma (j_tm Gamma e (projection_equality S A B h f)) ->
  derivable Sigma (j_tm Gamma g (mapT A B)) ->
  derivable Sigma (j_tm Gamma r (eqm A B f g)) ->
  derivable Sigma (j_tm Gamma (change_leg S A B h f e g r) (projection_equality S A B h g)).
Proof.
  intros registry S_type A_type B_type h_type f_type e_type g_type r_type.
  pose proof (derivable_registry_extension [] Sigma _ leg_template_typed) as template.
  set (args := [r; g; e; f; h; B; A; S]).
  assert (input : derivable Sigma (j_sub Gamma args leg_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, leg_context. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ S_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as instance.
  unfold leg_template in instance.
  rewrite projection_equality_substitution, change_leg_substitution in instance. exact instance.
Qed.

Definition identity_leg_part b S B h :=
  let K := pull S B B h (id_ob B) in
  let q := gen (pull_sg S B B h (id_ob B)) 1 in
  let s := self_m S B h in
  let r := self_pull_right_unit S B h in
  let l := cone_beta (pull_sg S B B h (id_ob B)) [swap_one S B h; h; id_ob S; S] 1 in
  inv b 0 star K S q s s l r.

Lemma identity_leg_part_typed Sigma Gamma b S B h :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma h (mapT S B)) ->
  let P := pull_sg S B B h (id_ob B) in
  derivable Sigma (j_tm Gamma (identity_leg_part b S B h)
    (if b then Inv2 (gen P 0) S (gen P 1) (identity_leg_part false S B h) else Inv1 (gen P 0) S)).
Proof.
  intros registry S_type B_type h_type.
  destruct (identity_pullback_comparison_typed Sigma Gamma S B h registry S_type B_type h_type)
    as [K_type _ s_type q_type _ _ l_type r_type _ _].
  set (K := pull S B B h (id_ob B)).
  set (q := gen (pull_sg S B B h (id_ob B)) 1).
  set (s := self_m S B h).
  set (r := self_pull_right_unit S B h).
  set (l := cone_beta (pull_sg S B B h (id_ob B)) [swap_one S B h; h; id_ob S; S] 1).
  assert (map_type : derivable Sigma (j_ty Gamma (mapT K S))) by
    exact (Logic.proj2 (term_presupposition _ _ _ _ registry q_type)).
  set (premises := [j_ty Gamma (mapT K S); j_side (s_gap Eq 0 star);
    j_tm Gamma q (mapT K S); j_tm Gamma s (mapT S K); j_tm Gamma s (mapT S K);
    j_tm Gamma l (eqm S S (thenm S K S s q) (id_ob S));
    j_tm Gamma r (eqm K K (thenm K S K q s) (id_ob K))]).
  assert (checked : Forall (derivable Sigma) premises).
  { unfold premises.
    constructor; [exact map_type|].
    constructor; [eapply derive; [apply r_side; split; [discriminate|now split]|constructor]|].
    constructor; [exact q_type|]. constructor; [exact s_type|]. constructor; [exact s_type|].
    constructor; [exact l_type|]. constructor; [exact r_type|constructor]. }
  destruct b; [eapply (derive Sigma _ premises)|eapply (derive Sigma _ premises)];
    [apply r_tm; reflexivity|exact checked|apply r_tm; reflexivity|exact checked].
Qed.

Definition reflexive_object_arrow B := cong_T star B B (reflT star B).
Definition reflexive_object_arrow_unit B :=
  gencoh [star] (eqm (v 0) (v 0) (id_ob (v 0)) (reflexive_object_arrow (v 0))) [B].
Local Lemma reflexive_object_arrow_unit_template :
  derivable [] (j_tm [star] (reflexive_object_arrow_unit (v 0))
    (eqm (v 0) (v 0) (id_ob (v 0)) (reflexive_object_arrow (v 0)))).
Proof. apply (run_sound [] 32 [] _ empty_context). vm_compute. reflexivity. Qed.

Lemma reflexive_object_arrow_unit_typed Sigma Gamma B :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma (reflexive_object_arrow_unit B) (eqm B B (id_ob B) (reflexive_object_arrow B))).
Proof.
  intros registry B_type.
  pose proof (derivable_registry_extension [] Sigma _ reflexive_object_arrow_unit_template) as template.
  assert (argument : derivable Sigma (j_sub Gamma [B] [star])).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|exact B_type].
    apply arguments_empty_iff. exact (term_context _ _ _ _ B_type). }
  exact (substitute_complete_term Sigma registry _ _ _ _ _ argument template).
Qed.

Definition reflexive_leg S B h :=
  change_leg S B B h (id_ob B) (identity_leg_part false S B h)
    (reflexive_object_arrow B) (reflexive_object_arrow_unit B).

Lemma reflexive_leg_typed Sigma Gamma S B h :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma (reflexive_leg S B h) (projection_equality S B B h (reflexive_object_arrow B))).
Proof.
  intros registry S_type B_type h_type.
  pose proof (reflexive_object_arrow_unit_typed Sigma Gamma B registry B_type) as unit.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry unit)) as equation_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ equation_type) as [one arrow].
  exact (change_leg_typed Sigma Gamma S B B h (id_ob B) (identity_leg_part false S B h) (reflexive_object_arrow B)
    (reflexive_object_arrow_unit B) registry S_type B_type B_type h_type one
    (identity_leg_part_typed Sigma Gamma false S B h registry S_type B_type h_type) arrow unit).
Qed.

(* Restrict the carrier equation to reflexivity, where the right leg is the identity up to equality. *)
Local Definition carrier_context :=
  tel_ctx [star; star; mapT (v 0) (v 1); projection_equality (v 0) (v 1) (v 1) (v 2) (reflexive_object_arrow (v 1));
    star; Inv1 (v 4) (v 1)].
Definition carrier_motive S B h :=
  projection_equality (wk 2 S) (v 1) (wk 2 B) (wk 2 h) (cong_T star (v 1) (wk 2 B) (v 0)).
Definition carrier_telescope B := ordinary_motive (ePt false 0 star B).
Definition carrier_change S A B h e i :=
  con (carrier_telescope B) (carrier_motive S B h) e [i; A].
Local Definition carrier_template := carrier_change (v 5) (v 1) (v 4) (v 3) (v 2) (v 0).

Lemma carrier_change_substitution f S A B h e i :
  sub f (carrier_change S A B h e i) =
  carrier_change (sub f S) (sub f A) (sub f B) (sub f h) (sub f e) (sub f i).
Proof.
  unfold carrier_change, carrier_telescope, carrier_motive.
  rewrite SubstitutionContractions.substitute_con_syntax. cbn [motive_tel tel_size].
  unfold cong_T. rewrite projection_equality_substitution, subst_arrow_of, !sub_wk_ambient.
  reflexivity.
Qed.

Local Lemma carrier_context_typed : derivable [] (j_ctx carrier_context).
Proof. apply (run_sound [] 65 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma carrier_template_typed :
  derivable [] (j_tm carrier_context carrier_template
    (projection_equality (v 5) (v 1) (v 4) (v 3) (cong_T star (v 1) (v 4) (v 0)))).
Proof. apply (run_sound [] 74 _ _ carrier_context_typed). vm_compute. reflexivity. Qed.

Definition change_carrier S A B h i := carrier_change S A B h (reflexive_leg S B h) i.

Lemma change_carrier_typed Sigma Gamma S A B h i :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) -> derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma (change_carrier S A B h i)
    (projection_equality S A B h (cong_T star A B i))).
Proof.
  intros registry S_type A_type B_type h_type i_type.
  pose proof (derivable_registry_extension [] Sigma _ carrier_template_typed) as template.
  pose proof (reflexive_leg_typed Sigma Gamma S B h registry S_type B_type h_type) as base.
  set (args := [i; A; reflexive_leg S B h; h; B; S]).
  assert (input : derivable Sigma (j_sub Gamma args carrier_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, carrier_context. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ S_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input template) as instance.
  unfold change_carrier.
  unfold carrier_template in instance. rewrite projection_equality_substitution, carrier_change_substitution in instance.
  unfold cong_T in instance. rewrite subst_arrow_of in instance. exact instance.
Qed.

Definition pullback_inverse_object_equality S A B h m i j :=
  change_leg S A B h (cong_T star A B i) (change_carrier S A B h i) m j.

Theorem pullback_inverse_object_equality_typed Sigma Gamma S A B h m i j :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma j (Inv2 A B m i)) ->
  derivable Sigma (j_tm Gamma (pullback_inverse_object_equality S A B h m i j)
    (Inv1 (pull S A B h m) S)).
Proof.
  intros registry S_type A_type B_type h_type m_type i_type j_type.
  exact (change_leg_typed Sigma Gamma S A B h (cong_T star A B i) (change_carrier S A B h i) m j
    registry S_type A_type B_type h_type (object_arrow_typed Sigma Gamma A B i A_type B_type i_type)
    (change_carrier_typed Sigma Gamma S A B h i registry S_type A_type B_type h_type i_type) m_type j_type).
Qed.

Section ChosenLift.
Context (variance : sign) (side : side) (X : tm) (G : list tm).
Local Definition L := chosen_chi_left variance side X G.
Local Definition R := chosen_chi_right variance side X G.
Local Definition forward := chosen_chi_forward variance side X G.

Definition chosen_chi_pullback_object_equality S h :=
  pullback_inverse_object_equality S L R h forward (part_of G 6) (part_of G 7).

Theorem chosen_chi_pullback_object_equality_typed Sigma Gamma S h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma h (mapT S R)) ->
  derivable Sigma (j_tm Gamma (chosen_chi_pullback_object_equality S h) (Inv1 (pull S L R h forward) S)).
Proof.
  intros registry X_type family S_type h_type.
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & i_type & j_type).
  exact (pullback_inverse_object_equality_typed Sigma Gamma S L R h forward (part_of G 6) (part_of G 7)
    registry S_type L_type R_type h_type chi_type i_type j_type).
Qed.
End ChosenLift.
End ChiPullbackObjectEquality.

Module ChiPullbackMapComparison.
(* The map of the transported object equality is the first pullback projection. *)
Import Judgments.
Import CompleteSubstitution NamedTermSubstitution ObjectArrowTyping Presupposition PullbackFormation ResultTypeFormation RunSound SourceSubstitution StructurePairSubstitution SubstitutionJudgment TermFormation.
Import ChiPullbackSection.
Import ChiPullbackObjectEquality.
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
End ChiPullbackMapComparison.
