(* The section of the pullback projection obtained from an invertible χ. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution
  FibrationCommaFormation FibrationPremiseTyping IdentityPullbackSlice Presupposition ProductProjectionTyping
  PullbackFormation ResidualFormation ResultTypeFormation RunSound SelfPullProjectionCoherences SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiIdentityMaps LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition retraction_parameters :=
  [star; star; Inv1 (v 0) (v 1); mapT (v 0) (v 1); Inv2 (v 0) (v 1) (v 3) (v 2)].
Local Definition retraction_type A B i m :=
  eqm B B (thenm B A B (slice_inverse A B i) m) (id_ob B).
Local Definition map_retraction A B i m j :=
  gencoh retraction_parameters (retraction_type (v 0) (v 1) (v 2) (v 3)) [A; B; i; m; j].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma retraction_context_typed : derivable [] (j_ctx (tel_ctx retraction_parameters)).
Proof. apply (run_sound [] 34 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma retraction_template :
  derivable [] (j_tm (tel_ctx retraction_parameters)
    (map_retraction (v 4) (v 3) (v 2) (v 1) (v 0)) (retraction_type (v 4) (v 3) (v 2) (v 1))).
Proof. apply (run_sound [] 38 _ _ retraction_context_typed). vm_compute. reflexivity. Qed.

Local Lemma map_retraction_typed Sigma Gamma A B i m j :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma j (Inv2 A B m i)) ->
  derivable Sigma (j_tm Gamma (map_retraction A B i m j) (retraction_type A B i m)).
Proof.
  intros registry A_type B_type i_type m_type j_type.
  pose proof (derivable_registry_extension [] Sigma _ retraction_template) as right.
  assert (arguments : derivable Sigma (j_args Gamma [j; m; i; B; A] (tel_ctx retraction_parameters))).
  { repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_type). }
  apply (substitute_complete_term Sigma registry (tel_ctx retraction_parameters) Gamma [j; m; i; B; A]
    (map_retraction (v 4) (v 3) (v 2) (v 1) (v 0)) (retraction_type (v 4) (v 3) (v 2) (v 1))); [|exact right].
  apply substitution_iff. split; [exact (term_context _ _ _ _ right)|exact arguments].
Qed.

Section SectionMap.
Context (S A B h m i j : tm).
Local Definition P := pull_sg S A B h m.
Local Definition K := gen P 0.
Local Definition q := gen P 1.
Local Definition backward := slice_inverse A B i.
Local Definition leg := thenm S B A h backward.
Local Definition right := map_retraction A B i m j.

Local Definition square :=
  SelfPull.Hc S B A B h backward m (id_ob B) right h (unit_r S B h)
    (thenm S S B (id_ob S) h) (unit_l S B h).

Definition pullback_inverse_section := into_pull S A B h m S (id_ob S) leg square.
Definition pullback_inverse_section_triangle := cone_beta P [square; leg; id_ob S; S] 1.

Local Lemma square_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma backward (mapT B A)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma right (retraction_type A B i m)) ->
  derivable Sigma (j_tm Gamma square
    (eqm S B (thenm S S B (id_ob S) h) (thenm S A B leg m))).
Proof.
  intros S_type A_type B_type h_type backward_type m_type right_type.
  pose proof (object_identity_typed Sigma Gamma B B_type) as one_B.
  pose proof (object_identity_typed Sigma Gamma S S_type) as one_S.
  exact (Hc_typed Sigma Gamma S B A B h backward m (id_ob B) right h (unit_r S B h)
    (thenm S S B (id_ob S) h) (unit_l S B h)
    S_type B_type A_type B_type h_type backward_type m_type one_B right_type h_type
    (unit_r_typed Sigma Gamma S B h S_type B_type h_type)
    (thenm_typed Sigma Gamma S S B (id_ob S) h S_type S_type B_type one_S h_type)
    (left_unit_typed Sigma Gamma S B h S_type B_type h_type)).
Qed.

Theorem pullback_inverse_section_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma h (mapT S B)) ->
  derivable Sigma (j_tm Gamma m (mapT A B)) ->
  derivable Sigma (j_tm Gamma i (Inv1 A B)) ->
  derivable Sigma (j_tm Gamma j (Inv2 A B m i)) ->
  derivable Sigma (j_tm Gamma pullback_inverse_section (mapT S K)) /\
  derivable Sigma (j_tm Gamma pullback_inverse_section_triangle
    (eqm S S (thenm S K S pullback_inverse_section q) (id_ob S))).
Proof.
  intros registry S_type A_type B_type h_type m_type i_type j_type.
  pose proof (slice_inverse_map_typed Sigma Gamma A B i A_type B_type i_type) as backward_type.
  pose proof (map_retraction_typed Sigma Gamma A B i m j registry A_type B_type i_type m_type j_type) as right_type.
  pose proof (thenm_typed Sigma Gamma S B A h backward S_type B_type A_type h_type backward_type) as leg_type.
  pose proof (object_identity_typed Sigma Gamma S S_type) as one.
  pose proof (square_typed Sigma Gamma S_type A_type B_type h_type backward_type m_type right_type) as comparison.
  split.
  - exact (into_pull_typed Sigma Gamma S A B h m S (id_ob S) leg square
      registry S_type A_type B_type h_type m_type S_type one leg_type comparison).
  - exact (pull_projection_beta_typed Sigma Gamma S A B h m S (id_ob S) leg square true
      registry S_type A_type B_type h_type m_type S_type one leg_type comparison).
Qed.
End SectionMap.

Section ChosenLift.
Context (variance : sign) (side : side) (X : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition i := part_of G 6.
Local Definition j := part_of G 7.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Definition chosen_chi_left := gen (Lsg variance side T E a) 0.
Definition chosen_chi_right := gen (Rsg variance side E X p T u a ell) 0.
Definition chosen_chi_forward := chi variance side E X p T u a ell.

Definition chosen_chi_pullback_section S h :=
  pullback_inverse_section S chosen_chi_left chosen_chi_right h chosen_chi_forward i j.
Definition chosen_chi_pullback_section_triangle S h :=
  pullback_inverse_section_triangle S chosen_chi_left chosen_chi_right h chosen_chi_forward i j.

Theorem chosen_chi_inverse_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma chosen_chi_left star) /\
  derivable Sigma (j_tm Gamma chosen_chi_right star) /\
  derivable Sigma (j_tm Gamma chosen_chi_forward (mapT chosen_chi_left chosen_chi_right)) /\
  derivable Sigma (j_tm Gamma i (Inv1 chosen_chi_left chosen_chi_right)) /\
  derivable Sigma (j_tm Gamma j (Inv2 chosen_chi_left chosen_chi_right chosen_chi_forward i)).
Proof.
  intros registry X_type family.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  pose proof (chi_map_typed Sigma Gamma variance side E X p T u a ell registry E_type X_type p_type T_type u_type
    (part_type 2 ltac:(cbv; lia)) (part_type 4 ltac:(cbv; lia))) as chi_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry chi_type)) as types.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [chosen_chi_left] chosen_chi_right) types)
    as (_ & right_type & left_types).
  exact (conj (Forall_inv left_types) (conj right_type (conj chi_type
    (conj (part_type 6 ltac:(cbv; lia)) (part_type 7 ltac:(cbv; lia)))))).
Qed.

Theorem chosen_chi_pullback_section_typed Sigma Gamma S h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma h (mapT S chosen_chi_right)) ->
  let P := pull_sg S chosen_chi_left chosen_chi_right h chosen_chi_forward in
  let section := chosen_chi_pullback_section S h in
  derivable Sigma (j_tm Gamma section (mapT S (gen P 0))) /\
  derivable Sigma (j_tm Gamma (chosen_chi_pullback_section_triangle S h)
    (eqm S S (thenm S (gen P 0) S section (gen P 1)) (id_ob S))).
Proof.
  intros registry X_type family S_type h_type P section.
  destruct (chosen_chi_inverse_data_typed Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & i_type & j_type).
  exact (pullback_inverse_section_typed S chosen_chi_left chosen_chi_right h chosen_chi_forward i j Sigma Gamma
    registry S_type L_type R_type h_type chi_type i_type j_type).
Qed.
End ChosenLift.
