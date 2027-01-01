(* Instantiate source-square compatibility at the pullback comparison (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution Def19FamilyBoundaryActions
  FullStarSourceChangeTyping FullStarSourceSquareComparison InverseResidualSubstitution
  PasteSubstitution Presupposition ProductProjectionTyping PullbackFormation PullbackSquareProjectionCompatibility
  RunSound SourceSubstitution SubstitutionJudgment TermFormation TransportSourcePullback TransportSourceSquare.
Import ListNotations.

Local Definition square_type E S_ X p b W h :=
  let Q := gen (pull_sg E W X p (thenm W S_ X h b)) in
  eqm (Q 0) X (thenm (Q 0) E X (Q 1) p)
    (thenm (Q 0) S_ X (thenm (Q 0) W S_ (Q 2) h) b).

Local Lemma square_template Σ :
  let i := var in
  derivable Σ (j_tm FullStarSourceChangeTyping.parameters
    (hd (var 0) (pullback_source_args (i 6) (i 5) (i 4) (i 3) (i 2) (i 1) (i 0)))
    (square_type (i 6) (i 5) (i 4) (i 3) (i 2) (i 1) (i 0))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma source_lift_square_typed Σ Γ E S_ X p b W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) ->
  derivable Σ (j_tm Γ (hd (var 0) (pullback_source_args E S_ X p b W h))
    (square_type E S_ X p b W h)).
Proof.
  intros checked E_type S_type X_type W_type p_type b_type h_type.
  pose proof (square_template Σ) as template. cbn zeta in template.
  set (args := [h;W;b;p;X;S_;E]).
  assert (arguments : derivable Σ (j_sub Γ args FullStarSourceChangeTyping.parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, FullStarSourceChangeTyping.parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments template) as instance.
  change (derivable Σ (j_tm Γ (hd (var 0) (sub_args (at_ args)
    (pullback_source_args (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))))
    ((square_type (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))[^args]))) in instance.
  unfold square_type, eqm, mapT in instance. cbn zeta in instance.
  rewrite filler_source_args_substitution, subst_eqT, InverseResidualSubstitution.subst_maps in instance.
  cbn [sub_args map] in instance.
  rewrite !subst_thenm, !subst_pull_part, !subst_thenm in instance.
  exact instance.
Qed.

Local Opaque thenm pull_sg pullback_square_projection_compatibility source_square_compatibility.
Theorem full_star_actual_source_square_typed Σ Γ E S_ X p b W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) ->
  let P := gen (pull_sg E S_ X p b) in
  let Q := gen (pull_sg E W X p (thenm W S_ X h b)) in
  let M := P 0 in let N := Q 0 in
  let k := pullback_source_map E S_ X p b W h in
  let q := thenm N W S_ (Q 2) h in
  let sq := hd (var 0) (pullback_source_args E S_ X p b W h) in
  let eb := pullback_source_total_comparison E S_ X p b W h in
  let db := pullback_source_base_comparison E S_ X p b W h in
  let agree := pullback_square_projection_compatibility E S_ X p b N (Q 1) q sq in
  derivable Σ (j_tm Γ (source_square_compatibility N M E S_ X k (P 1) (P 2)
    p b (P 3) q (Q 1) sq eb db agree)
    (TransportSourceSquare.square_type N M E S_ X k (P 1) (P 2) p b (P 3) q (Q 1) sq eb db)).
Proof.
  intros checked E_type S_type X_type W_type p_type b_type h_type P Q M N k q sq eb db agree.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as hb_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hb_type) as N_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_total.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hb_type) as N_total.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type)
    as [M_base M_square].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hb_type)
    as [N_base _].
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type S_type N_base h_type) as q_type.
  pose proof (source_lift_square_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type b_type h_type) as sq_type.
  pose proof (full_star_source_change_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type b_type h_type) as source.
  apply Forall_cons_iff in source as [k_type source].
  apply Forall_cons_iff in source as [eb_type source].
  apply Forall_cons_iff in source as [db_type _].
  pose proof (pullback_square_projection_compatibility_typed E S_ X p b N (Q 1) q sq Σ Γ checked
    E_type S_type X_type p_type b_type N_type N_total q_type sq_type) as agree_type.
  change (derivable Σ (j_tm Γ agree
    (TransportSourceSquare.projection_data N M E S_ X k (P 1) (P 2) p b (P 3) q (Q 1) sq eb db))) in agree_type.
  exact (full_star_source_square_compatibility_typed Σ Γ N M E S_ X k (P 1) (P 2)
    p b (P 3) q (Q 1) sq eb db agree checked N_type M_type E_type S_type X_type
    k_type M_total M_base p_type b_type M_square q_type N_total sq_type eb_type db_type agree_type).
Qed.
