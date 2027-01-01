(* Family maps obtained by restriction and lifted into a target pullback (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EndpointPathNormalForms FullStarSourceChangeTyping Presupposition
  ProductProjectionTyping PullbackFormation PullbackSquarePastingLaws SelfPullCellCoherences SelfPullSupportingCoherences
  SubstitutionJudgment TransportFamilyRestriction TransportSourceEndpoint TransportSourcePullback.
Import ListNotations.

Lemma three_endpoint_paths_typed Σ Γ W X a b c d l m n :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X b a)) -> derivable Σ (j_tm Γ m (eqm W X c b)) ->
  derivable Σ (j_tm Γ n (eqm W X d c)) ->
  derivable Σ (j_tm Γ (three_endpoint_paths W X a b c d l m n) (eqm W X d a)).
Proof.
  intros W_type X_type a_type b_type c_type d_type l_type m_type n_type.
  set (D := tel_ctx [star;star;mapT (var 0) (var 1);mapT (var 0) (var 1);
    mapT (var 0) (var 1);mapT (var 0) (var 1);
    eqm (var 0) (var 1) (var 2) (var 3);eqm (var 0) (var 1) (var 3) (var 4);
    eqm (var 0) (var 1) (var 4) (var 5)]).
  set (A := eqm (var 8) (var 7) (var 6) (var 3)).
  set (args := [l;m;n;a;b;c;d;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 28 21).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem restricted_family_map_typed Σ Γ F W H X h a b value :
  let E := fam_total F in let p := fam_map F in
  let P := pull_sg E H X p b in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  derivable Σ (j_tm Γ (fst_ value) (mapT (gen P 0) E)) ->
  derivable Σ (j_tm Γ (snd_ value) (eqm (gen P 0) X
    (thenm (gen P 0) E X (fst_ value) p) (thenm (gen P 0) H X (gen P 2) a))) ->
  let result := restricted_family_map F W H X h a b value in
  let Q := pull_sg E W X p (thenm W H X h b) in let N := gen Q 0 in
  derivable Σ (j_tm Γ (fst_ result) (mapT N E)) /\
  derivable Σ (j_tm Γ (snd_ result)
    (eqm N X (thenm N E X (fst_ result) p) (thenm N W X (gen Q 2) (thenm W H X h a)))).
Proof.
  intros E p P checked E_type X_type H_type W_type p_type h_type a_type b_type f_type c_type result Q N.
  set (M := gen P 0). set (k := pullback_source_map E H X p b W h).
  set (ak := thenm W H X h a). set (bk := thenm W H X h b).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ak_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bk_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bk_type) as N_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type)
    as [M_base _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bk_type)
    as [N_base _].
  pose proof (full_star_source_change_typed Σ Γ E H X p b W h checked E_type H_type X_type W_type
    p_type b_type h_type) as maps.
  pose proof (Forall_inv maps) as k_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type E_type k_type f_type) as w_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type E_type X_type f_type p_type) as left_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type H_type X_type M_base a_type) as old_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type N_base ak_type) as new_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type left_type) as before_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type old_type) as after_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type E_type X_type w_type p_type) as start_type.
  pose proof (full_star_target_projection_typed Σ Γ E H X p a b W h checked E_type H_type X_type W_type
    p_type a_type b_type h_type) as coordinate.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked N_type M_type X_type k_type left_type old_type c_type) as whisker.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ N_type M_type E_type X_type k_type f_type p_type) as assoc.
  split; [exact w_type|].
  exact (three_endpoint_paths_typed _ _ _ _ _ _ _ _ _ _ _ N_type X_type new_type after_type before_type
    start_type coordinate whisker assoc).
Qed.

Theorem family_map_into_pull_typed Σ Γ F W X a b value :
  let E := fam_total F in let p := fam_map F in
  let P := pull_sg E W X p b in let Q := pull_sg E W X p a in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ (fst_ value) (mapT (gen P 0) E)) ->
  derivable Σ (j_tm Γ (snd_ value) (eqm (gen P 0) X
    (thenm (gen P 0) E X (fst_ value) p) (thenm (gen P 0) W X (gen P 2) a))) ->
  let result := family_map_into_pull F W X a b value in
  derivable Σ (j_tm Γ (fst result) (mapT (gen P 0) (gen Q 0))) /\
  derivable Σ (j_tm Γ (snd result)
    (eqm (gen P 0) W (thenm (gen P 0) (gen Q 0) W (fst result) (gen Q 2)) (gen P 2))).
Proof.
  intros E p P Q checked E_type X_type W_type p_type a_type b_type f_type c_type result.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type) as P_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type)
    as [P_base _].
  split.
  - exact (into_pull_typed _ _ _ _ _ _ _ _ _ _ _ checked E_type W_type X_type p_type a_type P_type
      f_type P_base c_type).
  - exact (pull_projection_beta_typed _ _ _ _ _ _ _ _ _ _ _ false checked E_type W_type X_type p_type a_type
      P_type f_type P_base c_type).
Qed.
