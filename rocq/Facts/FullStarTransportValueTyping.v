(* The chosen transport map and relative equation at a full carrier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate FibrationCommaFormation FibrationPremiseTyping
  FullStarCommaPoint FullStarTransportProjection ProductProjectionTyping PullbackFormation.
Import ListNotations.

Theorem full_star_transport_value_typed Σ Γ v s G S_ X u w r :
  definitions_ok Σ ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let P := pull_sg E S_ X p u in let V := gen P 0 in
  let transport := comma_pair F S_ X To u w r in
  derivable Σ (j_tm Γ (fst_ transport) (mapT V E)) /\
  derivable Σ (j_tm Γ (snd_ transport)
    (eqm V X (thenm V E X (fst_ transport) p) (thenm V S_ X (gen P 2) w))).
Proof.
  intros checked family X_type S_type u_type w_type r_type F E p P V transport.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (fibration_part_typed Σ Γ X v s G 2 family ltac:(repeat constructor)) as a_type.
  pose proof (fibration_part_typed Σ Γ X v s G 3 family ltac:(repeat constructor)) as o_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as V_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type)
    as [base _].
  pose proof (thenm_typed _ _ _ _ _ _ _ V_type S_type X_type base w_type) as destination.
  destruct (fibration_comma_typed Σ Γ v s E X p checked E_type X_type p_type) as (U_type & _ & coordinate & _).
  destruct (full_star_comma_point_typed Σ Γ v s E X p S_ u w r checked E_type X_type S_type p_type
    u_type w_type r_type) as (lift & _ & beta).
  pose proof (thenm_typed _ _ _ _ _ _ _ V_type U_type E_type lift a_type) as chosen.
  pose proof (transport_projection_cell_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    V_type U_type E_type X_type lift a_type p_type coordinate destination o_type beta) as square.
  destruct v; split; [exact chosen|exact square|exact chosen|exact square].
Qed.
