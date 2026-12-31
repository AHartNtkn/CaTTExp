(* A map into the pullback agrees with the canonical cone of its projections. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation Presupposition ProductProjectionTyping
  PullbackConeComparison PullbackFormation PullbackReflexiveLegPasting PullbackSquareNaturality
  ResultTypeFormation SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences UnpastePullbackSquare.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm.

Section ConeReadout.
Context (E S X p t W k : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition map_E := thenm W U E k e.
Local Definition map_S := thenm W U S k q.
Local Definition e_X := thenm U E X e p.
Local Definition q_X := thenm U S X q t.
Local Definition A := thenm W U X k e_X.
Local Definition B := thenm W U X k q_X.
Local Definition a := thenm W E X map_E p.
Local Definition b := thenm W S X map_S t.
Local Definition l := assoc3 W U E X k e p.
Local Definition r := assoc3 W U S X k q t.
Local Definition w := wh W U X k e_X q_X (gen P 3).

Definition pullback_cone_readout_square := three (mH W X) a A B b l w r.
Definition pullback_cone_readout := into_pull E S X p t W map_E map_S pullback_cone_readout_square.

Local Definition cone_args := [pullback_cone_readout_square; map_S; map_E; W].
Local Definition first_part := part_at P cone_args 1.
Local Definition second_part := part_at P cone_args 2.
Local Definition first_args := [k; U].
Local Definition h1 := drop_ first_part first_args.
Local Definition second_args := [h1; k; e; U].
Local Definition h2 := drop_ second_part second_args.
Local Definition L := Lc W U E X k e p (carried_ first_part first_args) map_E h1 h1.
Local Definition R := Lc W U S X k q t (carried_ second_part second_args) map_S h2 h2.
Local Definition reverse_L := pullback_reflexive_leg_pasting W U E X k e p (carried_ first_part first_args) h1.
Local Definition reverse_R := pullback_reflexive_leg_pasting W U S X k q t (carried_ second_part second_args) h2.
Local Definition cancel := unpaste_pullback_square W X a b A B l r w L R reverse_L reverse_R.

Definition pullback_cone_readout_comparison :=
  pullback_cone_from_square E S X p t W map_E map_S pullback_cone_readout_square k h1 h2 cancel.

Local Lemma cancellation_type_shape :
  unpaste_pullback_square_type W X a b A B l r w L R =
  pullback_cone_square_agreement E S X p t W map_E map_S pullback_cone_readout_square k h1 h2.
Proof.
  cbv [unpaste_pullback_square_type pullback_cone_square_agreement
    PullbackConeComparison.left_at PullbackConeComparison.right_at PullbackConeComparison.left PullbackConeComparison.right
    PullbackConeComparison.pasted PullbackConeComparison.restricted PullbackConeComparison.P PullbackConeComparison.U
    PullbackConeComparison.a PullbackConeComparison.b pullback_square_paste PullbackSquareNaturality.part
    pullback_cone_readout_square cone_args first_part second_part first_args second_args L R A B e_X q_X a b w].
  reflexivity.
Qed.

Theorem pullback_cone_readout_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma pullback_cone_readout_comparison (eqm W U pullback_cone_readout k)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type k_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  pose proof (thenm_typed Sigma Gamma W U E k e W_type U_type E_type k_type e_type) as map_E_type.
  pose proof (thenm_typed Sigma Gamma W U S k q W_type U_type S_type k_type q_type) as map_S_type.
  pose proof (thenm_typed Sigma Gamma U E X e p U_type E_type X_type e_type p_type) as e_X_type.
  pose proof (thenm_typed Sigma Gamma U S X q t U_type S_type X_type q_type t_type) as q_X_type.
  pose proof (thenm_typed Sigma Gamma W U X k e_X W_type U_type X_type k_type e_X_type) as A_type.
  pose proof (thenm_typed Sigma Gamma W U X k q_X W_type U_type X_type k_type q_X_type) as B_type.
  pose proof (thenm_typed Sigma Gamma W E X map_E p W_type E_type X_type map_E_type p_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W S X map_S t W_type S_type X_type map_S_type t_type) as b_type.
  pose proof (assoc3_typed Sigma Gamma W U E X k e p W_type U_type E_type X_type k_type e_type p_type) as l_type.
  pose proof (assoc3_typed Sigma Gamma W U S X k q t W_type U_type S_type X_type k_type q_type t_type) as r_type.
  pose proof (wh_typed Sigma Gamma W U X k e_X q_X (gen P 3) registry W_type U_type X_type
    k_type e_X_type q_X_type square_type) as w_type.
  pose proof (three_typed Sigma Gamma W X a A B b l w r W_type X_type a_type A_type B_type b_type
    l_type w_type r_type) as readout_square_type.
  destruct (pull_first_part_drop_typed Sigma Gamma E S (var 0) W map_E map_S (var 0) U k
    registry E_type W_type map_E_type U_type k_type) as [first_carried first_drop].
  destruct (pull_second_part_drop_typed Sigma Gamma E S (var 0) W map_E map_S (var 0) U e k h1
    registry E_type S_type W_type map_E_type map_S_type U_type e_type k_type first_drop)
    as [second_carried second_drop].
  pose proof (pullback_reflexive_leg_pasting_typed Sigma Gamma W U E X k e p (carried_ first_part first_args) h1
    W_type U_type E_type X_type k_type e_type p_type first_carried first_drop) as L_eq.
  pose proof (pullback_reflexive_leg_pasting_typed Sigma Gamma W U S X k q t (carried_ second_part second_args) h2
    W_type U_type S_type X_type k_type q_type t_type second_carried second_drop) as R_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry L_eq))) as [L_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry R_eq))) as [R_type _].
  pose proof (unpaste_pullback_square_typed Sigma Gamma W X a b A B l r w L R reverse_L reverse_R
    W_type X_type a_type b_type A_type B_type l_type r_type w_type L_type R_type L_eq R_eq) as cancellation.
  rewrite cancellation_type_shape in cancellation.
  exact (pullback_cone_from_square_typed E S X p t W map_E map_S pullback_cone_readout_square k h1 h2 Sigma Gamma cancel
    registry E_type S_type X_type p_type t_type W_type map_E_type map_S_type readout_square_type k_type first_drop second_drop cancellation).
Qed.
End ConeReadout.
