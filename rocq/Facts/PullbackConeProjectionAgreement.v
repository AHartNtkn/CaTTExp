(* A commuting square of projected maps supplies the cone comparison's square premise. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation PullbackSquarePastingLaws Presupposition ProductProjectionTyping
  PullbackConeComparison PullbackFormation PullbackSquareNaturality RebasedPullbackLeg ResultTypeFormation
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnpasteRebasedPullbackSquare.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Section ProjectionComparison.
Context (E S X p t W a b z k left_beta right_beta : tm).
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
Local Definition a0 := thenm W E X map_E p.
Local Definition b0 := thenm W S X map_S t.
Local Definition a1 := thenm W E X a p.
Local Definition b1 := thenm W S X b t.
Local Definition assoc_E := assoc3 W U E X k e p.
Local Definition assoc_S := assoc3 W U S X k q t.
Local Definition w := wh W U X k e_X q_X (gen P 3).
Local Definition post_left := term (postc (Cel (Hm W E map_E a) left_beta) X p).
Local Definition post_right := term (postc (Cel (Hm W S map_S b) right_beta) X t).

Definition pullback_cone_projection_commutes :=
  pasted_square_cancellation_type W X a0 b0 A B a1 b1 assoc_E assoc_S post_left post_right z w.

Local Definition args := [z; b; a; W].
Local Definition first_part := part_at P args 1.
Local Definition second_part := part_at P args 2.
Local Definition h1 := pullback_cone_first_morphism E S X p t W a b z k left_beta.
Local Definition h2 := pullback_cone_second_morphism E S X p t W a b z k left_beta right_beta.
Local Definition first_args := [k; U].
Local Definition second_args := [h1; k; e; U].
Local Definition drop1 := drop_ first_part first_args.
Local Definition drop2 := drop_ second_part second_args.
Local Definition L := Lc W U E X k e p (carried_ first_part first_args) a h1 drop1.
Local Definition R := Lc W U S X k q t (carried_ second_part second_args) b h2 drop2.
Local Definition eq_L := rebased_pullback_leg W U E X k e p (carried_ first_part first_args) a drop1 left_beta.
Local Definition eq_R := rebased_pullback_leg W U S X k q t (carried_ second_part second_args) b drop2 right_beta.

Context (h : tm).
Definition pullback_cone_projection_agreement :=
  unpaste_rebased_pullback_square W X a0 b0 A B a1 b1 assoc_E assoc_S post_left post_right z L R eq_L eq_R w h.

Local Lemma agreement_type_shape :
  unpaste_rebased_pullback_square_type W X A B a1 b1 z L R w =
  pullback_cone_projection_square_agreement E S X p t W a b z k left_beta right_beta.
Proof.
  cbv [unpaste_rebased_pullback_square_type UnpasteRebasedPullbackSquare.step0 pullback_cone_projection_square_agreement
    pullback_cone_square_agreement PullbackConeComparison.left_at PullbackConeComparison.right_at
    PullbackConeComparison.left PullbackConeComparison.right PullbackConeComparison.pasted PullbackConeComparison.restricted
    PullbackConeComparison.P PullbackConeComparison.U PullbackConeComparison.a PullbackConeComparison.b
    pullback_square_paste PullbackSquareNaturality.part first_args second_args first_part second_part
    args drop1 drop2 L R w A B e_X q_X a1 b1 e q U P].
  reflexivity.
Qed.

Theorem pullback_cone_projection_agreement_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (eqm W X a1 b1)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma left_beta (eqm W E map_E a)) ->
  derivable Sigma (j_tm Gamma right_beta (eqm W S map_S b)) ->
  derivable Sigma (j_tm Gamma h pullback_cone_projection_commutes) ->
  derivable Sigma (j_tm Gamma pullback_cone_projection_agreement
    (pullback_cone_projection_square_agreement E S X p t W a b z k left_beta right_beta)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type a_type b_type z_type k_type left_type right_type h_type.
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
  pose proof (thenm_typed Sigma Gamma W E X map_E p W_type E_type X_type map_E_type p_type) as a0_type.
  pose proof (thenm_typed Sigma Gamma W S X map_S t W_type S_type X_type map_S_type t_type) as b0_type.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as a1_type.
  pose proof (thenm_typed Sigma Gamma W S X b t W_type S_type X_type b_type t_type) as b1_type.
  pose proof (assoc3_typed Sigma Gamma W U E X k e p W_type U_type E_type X_type k_type e_type p_type) as assoc_E_type.
  pose proof (assoc3_typed Sigma Gamma W U S X k q t W_type U_type S_type X_type k_type q_type t_type) as assoc_S_type.
  pose proof (wh_typed Sigma Gamma W U X k e_X q_X (gen P 3) registry W_type U_type X_type
    k_type e_X_type q_X_type square_type) as w_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X map_E a left_beta p
    registry W_type E_type X_type map_E_type a_type left_type p_type) as post_left_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W S X map_S b right_beta t
    registry W_type S_type X_type map_S_type b_type right_type t_type) as post_right_type.
  destruct (pull_first_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U k
    registry E_type W_type a_type U_type k_type) as [first_carried first_drop].
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma E a (carried_ first_part first_args)
    map_E drop1 left_beta registry W_type E_type a_type first_carried map_E_type first_drop left_type) as h1_type.
  destruct (pull_second_part_drop_typed Sigma Gamma E S (var 0) W a b (var 0) U e k h1
    registry E_type S_type W_type a_type b_type U_type e_type k_type h1_type)
    as [second_carried second_drop].
  pose proof (rebased_pullback_leg_typed Sigma Gamma W U E X k e p (carried_ first_part first_args) a drop1 left_beta
    W_type U_type E_type X_type k_type e_type p_type first_carried a_type first_drop left_type) as L_eq.
  pose proof (rebased_pullback_leg_typed Sigma Gamma W U S X k q t (carried_ second_part second_args) b drop2 right_beta
    W_type U_type S_type X_type k_type q_type t_type second_carried b_type second_drop right_type) as R_eq.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry L_eq))) as [L_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry R_eq))) as [R_type _].
  rewrite <- agreement_type_shape.
  exact (unpaste_rebased_pullback_square_typed W X a0 b0 A B a1 b1 assoc_E assoc_S post_left post_right z L R eq_L eq_R w h
    Sigma Gamma registry W_type X_type a0_type b0_type A_type B_type a1_type b1_type assoc_E_type assoc_S_type
    post_left_type post_right_type z_type L_type R_type L_eq R_eq w_type h_type).
Qed.
End ProjectionComparison.
