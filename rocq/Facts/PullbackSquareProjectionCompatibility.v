(* The pullback square agrees with the supplied square after projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation PastedPullbackLeg PastedSquareCancellation
  ProductProjectionTyping PullbackFormation PullbackSquareComponent PullbackSquareNaturality PullbackSquarePasting
  SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences SourceSubstitution SphereBridgeTyping.
Import ListNotations.

Section SquareProjection.
Context (E S X p t W e x z : tm).
Local Definition P := pull_sg E S X p t.
Local Definition args := [z; x; e; W].
Local Definition U := gen P 0.
Local Definition u := gen P 1.
Local Definition v := gen P 2.
Local Definition k := lft P args 0.
Local Definition h := lft P args 1.
Local Definition j := lft P args 2.
Local Definition map_E := thenm W U E k u.
Local Definition map_S := thenm W U S k v.
Local Definition u_X := thenm U E X u p.
Local Definition v_X := thenm U S X v t.
Local Definition left := thenm W E X map_E p.
Local Definition right := thenm W S X map_S t.
Local Definition L := thenm W U X k u_X.
Local Definition R := thenm W U X k v_X.
Local Definition left_given := thenm W E X e p.
Local Definition right_given := thenm W S X x t.
Local Definition assoc_E := assoc3 W U E X k u p.
Local Definition assoc_S := assoc3 W U S X k v t.
Local Definition beta_E := cone_beta P args 1.
Local Definition beta_S := cone_beta P args 2.
Local Definition post_E := term (postc (Cel (Hm W E map_E e) beta_E) X p).
Local Definition post_S := term (postc (Cel (Hm W S map_S x) beta_S) X t).
Local Definition restricted := wh W U X k u_X v_X (gen P 3).
Local Definition part_E := part_at P args 1.
Local Definition part_S := part_at P args 2.
Local Definition args_E := [k; U].
Local Definition args_S := [h; k; u; U].
Local Definition left_paste := Lc W U E X k u p (carried_ part_E args_E) e h (drop_ part_E args_E).
Local Definition right_paste := Lc W U S X k v t (carried_ part_S args_S) x j (drop_ part_S args_S).
Local Definition left_comparison :=
  pasted_pullback_leg_comparison W U E X k u p (carried_ part_E args_E) e h (drop_ part_E args_E).
Local Definition right_comparison :=
  pasted_pullback_leg_comparison W U S X k v t (carried_ part_S args_S) x j (drop_ part_S args_S).

Local Lemma beta_E_shape :
  beta_E = span (mH W E) (carried_ part_E args_E) map_E e h (drop_ part_E args_E).
Proof.
  assert (H : type_ part_E = mH W E).
  { change (mH W ((wk (length [W]) E)[! [W]]) = mH W E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold beta_E.
  change (glue (type_ part_E) [carried_ part_E args_E; thenm W U (output (type_ part_E)) k u; e]
     [(0, 1, h); (0, 2, drop_ part_E args_E)] 1 2 =
    span (mH W E) (carried_ part_E args_E) map_E e h (drop_ part_E args_E)).
  now rewrite H.
Qed.

Local Lemma beta_S_shape :
  beta_S = span (mH W S) (carried_ part_S args_S) map_S x j (drop_ part_S args_S).
Proof.
  assert (H : type_ part_S = mH W S).
  { change (mH W ((wk (length [e; W]) S)[! [e; W]]) = mH W S).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold beta_S.
  change (glue (type_ part_S) [carried_ part_S args_S; thenm W U (output (type_ part_S)) k v; x]
     [(0, 1, j); (0, 2, drop_ part_S args_S)] 1 2 =
    span (mH W S) (carried_ part_S args_S) map_S x j (drop_ part_S args_S)).
  now rewrite H.
Qed.

Definition pullback_square_projection_compatibility_type :=
  pasted_square_cancellation_type W X left right L R left_given right_given assoc_E assoc_S post_E post_S z restricted.

Definition pullback_square_projection_compatibility :=
  pasted_square_cancellation W X left right L R left_given right_given assoc_E assoc_S post_E post_S z
    left_paste right_paste left_comparison right_comparison restricted (pullback_restricted_square E S X p t W e x z).

Local Lemma restricted_square_type_shape :
  pullback_restricted_square_type E S X p t W e x z =
  eqq W X L R restricted (three (mH W X) L left_given right_given R left_paste z right_paste).
Proof.
  cbv [pullback_restricted_square_type PullbackSquarePasting.A PullbackSquarePasting.B
    PullbackSquarePasting.restricted PullbackSquarePasting.pasted PullbackSquarePasting.left PullbackSquarePasting.right
    PullbackSquarePasting.U PullbackSquarePasting.a PullbackSquarePasting.b PullbackSquarePasting.k
    PullbackSquarePasting.i PullbackSquarePasting.j PullbackSquarePasting.P PullbackSquarePasting.args
    pullback_square_paste PullbackSquareNaturality.part L R restricted left_given right_given left_paste
    right_paste u_X v_X args_E args_S part_E part_S U u v h j k P args].
  reflexivity.
Qed.

Theorem pullback_square_projection_compatibility_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W S)) ->
  derivable Σ (j_tm Γ z (eqm W X left_given right_given)) ->
  derivable Σ (j_tm Γ pullback_square_projection_compatibility pullback_square_projection_compatibility_type).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type z_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as u_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [v_type square_type].
  pose proof (into_pull_typed Σ Γ E S X p t W e x z registry E_type S_type X_type p_type t_type
    W_type e_type x_type z_type) as k_type.
  pose proof (thenm_typed Σ Γ W U E k u W_type U_type E_type k_type u_type) as map_E_type.
  pose proof (thenm_typed Σ Γ W U S k v W_type U_type S_type k_type v_type) as map_S_type.
  pose proof (thenm_typed Σ Γ U E X u p U_type E_type X_type u_type p_type) as u_X_type.
  pose proof (thenm_typed Σ Γ U S X v t U_type S_type X_type v_type t_type) as v_X_type.
  pose proof (thenm_typed Σ Γ W E X map_E p W_type E_type X_type map_E_type p_type) as left_type.
  pose proof (thenm_typed Σ Γ W S X map_S t W_type S_type X_type map_S_type t_type) as right_type.
  pose proof (thenm_typed Σ Γ W U X k u_X W_type U_type X_type k_type u_X_type) as L_type.
  pose proof (thenm_typed Σ Γ W U X k v_X W_type U_type X_type k_type v_X_type) as R_type.
  pose proof (thenm_typed Σ Γ W E X e p W_type E_type X_type e_type p_type) as left_given_type.
  pose proof (thenm_typed Σ Γ W S X x t W_type S_type X_type x_type t_type) as right_given_type.
  pose proof (assoc3_typed Σ Γ W U E X k u p W_type U_type E_type X_type k_type u_type p_type) as assoc_E_type.
  pose proof (assoc3_typed Σ Γ W U S X k v t W_type U_type S_type X_type k_type v_type t_type) as assoc_S_type.
  pose proof (pull_projection_beta_typed Σ Γ E S X p t W e x z true
    registry E_type S_type X_type p_type t_type W_type e_type x_type z_type) as beta_E_type.
  pose proof (pull_projection_beta_typed Σ Γ E S X p t W e x z false
    registry E_type S_type X_type p_type t_type W_type e_type x_type z_type) as beta_S_type.
  pose proof (sphere_post_equation_typed Σ Γ W E X map_E e beta_E p
    registry W_type E_type X_type map_E_type e_type beta_E_type p_type) as post_E_type.
  pose proof (sphere_post_equation_typed Σ Γ W S X map_S x beta_S t
    registry W_type S_type X_type map_S_type x_type beta_S_type t_type) as post_S_type.
  destruct (pullback_map_components_typed E S X p t W e x z Σ Γ k_type) as [h_type j_type].
  destruct (pull_first_part_drop_typed Σ Γ E S (var 0) W e x (var 0) U k
    registry E_type W_type e_type U_type k_type) as [first_carried first_drop].
  destruct (pull_second_part_drop_typed Σ Γ E S (var 0) W e x (var 0) U u k h
    registry E_type S_type W_type e_type x_type U_type u_type k_type h_type) as [second_carried second_drop].
  pose proof (Lc_typed Σ Γ W U E X k u p (carried_ part_E args_E) e h (drop_ part_E args_E)
    W_type U_type E_type X_type k_type u_type p_type first_carried e_type h_type first_drop) as left_paste_type.
  pose proof (Lc_typed Σ Γ W U S X k v t (carried_ part_S args_S) x j (drop_ part_S args_S)
    W_type U_type S_type X_type k_type v_type t_type second_carried x_type j_type second_drop) as right_paste_type.
  pose proof (pasted_pullback_leg_comparison_typed Σ Γ W U E X k u p (carried_ part_E args_E) e h (drop_ part_E args_E)
    W_type U_type E_type X_type k_type u_type p_type first_carried e_type h_type first_drop) as left_comparison_type.
  pose proof (pasted_pullback_leg_comparison_typed Σ Γ W U S X k v t (carried_ part_S args_S) x j (drop_ part_S args_S)
    W_type U_type S_type X_type k_type v_type t_type second_carried x_type j_type second_drop) as right_comparison_type.
  pose proof (wh_typed Σ Γ W U X k u_X v_X (gen P 3) registry W_type U_type X_type k_type
    u_X_type v_X_type square_type) as restricted_type.
  pose proof (pullback_restricted_square_typed E S X p t W e x z Σ Γ registry E_type S_type X_type p_type t_type
    W_type e_type x_type z_type) as restricted_comparison_type.
  assert (left_eq : derivable Σ (j_tm Γ left_comparison
    (eqq W X L left_given left_paste
      (PastedSquareCancellation.comparison_span W X left L left_given assoc_E post_E)))).
  { unfold post_E. rewrite beta_E_shape. exact left_comparison_type. }
  assert (right_eq : derivable Σ (j_tm Γ right_comparison
    (eqq W X R right_given right_paste
      (PastedSquareCancellation.comparison_span W X right R right_given assoc_S post_S)))).
  { unfold post_S. rewrite beta_S_shape. exact right_comparison_type. }
  assert (pasting : derivable Σ (j_tm Γ (pullback_restricted_square E S X p t W e x z)
    (eqq W X L R restricted (three (mH W X) L left_given right_given R left_paste z right_paste)))).
  { now rewrite restricted_square_type_shape in restricted_comparison_type. }
  unfold pullback_square_projection_compatibility, pullback_square_projection_compatibility_type.
  exact (pasted_square_cancellation_typed Σ Γ W X left right L R left_given right_given assoc_E assoc_S post_E post_S
    z left_paste right_paste left_comparison right_comparison restricted (pullback_restricted_square E S X p t W e x z)
    W_type X_type left_type right_type L_type R_type left_given_type right_given_type assoc_E_type assoc_S_type
    post_E_type post_S_type z_type left_paste_type right_paste_type
    left_eq right_eq restricted_type pasting).
Qed.
End SquareProjection.
