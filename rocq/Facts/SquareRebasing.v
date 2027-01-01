(* Rebase a square of comparisons along comparisons at its four corners. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CubeComposition PullbackConeComparison SquarePastingAlgebra.

Theorem rebase_comparison_square Sigma Gamma W B a b x y z w X Y Z D
  top right left bottom top_new right_new left_new bottom_new src top_corner bottom_corner dst
  top_face right_face left_face bottom_face square :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma w (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma X (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma Y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma Z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma D (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma top (eqq W B a b x y)) ->
  derivable Sigma (j_tm Gamma right (eqq W B a b y w)) ->
  derivable Sigma (j_tm Gamma left (eqq W B a b x z)) ->
  derivable Sigma (j_tm Gamma bottom (eqq W B a b z w)) ->
  derivable Sigma (j_tm Gamma top_new (eqq W B a b X Y)) ->
  derivable Sigma (j_tm Gamma right_new (eqq W B a b Y D)) ->
  derivable Sigma (j_tm Gamma left_new (eqq W B a b X Z)) ->
  derivable Sigma (j_tm Gamma bottom_new (eqq W B a b Z D)) ->
  derivable Sigma (j_tm Gamma src (eqq W B a b x X)) ->
  derivable Sigma (j_tm Gamma top_corner (eqq W B a b y Y)) ->
  derivable Sigma (j_tm Gamma bottom_corner (eqq W B a b z Z)) ->
  derivable Sigma (j_tm Gamma dst (eqq W B a b w D)) ->
  derivable Sigma (j_tm Gamma top_face (eqT (eqq W B a b x Y) (compose_square W B a b x y Y top top_corner) (compose_square W B a b x X Y src top_new))) ->
  derivable Sigma (j_tm Gamma right_face (eqT (eqq W B a b y D) (compose_square W B a b y w D right dst) (compose_square W B a b y Y D top_corner right_new))) ->
  derivable Sigma (j_tm Gamma left_face (eqT (eqq W B a b x Z) (compose_square W B a b x z Z left bottom_corner) (compose_square W B a b x X Z src left_new))) ->
  derivable Sigma (j_tm Gamma bottom_face (eqT (eqq W B a b z D) (compose_square W B a b z w D bottom dst) (compose_square W B a b z Z D bottom_corner bottom_new))) ->
  derivable Sigma (j_tm Gamma square (eqT (eqq W B a b x w) (compose_square W B a b x y w top right) (compose_square W B a b x z w left bottom))) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (eqq W B a b X D) (compose_square W B a b X Y D top_new right_new) (compose_square W B a b X Z D left_new bottom_new))).
Proof.
  intros checked W_type B_type a_type b_type x_type y_type z_type w_type X_type Y_type Z_type D_type
    top_type right_type left_type bottom_type top_new_type right_new_type left_new_type bottom_new_type src_type top_corner_type bottom_corner_type dst_type
    top_face_type right_face_type left_face_type bottom_face_type square_type.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type X_type Y_type D_type src_type top_new_type right_new_type) as start.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type X_type Y_type src_type top_new_type) as composite_0.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type Y_type D_type composite_0 right_new_type) as composite_1.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type X_type Y_type D_type top_new_type right_new_type) as composite_2.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type X_type D_type src_type composite_2) as composite_3.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_1 composite_3 start) as start_back.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type y_type Y_type top_type top_corner_type) as composite_4.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type Y_type composite_4 composite_0 top_face_type) as top_back.
  pose proof (cube_append_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type Y_type D_type right_new_type composite_0 composite_4 top_back) as transport_top.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type Y_type D_type top_type top_corner_type right_new_type) as group_right.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type y_type w_type D_type right_type dst_type) as composite_5.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type y_type Y_type D_type top_corner_type right_new_type) as composite_6.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    y_type D_type composite_5 composite_6 right_face_type) as right_back.
  pose proof (cube_prepend_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type D_type top_type composite_6 composite_5 right_back) as transport_right.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type y_type w_type D_type top_type right_type dst_type) as group_original_left.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type y_type w_type top_type right_type) as composite_7.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type w_type D_type composite_7 dst_type) as composite_8.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type y_type D_type top_type composite_5) as composite_9.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_8 composite_9 group_original_left) as group_original_left_back.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type z_type w_type left_type bottom_type) as composite_10.
  pose proof (cube_append_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type w_type D_type dst_type composite_7 composite_10 square_type) as original_square.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type z_type w_type D_type left_type bottom_type dst_type) as group_original_right.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type z_type w_type D_type bottom_type dst_type) as composite_11.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type z_type Z_type D_type bottom_corner_type bottom_new_type) as composite_12.
  pose proof (cube_prepend_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type z_type D_type left_type composite_11 composite_12 bottom_face_type) as transport_bottom.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type z_type Z_type D_type left_type bottom_corner_type bottom_new_type) as group_left.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type z_type Z_type left_type bottom_corner_type) as composite_13.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type Z_type D_type composite_13 bottom_new_type) as composite_14.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type z_type D_type left_type composite_12) as composite_15.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_14 composite_15 group_left) as group_left_back.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type X_type Z_type src_type left_new_type) as composite_16.
  pose proof (cube_append_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type Z_type D_type bottom_new_type composite_13 composite_16 left_face_type) as transport_left.
  pose proof (square_assoc_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type X_type Z_type D_type src_type left_new_type bottom_new_type) as finish.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type Y_type D_type composite_4 right_new_type) as composite_17.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_1 composite_17 start_back transport_top) as pasting_1.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type y_type D_type top_type composite_6) as composite_18.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_17 composite_18 pasting_1 group_right) as pasting_2.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_18 composite_9 pasting_2 transport_right) as pasting_3.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_9 composite_8 pasting_3 group_original_left_back) as pasting_4.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type w_type D_type composite_10 dst_type) as composite_19.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_8 composite_19 pasting_4 original_square) as pasting_5.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type z_type D_type left_type composite_11) as composite_20.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_19 composite_20 pasting_5 group_original_right) as pasting_6.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_20 composite_15 pasting_6 transport_bottom) as pasting_7.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_15 composite_14 pasting_7 group_left_back) as pasting_8.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type Z_type D_type composite_16 bottom_new_type) as composite_21.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_14 composite_21 pasting_8 transport_left) as pasting_9.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type X_type Z_type D_type left_new_type bottom_new_type) as composite_22.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type X_type D_type src_type composite_22) as composite_23.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type D_type composite_3 composite_21 composite_23 pasting_9 finish) as pasting_10.
  exact (cube_cancel_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ checked W_type B_type a_type b_type
    x_type X_type D_type src_type composite_2 composite_22 pasting_10).
Qed.
