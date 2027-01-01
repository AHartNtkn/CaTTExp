(* Transport of parallel paths through constant-result application. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultCongruenceDifference
  ConstantResultPathChange ContractionReflexivityTyping EqualityDifferenceReadback EqualityPathTransport
  EqualityTransportPrefixCancellation Presupposition ResultTypeFormation SquareResultCongruence.

Import ListNotations.

Section Transport.
Context (g : nat) (A0 B0 : ty) (a a' b b' F u v w r s : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition image t := F[! [t]].
Local Definition ap t t' p := square_result_congruence g A B F t t' p.
Local Definition T := cell Eq g A u v.
Local Definition U := cell Eq g B (image u) (image v).
Local Definition h := target_transport g A u v w r s.
Local Definition d := equality_path_rebase false g A u w v h s.
Local Definition d' := equality_path_rebase false g B (image u) (image w) (image v) (ap u w h) (ap v w s).
Local Definition prefix := target_transport_cancel_prefix g A u v w s d r (equality_difference_readback g A u v w h s).
Local Definition image_prefix := constant_result_path_change g A B u v F d r prefix.
Local Definition diff_image := constant_result_congruence_difference g A0 B0 a a' b b' F u w h v s.
Local Definition reverse_prefix := equality_path_rebase false g U
  (ap u v r) (ap u v r) (ap u v d) (reflT U (ap u v r)) image_prefix.
Local Definition image_difference := equality_path_rebase true g U
  (ap u v r) (ap u v d) d' reverse_prefix diff_image.

Definition constant_result_congruence_transport :=
  transport_from_difference g B (image u) (image v) (image w) (ap u w h) (ap v w s) (ap u v r) image_difference.

Lemma constant_result_congruence_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r T) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma constant_result_congruence_transport
    (eqT (cell Eq g B (image u) (image w))
      (target_transport g B (image u) (image v) (image w) (ap u v r) (ap v w s)) (ap u w h))).
Proof.
  intros checked A_type B_type F_type u_type v_type w_type r_type s_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_shape : forall x y, eqT B x y = cell Eq g B x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type)).
  assert (B_refl : forall x, derivable Sigma (j_tm Gamma x B) ->
    derivable Sigma (j_tm Gamma (reflT B x) (eqT B x x)))
    by exact (fun x => formed_higher_reflexivity_typed _ _ _ _ _ _ x B_type).
  assert (B_refl' : forall t, derivable Sigma (j_tm (T :: Gamma) t (wk_ty 1 B)) ->
    derivable Sigma (j_tm (T :: Gamma) (reflT (wk_ty 1 B) t) (eqT (wk_ty 1 B) t t))).
  { intros t t_type. pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)) as B'.
    unfold wk_ty,B in *. eapply formed_higher_reflexivity_typed; eassumption. }
  assert (ap_typed : forall x y p, derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
    derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (ap x y p) (cell Eq g B (image x) (image y)))).
  { intros x y p x_type y_type p_type.
    rewrite <- B_shape. eapply constant_result_congruence_typed; eassumption. }
  pose proof (constant_body_instance Sigma Gamma A B F u checked F_type u_type) as iu.
  pose proof (constant_body_instance Sigma Gamma A B F v checked F_type v_type) as iv.
  pose proof (constant_body_instance Sigma Gamma A B F w checked F_type w_type) as iw.
  pose proof (target_transport_typed Sigma Gamma g A u v w r s checked A_type A_gap u_type v_type w_type r_type s_type) as h_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v h s
    checked A_type A_gap u_type w_type v_type h_type s_type) as d_type.
  pose proof (ap_typed _ _ _ u_type v_type r_type) as image_r_type.
  pose proof (ap_typed _ _ _ u_type v_type d_type) as image_d_type.
  pose proof (ap_typed _ _ _ u_type w_type h_type) as image_h_type.
  pose proof (ap_typed _ _ _ v_type w_type s_type) as image_s_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g B (image u) (image w) (image v)
    (ap u w h) (ap v w s) checked B_type B_gap iu iw iv image_h_type image_s_type) as d'_type.
  pose proof (equality_difference_readback_typed Sigma Gamma g A u v w h s
    checked A_type A_gap u_type v_type w_type h_type s_type) as readback.
  pose proof (target_transport_cancel_prefix_typed g A u v w s d r _ Sigma Gamma
    checked A_type A_gap u_type v_type w_type s_type d_type r_type readback) as prefix_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked image_r_type)) as U_type.
  assert (U_refl : forall t, derivable Sigma (j_tm Gamma t (eqT B (image u) (image v))) ->
    derivable Sigma (j_tm Gamma (reflT (eqT B (image u) (image v)) t) (eqT (eqT B (image u) (image v)) t t))).
  { intros t t_type. rewrite B_shape in *. eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_result_path_change_typed g A B u v F Sigma Gamma d r prefix
    checked A_type B_type A_gap B_refl B_refl' U_refl F_type u_type v_type d_type r_type prefix_type) as prefix_image_type.
  pose proof (constant_result_congruence_difference_typed g A0 B0 a a' b b' F u w h Sigma Gamma v s
    checked A_type B_type F_type u_type v_type w_type h_type s_type) as diff_image_type.
  change (derivable Sigma (j_tm Gamma image_prefix (eqT (eqT B (image u) (image v)) (ap u v d) (ap u v r)))) in prefix_image_type.
  change (derivable Sigma (j_tm Gamma diff_image (eqT (eqT B (image u) (image v)) (ap u v d) d'))) in diff_image_type.
  rewrite B_shape in prefix_image_type,diff_image_type.
  assert (U_shape : forall x y, eqT U x y = cell Eq g U x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B (image u) (image v) _ _ U_type)).
  change (derivable Sigma (j_tm Gamma image_prefix (eqT U (ap u v d) (ap u v r)))) in prefix_image_type.
  change (derivable Sigma (j_tm Gamma diff_image (eqT U (ap u v d) d'))) in diff_image_type.
  rewrite U_shape in prefix_image_type,diff_image_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq g U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type image_r_type) as id_type.
  change (derivable Sigma (j_tm Gamma (reflT U (ap u v r)) (eqT U (ap u v r) (ap u v r)))) in id_type.
  rewrite U_shape in id_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g U (ap u v r) (ap u v r) (ap u v d)
    (reflT U (ap u v r)) image_prefix checked U_type U_gap image_r_type image_r_type image_d_type id_type prefix_image_type) as reversed.
  pose proof (equality_path_rebase_typed Sigma Gamma true g U (ap u v r) (ap u v d) d' reverse_prefix diff_image
    checked U_type U_gap image_r_type image_d_type d'_type reversed diff_image_type) as output.
  rewrite <- U_shape in output.
  exact (transport_from_difference_typed g B (image u) (image v) (image w) (ap u w h) (ap v w s) Sigma Gamma
    (ap u v r) image_difference checked B_type B_gap iu iv iw image_h_type image_s_type image_r_type output).
Qed.
End Transport.
