(* Composition with a fixed final path reflects equality of the prefixes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws Presupposition ResultTypeFormation.

Section Cancellation.
Context (g : nat) (A : ty) (u v w s f h c : tm).
Local Definition source := cell Eq g A u v.
Local Definition target := cell Eq g A u w.
Local Definition move p := target_transport g A u v w p s.
Local Definition compose p := equality_path_rebase true g A u v w p s.
Local Definition relation p := target_transport_agrees_rebase g A v w s u p.
Local Definition reverse_relation := equality_path_rebase false g target
  (compose f) (compose f) (move f) (reflT target (compose f)) (relation f).
Local Definition head := equality_path_rebase true g target (compose f) (move f) (move h) reverse_relation c.
Local Definition on_composition := equality_path_rebase true g target (compose f) (move h) (compose h) head (relation h).
Definition target_transport_cancel_prefix :=
  fixed_endpoint_transport_cancel true true g A v w u s f h on_composition.

Lemma target_transport_cancel_prefix_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma f source) ->
  derivable Sigma (j_tm Gamma h source) ->
  derivable Sigma (j_tm Gamma c (eqT target (move f) (move h))) ->
  derivable Sigma (j_tm Gamma target_transport_cancel_prefix (eqT source f h)).
Proof.
  intros checked A_type gap u_type v_type w_type s_type f_type h_type c_type.
  assert (move_type : forall p, derivable Sigma (j_tm Gamma p source) ->
    derivable Sigma (j_tm Gamma (move p) target)).
  { intros. eapply target_transport_typed; eassumption. }
  assert (comp_type : forall p, derivable Sigma (j_tm Gamma p source) ->
    derivable Sigma (j_tm Gamma (compose p) target)).
  { intros. eapply equality_path_rebase_typed; eassumption. }
  assert (cap_type : forall p, derivable Sigma (j_tm Gamma p source) ->
    derivable Sigma (j_tm Gamma (relation p) (eqT target (move p) (compose p)))).
  { intros. eapply target_transport_agrees_rebase_typed; eassumption. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (move_type _ f_type))) as target_type.
  assert (target_gap : derivable Sigma (j_side (s_gap Eq g target)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT target x y = cell Eq g target x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g A u w _ _ target_type)).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ target_type (comp_type _ f_type)) as id_type.
  pose proof (cap_type _ f_type) as cap_f.
  pose proof (cap_type _ h_type) as cap_h.
  rewrite shape in id_type, cap_f, cap_h, c_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g target (compose f) (compose f) (move f)
    (reflT target (compose f)) (relation f) checked target_type target_gap
    (comp_type _ f_type) (comp_type _ f_type) (move_type _ f_type) id_type cap_f) as first.
  pose proof (equality_path_rebase_typed Sigma Gamma true g target (compose f) (move f) (move h) reverse_relation c
    checked target_type target_gap (comp_type _ f_type) (move_type _ f_type) (move_type _ h_type) first c_type) as second.
  pose proof (equality_path_rebase_typed Sigma Gamma true g target (compose f) (move h) (compose h) head (relation h)
    checked target_type target_gap (comp_type _ f_type) (move_type _ h_type) (comp_type _ h_type) second cap_h) as comparison.
  rewrite <- shape in comparison.
  exact (fixed_endpoint_transport_cancel_typed true true g A v w u s Sigma Gamma f h on_composition
    checked A_type gap v_type w_type u_type s_type f_type h_type comparison).
Qed.
End Cancellation.

Section MapDifference.
Context (g : nat) (A : ty) (u v w r s h mapped_difference agrees_r agrees_difference : tm).
Local Definition span := cell Eq g A u v.
Local Definition range := cell Eq g A u w.
Local Definition difference := equality_path_rebase false g A u w v h s.
Local Definition rev := equality_path_rebase false g span r r mapped_difference (reflT span r) agrees_r.
Local Definition comparison := equality_path_rebase true g span r mapped_difference difference rev agrees_difference.
Definition target_transport_from_two_differences :=
  transport_from_difference g A u v w h s r comparison.

Lemma target_transport_from_two_differences_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r span) ->
  derivable Sigma (j_tm Gamma s (cell Eq g A v w)) ->
  derivable Sigma (j_tm Gamma h range) ->
  derivable Sigma (j_tm Gamma mapped_difference span) ->
  derivable Sigma (j_tm Gamma agrees_r (eqT span mapped_difference r)) ->
  derivable Sigma (j_tm Gamma agrees_difference (eqT span mapped_difference difference)) ->
  derivable Sigma (j_tm Gamma target_transport_from_two_differences
    (eqT range (target_transport g A u v w r s) h)).
Proof.
  intros checked A_type gap u_type v_type w_type r_type s_type h_type mapped_type r_cap diff_cap.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT span x y = cell Eq g span x y)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type)).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type r_type) as id_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u w v h s
    checked A_type gap u_type w_type v_type h_type s_type) as diff_type.
  rewrite shape in id_type,r_cap,diff_cap.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span r r mapped_difference (reflT span r) agrees_r
    checked span_type span_gap r_type r_type mapped_type id_type r_cap) as rev_type.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span r mapped_difference difference rev agrees_difference
    checked span_type span_gap r_type mapped_type diff_type rev_type diff_cap) as comparison_type.
  rewrite <- shape in comparison_type.
  exact (transport_from_difference_typed g A u v w h s Sigma Gamma r comparison
    checked A_type gap u_type v_type w_type h_type s_type r_type comparison_type).
Qed.
End MapDifference.
