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
