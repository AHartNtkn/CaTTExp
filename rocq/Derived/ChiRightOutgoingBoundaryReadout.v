(* Recover the component paths of the outgoing rebases. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering LaxCommaProjectionTransport
  SignatureProjectionTyping SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase ChiRightNormalizationReadout.

Theorem directed_chain_inputs Sigma Gamma variance side W X a b x y z h k :
  let D := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma (directed_arrow_equality_chain variance side W X a b x y z h k) (eqT D x z)) ->
  derivable Sigma (j_tm Gamma h (eqT D x y)) /\ derivable Sigma (j_tm Gamma k (eqT D y z)).
Proof.
  intros D typed.
  unfold directed_arrow_equality_chain, LaxCommaProjectionTransport.chain in typed.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    apply arguments_ext_iff in typed as [typed right];
    apply arguments_ext_iff in typed as [_ left];
    (split; [|lazymatch goal with |- ?G => exact (right <: G) end]);
    eapply ChiRightNormalizationReadout.reverse_input_typed;
    lazymatch goal with |- ?G => exact (left <: G) end.
Qed.

Theorem outgoing_change_input Sigma Gamma variance side W X a b c prefix k k' path :
  let compose := ChiRightConeRebase.prefix_compose variance side W X a b c in
  derivable Sigma (j_tm Gamma (ChiRightConeRebase.change_outgoing variance side W X a b c prefix k k' path)
    (eqT (arrv variance side W X a c) (compose prefix k) (compose prefix k'))) ->
  derivable Sigma (j_tm Gamma path (eqT (arrv variance side W X b c) k k')).
Proof.
  intros compose typed.
  unfold ChiRightConeRebase.change_outgoing, ChiRestrictionEquation.chi_compose_comparison in typed.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    apply arguments_ext_iff in typed as [_ path_type];
    lazymatch goal with |- ?G => exact (path_type <: G) end.
Qed.
