(* Read the two endpoint paths and the middle equation of a normalized cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering LaxCommaProjectionTransport
  Presupposition ResultTypeFormation SignatureProjectionTyping SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiRestrictionEquation ChiRightConeRebase.
Import ListNotations.

Local Lemma reverse_input_typed Sigma Gamma variance side W X a b x y h :
  derivable Sigma (j_tm Gamma (directed_arrow_equality_reverse variance side W X a b x y h)
    (eqT (arrv variance side W X a b) y x)) ->
  derivable Sigma (j_tm Gamma h (eqT (arrv variance side W X a b) x y)).
Proof.
  intro typed.
  unfold directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain in typed.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    apply arguments_ext_iff in typed as [typed _];
    apply arguments_ext_iff in typed as [_ path_type];
    lazymatch goal with |- ?G => exact (path_type <: G) end.
Qed.

Theorem rebase_equation_inputs Sigma Gamma variance side W X a b x x' y y' l e r :
  let T := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma (rebase_directed_equation variance side W X a b x x' y y' l e r) (eqT T x' y')) ->
  derivable Sigma (j_tm Gamma x T) /\ derivable Sigma (j_tm Gamma x' T) /\
  derivable Sigma (j_tm Gamma y T) /\ derivable Sigma (j_tm Gamma y' T) /\
  derivable Sigma (j_tm Gamma l (eqT T x x')) /\ derivable Sigma (j_tm Gamma e (eqT T x y)) /\
  derivable Sigma (j_tm Gamma r (eqT T y y')).
Proof.
  intros T typed.
  unfold rebase_directed_equation in typed.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    apply arguments_ext_iff in typed as [typed right];
    apply arguments_ext_iff in typed as [typed middle];
    apply arguments_ext_iff in typed as [typed left];
    apply arguments_ext_iff in typed as [typed y'_type];
    apply arguments_ext_iff in typed as [typed y_type];
    apply arguments_ext_iff in typed as [typed x'_type];
    apply arguments_ext_iff in typed as [_ x_type];
    repeat split;
    try solve [lazymatch goal with |- ?G =>
      first [exact (x_type <: G) | exact (x'_type <: G) | exact (y_type <: G) | exact (y'_type <: G)
        | exact (left <: G) | exact (middle <: G) | exact (right <: G)] end].
Qed.

Theorem normalized_rebase_inputs Sigma Gamma variance side W X a b x x' y y' l e r :
  let T := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma
    (rebase_directed_equation variance side W X a b x x' y y'
      (directed_arrow_equality_reverse variance side W X a b x' x l) e r)
    (eqT T x' y')) ->
  derivable Sigma (j_tm Gamma x T) /\ derivable Sigma (j_tm Gamma y T) /\
  derivable Sigma (j_tm Gamma e (eqT T x y)) /\
  derivable Sigma (j_tm Gamma l (eqT T x' x)) /\ derivable Sigma (j_tm Gamma r (eqT T y y')).
Proof.
  intros T typed.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b x x' y y' _ e r typed)
    as (x_type & _ & y_type & _ & left_type & e_type & r_type).
  split; [exact x_type|]. split; [exact y_type|]. split; [exact e_type|].
  split; [exact (reverse_input_typed Sigma Gamma variance side W X a b x' x l left_type)|exact r_type].
Qed.

Theorem normalized_comparison_inputs Sigma Gamma variance side W X a b x x' y y' l e r actual comparison :
  let T := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma comparison
    (eqT (eqT T x' y') actual
      (rebase_directed_equation variance side W X a b x x' y y'
        (directed_arrow_equality_reverse variance side W X a b x' x l) e r))) ->
  derivable Sigma (j_tm Gamma actual (eqT T x' y')) /\
  derivable Sigma (j_tm Gamma x T) /\ derivable Sigma (j_tm Gamma y T) /\
  derivable Sigma (j_tm Gamma e (eqT T x y)) /\
  derivable Sigma (j_tm Gamma l (eqT T x' x)) /\ derivable Sigma (j_tm Gamma r (eqT T y y')).
Proof.
  intros T registry checked.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry checked)) as formed.
  assert (ends : derivable Sigma (j_tm Gamma actual (eqT T x' y')) /\
    derivable Sigma (j_tm Gamma
      (rebase_directed_equation variance side W X a b x x' y y'
        (directed_arrow_equality_reverse variance side W X a b x' x l) e r) (eqT T x' y'))).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ formed). }
  destruct ends as [actual_type normalized_type].
  split; [exact actual_type|].
  exact (normalized_rebase_inputs Sigma Gamma variance side W X a b x x' y y' l e r normalized_type).
Qed.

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
    eapply reverse_input_typed;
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
