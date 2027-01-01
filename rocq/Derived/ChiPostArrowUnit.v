(* Postcomposition of the reflexive equation of a directed arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackSquarePastingLaws
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRightConeRebase.
Import ListNotations.

Lemma post_arrow_unit_typed Sigma Gamma variance side W E X p a z m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (ChiRightConeRebase.post_unit variance side W E X p a z m)
    (ChiRightConeRebase.post_unit_type variance side W E X p a z m)).
Proof.
  intros W_type E_type X_type p_type a_type z_type m_type.
  set (args := [m;z;a;p;X;E;W]).
  set (T := lower_ty 7
    (ChiRightConeRebase.post_unit_type variance side (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))).
  assert (shape : T[^args] = ChiRightConeRebase.post_unit_type variance side W E X p a z m).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  unfold ChiRightConeRebase.post_unit, gencoh. fold T args.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma _ _ args 90 80).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, ChiRightConeRebase.post_unit_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
