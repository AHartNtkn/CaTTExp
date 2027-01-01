(* Typed arrow units for endpoint paths compared with reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FibrationUnaryWhiskering Presupposition
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRightTotalRebaseUnit ChiUnitTransportEquation.
Import ListNotations.

Lemma move_unit_typed Sigma Gamma variance side W X a b l r z L R :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a a)) -> derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W X a a l (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (move_unit variance side W X a b l r z L R)
    (move_unit_type variance side W X a b l r z)).
Proof.
  intros W_type X_type a_type b_type l_type r_type z_type L_type R_type.
  set (args := [R;L;z;r;l;b;a;X;W]).
  assert (instance : (ChiUnitTransportEquation.unit_template variance side)[^args] =
    move_unit_type variance side W X a b l r z).
  { destruct variance, side; reflexivity. }
  rewrite <- instance. unfold move_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (ChiUnitTransportEquation.unit_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply ChiUnitTransportEquation.unit_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, ChiUnitTransportEquation.unit_parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition second_path_unit variance side W X a b z r R :=
  coh (tel_ctx (ChiRightTotalRebaseUnit.second_parameters variance side))
    (ChiRightTotalRebaseUnit.second_template variance side) [R;r;z;b;a;X;W].
Lemma second_path_unit_typed Sigma Gamma variance side W X a b z r R :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X b b)) ->
  derivable Sigma (j_tm Gamma R (eqq W X b b r (reflT (mapT W X) b))) ->
  derivable Sigma (j_tm Gamma (second_path_unit variance side W X a b z r R)
    (ChiRightTotalRebaseUnit.second_path_unit_type variance side W X a b z r)).
Proof.
  intros W_type X_type a_type b_type z_type r_type R_type.
  set (args := [R;r;z;b;a;X;W]).
  assert (instance : (ChiRightTotalRebaseUnit.second_template variance side)[^args] =
    ChiRightTotalRebaseUnit.second_path_unit_type variance side W X a b z r).
  { destruct variance, side; reflexivity. }
  rewrite <- instance. unfold second_path_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (ChiRightTotalRebaseUnit.second_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply ChiRightTotalRebaseUnit.second_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, ChiRightTotalRebaseUnit.second_parameters.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
