(* Factor the initial outgoing path into the directed-pair action and its prefix correction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase.
Import ListNotations.
Local Abbreviation v := var.

Section Initial.
Context (variance : sign) (side : side) (W X a b c x y p p' k lead separate back : tm).
Local Abbreviation S := (arrv variance side W X a c).
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X a c).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X a b c).
Local Abbreviation move_prefix := (ChiRestrictionEquation.chi_compose_comparison variance side W X a b c).
Local Definition moved_pair := compose p k.
Local Definition target := compose p' k.
Local Definition reversed_whole := directed_arrow_equality_reverse variance side W X a c target moved_pair
  (move_prefix p' p k back).
Local Definition reversed_prefix := directed_arrow_equality_reverse variance side W X a b p' p back.
Local Definition actual := cat x y target lead (cat y moved_pair target separate reversed_whole).
Local Definition grouped := cat x moved_pair target (cat x y moved_pair lead separate)
  (move_prefix p p' k reversed_prefix).
Definition precompose_pair_readout_type := eqT (eqT S x target) actual grouped.
End Initial.

Local Definition parameters variance side :=
  let S a b := arrv variance side (v 0) (v 1) (v a) (v b) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   S 2 4;S 2 4;S 2 3;S 2 3;S 3 4;eqT (S 2 4) (v 5) (v 6);
   eqT (S 2 4) (v 6) (ChiRightConeRebase.prefix_compose variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9));
   eqT (S 2 3) (v 8) (v 7)].
Local Definition template variance side := lower_ty 13
  (precompose_pair_readout_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)).
Definition precompose_pair_readout variance side W X a b c x y p p' k lead separate back :=
  coh (tel_ctx (parameters variance side)) (template variance side) [back;separate;lead;k;p';p;y;x;c;b;a;X;W].

Theorem precompose_pair_readout_typed Sigma Gamma variance side W X a b c x y p p' k lead separate back :
  let S a b := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma x (S a c)) -> derivable Sigma (j_tm Gamma y (S a c)) ->
  derivable Sigma (j_tm Gamma p (S a b)) -> derivable Sigma (j_tm Gamma p' (S a b)) -> derivable Sigma (j_tm Gamma k (S b c)) ->
  derivable Sigma (j_tm Gamma lead (eqT (S a c) x y)) ->
  derivable Sigma (j_tm Gamma separate
    (eqT (S a c) y (ChiRightConeRebase.prefix_compose variance side W X a b c p k))) ->
  derivable Sigma (j_tm Gamma back (eqT (S a b) p' p)) ->
  derivable Sigma (j_tm Gamma (precompose_pair_readout variance side W X a b c x y p p' k lead separate back)
    (precompose_pair_readout_type variance side W X a b c x y p p' k lead separate back)).
Proof.
  intros S W_type X_type a_type b_type c_type x_type y_type p_type p'_type k_type lead_type separate_type back_type.
  set (args := [back;separate;lead;k;p';p;y;x;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    precompose_pair_readout_type variance side W X a b c x y p p' k lead separate back).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (parameters variance side)) (template variance side) args 120 100).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
