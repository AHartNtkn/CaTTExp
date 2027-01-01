(* Append the prefix correction to the comparison with the transported pair. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.
Local Abbreviation v := var.
Definition append_outgoing_boundary_type variance side W X a b x y z w h p q tail :=
  let D := arrv variance side W X a b in
  let cat := directed_arrow_equality_chain variance side W X a b in
  eqT (eqT D x w) (cat x z w h tail) (cat x y w p (cat y z w q tail)).
Local Definition parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);D;D;D;D;
    eqT D (v 4) (v 6);eqT D (v 4) (v 5);eqT D (v 5) (v 6);eqT D (v 6) (v 7);
    eqT (eqT D (v 4) (v 6)) (v 8)
      (directed_arrow_equality_chain variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 9) (v 10))].
Local Definition template variance side := lower_ty 13
  (append_outgoing_boundary_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).
Definition append_outgoing_boundary variance side W X a b x y z w h p q tail checked :=
  coh (tel_ctx (parameters variance side)) (template variance side) [checked;tail;q;p;h;w;z;y;x;b;a;X;W].
Theorem append_outgoing_boundary_typed Sigma Gamma variance side W X a b x y z w h p q tail checked :
  let D := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x D) -> derivable Sigma (j_tm Gamma y D) ->
  derivable Sigma (j_tm Gamma z D) -> derivable Sigma (j_tm Gamma w D) ->
  derivable Sigma (j_tm Gamma h (eqT D x z)) -> derivable Sigma (j_tm Gamma p (eqT D x y)) ->
  derivable Sigma (j_tm Gamma q (eqT D y z)) -> derivable Sigma (j_tm Gamma tail (eqT D z w)) ->
  derivable Sigma (j_tm Gamma checked (eqT (eqT D x z) h
    (directed_arrow_equality_chain variance side W X a b x y z p q))) ->
  derivable Sigma (j_tm Gamma (append_outgoing_boundary variance side W X a b x y z w h p q tail checked)
    (append_outgoing_boundary_type variance side W X a b x y z w h p q tail)).
Proof.
  intros D W_type X_type a_type b_type x_type y_type z_type w_type h_type p_type q_type tail_type checked_type.
  set (args := [checked;tail;q;p;h;w;z;y;x;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    append_outgoing_boundary_type variance side W X a b x y z w h p q tail).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (parameters variance side)) (template variance side) args 110 95).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
