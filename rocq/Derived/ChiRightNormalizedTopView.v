(* Read the data required to finish the normalized top comparison from the two typed pastes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping PullbackSquarePastingLaws SubstitutionJudgment DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition ResultTypeFormation.
From CaTTExp.Derived Require Import ChiRightNormalizationFinish ChiRightNormalizationReadout ChiRightSolveOutgoingBoundary.
Import ListNotations.
Module F := ChiRightNormalizationFinish.

Theorem normalization_finish_from_pastes_typed Sigma Gamma variance side W X a b x xa xb xf xd y ya yb yf yd
  incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left right :
  let T := arrv variance side W X a b in
  let cat := directed_arrow_equality_chain variance side W X a b in
  let combined := F.normalization_right_paste variance side W X a b y ya yb yf outgoing rB rC in
  let solved := solve_outgoing_boundary variance side W X a b y yf yd combined pointR actR right in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma (F.whole variance side W X a b xa xb xf ya yb yf lB rB lC rC actual) (eqT T xf yf)) ->
  derivable Sigma (j_tm Gamma (F.pointwise variance side W X a b xf xd yf yd pointL pointR direct) (eqT T xf yf)) ->
  derivable Sigma (j_tm Gamma start (F.start_type variance side W X a b x xa y ya incoming outgoing central actual)) ->
  derivable Sigma (j_tm Gamma core (F.middle_type variance side W X a b x xd y yd actL actR central direct)) ->
  derivable Sigma (j_tm Gamma left (F.left_type variance side W X a b x xa xb xf xd incoming lB lC actL pointL)) ->
  derivable Sigma (j_tm Gamma right (eqT (eqT T y yf) combined (cat y yd yf actR pointR))) ->
  derivable Sigma (j_tm Gamma (F.normalization_finish variance side W X a b x xa xb xf xd y ya yb yf yd
    incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left solved)
    (F.normalization_finish_type variance side W X a b xa xb xf xd ya yb yf yd lB rB lC rC pointL pointR actual direct)).
Proof.
  intros T cat combined solved registry W_type X_type a_type b_type whole_type point_type start_type core_type left_type right_type.
  unfold F.whole in whole_type.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xb xf yb yf _ _ _ whole_type)
    as (xb_type & xf_type & yb_type & yf_type & lC_type & prior_type & rC_type).
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xa xb ya yb _ _ _ prior_type)
    as (xa_type & _ & ya_type & _ & lB_type & actual_type & rB_type).
  unfold F.pointwise in point_type.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xd xf yd yf _ _ _ point_type)
    as (xd_type & _ & yd_type & _ & pointL_rev & direct_type & pointR_type).
  pose proof (ChiRightNormalizationReadout.reverse_input_typed Sigma Gamma variance side W X a b xf xd pointL pointL_rev)
    as pointL_type.
  destruct (normalized_comparison_inputs Sigma Gamma variance side W X a b x xa y ya incoming central outgoing actual start
    registry start_type) as (_ & x_type & y_type & central_type & incoming_type & outgoing_type).
  unfold F.middle_type in core_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry core_type)) as core_formed.
  assert (core_mid : derivable Sigma (j_tm Gamma (F.middle variance side W X a b x xd y yd actL actR central) (eqT T xd yd))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ core_formed)). }
  unfold F.middle in core_mid.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b x xd y yd _ _ _ core_mid)
    as (_ & _ & _ & _ & actL_type & _ & actR_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_type)) as right_formed.
  assert (combined_type : derivable Sigma (j_tm Gamma combined (eqT T y yf))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ right_formed)). }
  pose proof (solve_outgoing_boundary_typed Sigma Gamma variance side W X a b y yf yd combined pointR actR right
    W_type X_type a_type b_type y_type yf_type yd_type combined_type pointR_type actR_type right_type) as solved_type.
  exact (F.normalization_finish_typed Sigma Gamma variance side W X a b x xa xb xf xd y ya yb yf yd
    incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left solved
    W_type X_type a_type b_type x_type xa_type xb_type xf_type xd_type y_type ya_type yb_type yf_type yd_type
    incoming_type outgoing_type lB_type rB_type lC_type rC_type actL_type actR_type pointL_type pointR_type
    central_type actual_type direct_type start_type core_type left_type solved_type).
Qed.

Local Abbreviation v := var.
Local Definition finish_parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let B := eqT D (v 4) (v 5) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);D;D;B;B;B;eqT B (v 6) (v 7);eqT B (v 8) (v 7)].
Local Definition finish_template variance side := lower_ty 11
  (eqT (eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5)) (v 6) (v 8)).
Definition normalization_point_finish variance side W X a b x y actual point final comparison point_readout :=
  coh (tel_ctx (finish_parameters variance side)) (finish_template variance side)
    [point_readout;comparison;final;point;actual;y;x;b;a;X;W].

Theorem normalization_point_finish_typed Sigma Gamma variance side W X a b x y actual point final comparison point_readout :
  let D := arrv variance side W X a b in
  let B := eqT D x y in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x D) -> derivable Sigma (j_tm Gamma y D) ->
  derivable Sigma (j_tm Gamma actual B) -> derivable Sigma (j_tm Gamma point B) -> derivable Sigma (j_tm Gamma final B) ->
  derivable Sigma (j_tm Gamma comparison (eqT B actual point)) ->
  derivable Sigma (j_tm Gamma point_readout (eqT B final point)) ->
  derivable Sigma (j_tm Gamma (normalization_point_finish variance side W X a b x y actual point final comparison point_readout)
    (eqT B actual final)).
Proof.
  intros D B W_type X_type a_type b_type x_type y_type actual_type point_type final_type comparison_type point_readout_type.
  set (args := [point_readout;comparison;final;point;actual;y;x;b;a;X;W]).
  assert (shape : (finish_template variance side)[^args] = eqT B actual final).
  { destruct variance, side; reflexivity. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (finish_parameters variance side)) (finish_template variance side) args 105 95).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, finish_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
