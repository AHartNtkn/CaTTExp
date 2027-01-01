(* Paste the two boundary comparisons around the normalized middle equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport Presupposition
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation PullbackSquarePastingLaws.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiRightNormalizationReadout ChiRightOutgoingFinish.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.

Section Finish.
Context (variance : sign) (side : side) (W X a b x xa xb xf xd y ya yb yf yd
  incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct : tm).
Local Abbreviation D := (arrv variance side W X a b).
Local Abbreviation rev := (directed_arrow_equality_reverse variance side W X a b).
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X a b).
Local Abbreviation rebase := (rebase_directed_equation variance side W X a b).
Local Definition initial := rebase x xa y ya (rev xa x incoming) central outgoing.
Local Definition middle := rebase x xd y yd actL central actR.
Local Definition whole := rebase xb xf yb yf lC (rebase xa xb ya yb lB actual rB) rC.
Local Definition pointwise := rebase xd xf yd yf (rev xf xd pointL) direct pointR.
Definition normalization_left_paste :=
  glue (view D) [xa;xb;xf;x;xd] [(0,1,lB);(1,2,lC);(0,3,incoming);(3,4,actL)] 2 4.
Definition normalization_right_paste := cat y ya yf outgoing (cat ya yb yf rB rC).
Definition normalization_right_solution :=
  glue (view D) [y;yf;yd] [(0,1,normalization_right_paste);(2,1,pointR)] 0 2.
Local Definition start_type := eqT (eqT D xa ya) actual initial.
Local Definition middle_type := eqT (eqT D xd yd) middle direct.
Local Definition left_type := eqT (eqT D xf xd) normalization_left_paste pointL.
Local Definition right_type := eqT (eqT D y yd) actR normalization_right_solution.
Definition normalization_finish_type := eqT (eqT D xf yf) whole pointwise.
End Finish.

Local Definition parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let Q a b := eqT D (v a) (v b) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   D;D;D;D;D;D;D;D;D;D;
   Q 5 4;Q 9 10;Q 5 6;Q 10 11;Q 6 7;Q 11 12;Q 4 8;Q 9 13;Q 7 8;Q 13 12;
   Q 4 9;Q 5 10;Q 8 13;
   start_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9) (v 10) (v 14) (v 15) (v 24) (v 25);
   middle_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 8) (v 9) (v 13) (v 20) (v 21) (v 24) (v 26);
   left_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 14) (v 16) (v 18) (v 20) (v 22);
   right_type variance side (v 0) (v 1) (v 2) (v 3) (v 9) (v 10) (v 11) (v 12) (v 13)
     (v 15) (v 17) (v 19) (v 21) (v 23)].
Local Definition template variance side := lower_ty 31
  (normalization_finish_type variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 8)
    (v 10) (v 11) (v 12) (v 13) (v 16) (v 17) (v 18) (v 19) (v 22) (v 23) (v 25) (v 26)).
Definition normalization_finish variance side W X a b x xa xb xf xd y ya yb yf yd
  incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start_check core_check left_check right_check :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [right_check;left_check;core_check;start_check;direct;actual;central;pointR;pointL;actR;actL;
     rC;lC;rB;lB;outgoing;incoming;yd;yf;yb;ya;y;xd;xf;xb;xa;x;b;a;X;W].

Local Lemma finish_coherent variance side :
  side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 120). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma finish_formed Sigma Gamma variance side W X a b xa xb xf xd ya yb yf yd
  lB rB lC rC pointL pointR actual direct :
  let T := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma xa T) -> derivable Sigma (j_tm Gamma xb T) ->
  derivable Sigma (j_tm Gamma xf T) -> derivable Sigma (j_tm Gamma xd T) ->
  derivable Sigma (j_tm Gamma ya T) -> derivable Sigma (j_tm Gamma yb T) ->
  derivable Sigma (j_tm Gamma yf T) -> derivable Sigma (j_tm Gamma yd T) ->
  derivable Sigma (j_tm Gamma lB (eqT T xa xb)) -> derivable Sigma (j_tm Gamma rB (eqT T ya yb)) ->
  derivable Sigma (j_tm Gamma lC (eqT T xb xf)) -> derivable Sigma (j_tm Gamma rC (eqT T yb yf)) ->
  derivable Sigma (j_tm Gamma pointL (eqT T xf xd)) -> derivable Sigma (j_tm Gamma pointR (eqT T yd yf)) ->
  derivable Sigma (j_tm Gamma actual (eqT T xa ya)) -> derivable Sigma (j_tm Gamma direct (eqT T xd yd)) ->
  derivable Sigma (j_ty Gamma (normalization_finish_type variance side W X a b xa xb xf xd ya yb yf yd
    lB rB lC rC pointL pointR actual direct)).
Proof.
  intros T registry W_type X_type a_type b_type xa_type xb_type xf_type xd_type ya_type yb_type yf_type yd_type
    lB_type rB_type lC_type rC_type pointL_type pointR_type actual_type direct_type.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X a b xa xb ya yb lB actual rB
    registry W_type X_type a_type b_type xa_type xb_type ya_type yb_type lB_type actual_type rB_type) as actual1.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X a b xb xf yb yf lC _ rC
    registry W_type X_type a_type b_type xb_type xf_type yb_type yf_type lC_type actual1 rC_type) as actual2.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X a b xf registry xf_type) as xf_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X a b xf xd xf pointL _
    W_type X_type a_type b_type xf_type xd_type xf_type pointL_type xf_refl) as pointL_inv.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X a b xd xf yd yf _ direct pointR
    registry W_type X_type a_type b_type xd_type xf_type yd_type yf_type pointL_inv direct_type pointR_type) as aligned.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry actual2)) actual2 aligned).
Qed.

Local Lemma finish_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 110 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side =
    normalization_finish_type variance side (v 30) (v 29) (v 28) (v 27) (v 25) (v 24) (v 23) (v 22)
      (v 20) (v 19) (v 18) (v 17) (v 14) (v 13) (v 12) (v 11) (v 8) (v 7) (v 5) (v 4)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply finish_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem normalization_finish_typed Sigma Gamma variance side W X a b x xa xb xf xd y ya yb yf yd
  incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start_check core_check left_check right_check :
  let T := arrv variance side W X a b in
  let Q := eqT T in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x T) -> derivable Sigma (j_tm Gamma xa T) -> derivable Sigma (j_tm Gamma xb T) ->
  derivable Sigma (j_tm Gamma xf T) -> derivable Sigma (j_tm Gamma xd T) ->
  derivable Sigma (j_tm Gamma y T) -> derivable Sigma (j_tm Gamma ya T) -> derivable Sigma (j_tm Gamma yb T) ->
  derivable Sigma (j_tm Gamma yf T) -> derivable Sigma (j_tm Gamma yd T) ->
  derivable Sigma (j_tm Gamma incoming (Q xa x)) -> derivable Sigma (j_tm Gamma outgoing (Q y ya)) ->
  derivable Sigma (j_tm Gamma lB (Q xa xb)) -> derivable Sigma (j_tm Gamma rB (Q ya yb)) ->
  derivable Sigma (j_tm Gamma lC (Q xb xf)) -> derivable Sigma (j_tm Gamma rC (Q yb yf)) ->
  derivable Sigma (j_tm Gamma actL (Q x xd)) -> derivable Sigma (j_tm Gamma actR (Q y yd)) ->
  derivable Sigma (j_tm Gamma pointL (Q xf xd)) -> derivable Sigma (j_tm Gamma pointR (Q yd yf)) ->
  derivable Sigma (j_tm Gamma central (Q x y)) -> derivable Sigma (j_tm Gamma actual (Q xa ya)) ->
  derivable Sigma (j_tm Gamma direct (Q xd yd)) ->
  derivable Sigma (j_tm Gamma start_check
    (start_type variance side W X a b x xa y ya incoming outgoing central actual)) ->
  derivable Sigma (j_tm Gamma core_check
    (middle_type variance side W X a b x xd y yd actL actR central direct)) ->
  derivable Sigma (j_tm Gamma left_check
    (left_type variance side W X a b x xa xb xf xd incoming lB lC actL pointL)) ->
  derivable Sigma (j_tm Gamma right_check (right_type variance side W X a b y ya yb yf yd outgoing rB rC actR pointR)) ->
  derivable Sigma (j_tm Gamma
    (normalization_finish variance side W X a b x xa xb xf xd y ya yb yf yd
      incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start_check core_check left_check right_check)
    (normalization_finish_type variance side W X a b xa xb xf xd ya yb yf yd lB rB lC rC pointL pointR actual direct)).
Proof.
  intros T Q W_type X_type a_type b_type x_type xa_type xb_type xf_type xd_type y_type ya_type yb_type yf_type yd_type
    incoming_type outgoing_type lB_type rB_type lC_type rC_type actL_type actR_type pointL_type pointR_type
    central_type actual_type direct_type start_checked core_checked left_checked right_checked.
  set (args := [right_check;left_check;core_check;start_check;direct;actual;central;pointR;pointL;actR;actL;
    rC;lC;rB;lB;outgoing;incoming;yd;yf;yb;ya;y;xd;xf;xb;xa;x;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    normalization_finish_type variance side W X a b xa xb xf xd ya yb yf yd lB rB lC rC pointL pointR actual direct).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (finish_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply finish_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side;
    let take H := (apply arguments_ext_iff; split; [|lazymatch goal with |- ?G => exact (H <: G) end]) in
    take right_checked; take left_checked; take core_checked; take start_checked;
    take direct_type; take actual_type; take central_type;
    take pointR_type; take pointL_type; take actR_type; take actL_type;
    take rC_type; take lC_type; take rB_type; take lB_type; take outgoing_type; take incoming_type;
    take yd_type; take yf_type; take yb_type; take ya_type; take y_type;
    take xd_type; take xf_type; take xb_type; take xa_type; take x_type;
    take b_type; take a_type; take X_type; take W_type;
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem normalization_finish_from_pastes_typed Sigma Gamma variance side W X a b x xa xb xf xd y ya yb yf yd
  incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left right :
  let T := arrv variance side W X a b in
  let cat := directed_arrow_equality_chain variance side W X a b in
  let combined := normalization_right_paste variance side W X a b y ya yb yf outgoing rB rC in
  let solved := solve_outgoing_boundary variance side W X a b y yf yd combined pointR actR right in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma (whole variance side W X a b xa xb xf ya yb yf lB rB lC rC actual) (eqT T xf yf)) ->
  derivable Sigma (j_tm Gamma (pointwise variance side W X a b xf xd yf yd pointL pointR direct) (eqT T xf yf)) ->
  derivable Sigma (j_tm Gamma start (start_type variance side W X a b x xa y ya incoming outgoing central actual)) ->
  derivable Sigma (j_tm Gamma core (middle_type variance side W X a b x xd y yd actL actR central direct)) ->
  derivable Sigma (j_tm Gamma left (left_type variance side W X a b x xa xb xf xd incoming lB lC actL pointL)) ->
  derivable Sigma (j_tm Gamma right (eqT (eqT T y yf) combined (cat y yd yf actR pointR))) ->
  derivable Sigma (j_tm Gamma (normalization_finish variance side W X a b x xa xb xf xd y ya yb yf yd
    incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left solved)
    (normalization_finish_type variance side W X a b xa xb xf xd ya yb yf yd lB rB lC rC pointL pointR actual direct)).
Proof.
  intros T cat combined solved registry W_type X_type a_type b_type whole_type point_type start_type core_type left_type right_type.
  unfold whole in whole_type.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xb xf yb yf _ _ _ whole_type)
    as (xb_type & xf_type & yb_type & yf_type & lC_type & prior_type & rC_type).
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xa xb ya yb _ _ _ prior_type)
    as (xa_type & _ & ya_type & _ & lB_type & actual_type & rB_type).
  unfold pointwise in point_type.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b xd xf yd yf _ _ _ point_type)
    as (xd_type & _ & yd_type & _ & pointL_rev & direct_type & pointR_type).
  pose proof (ChiRightNormalizationReadout.reverse_input_typed Sigma Gamma variance side W X a b xf xd pointL pointL_rev)
    as pointL_type.
  destruct (normalized_comparison_inputs Sigma Gamma variance side W X a b x xa y ya incoming central outgoing actual start
    registry start_type) as (_ & x_type & y_type & central_type & incoming_type & outgoing_type).
  unfold middle_type in core_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry core_type)) as core_formed.
  assert (core_mid : derivable Sigma (j_tm Gamma (middle variance side W X a b x xd y yd actL actR central) (eqT T xd yd))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ core_formed)). }
  unfold middle in core_mid.
  destruct (rebase_equation_inputs Sigma Gamma variance side W X a b x xd y yd _ _ _ core_mid)
    as (_ & _ & _ & _ & actL_type & _ & actR_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_type)) as right_formed.
  assert (combined_type : derivable Sigma (j_tm Gamma combined (eqT T y yf))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ right_formed)). }
  pose proof (solve_outgoing_boundary_typed Sigma Gamma variance side W X a b y yf yd combined pointR actR right
    W_type X_type a_type b_type y_type yf_type yd_type combined_type pointR_type actR_type right_type) as solved_type.
  exact (normalization_finish_typed Sigma Gamma variance side W X a b x xa xb xf xd y ya yb yf yd
    incoming outgoing lB rB lC rC actL actR pointL pointR central actual direct start core left solved
    W_type X_type a_type b_type x_type xa_type xb_type xf_type xd_type y_type ya_type yb_type yf_type yd_type
    incoming_type outgoing_type lB_type rB_type lC_type rC_type actL_type actR_type pointL_type pointR_type
    central_type actual_type direct_type start_type core_type left_type solved_type).
Qed.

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
