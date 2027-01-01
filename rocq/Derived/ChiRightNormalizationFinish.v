(* Paste the two boundary comparisons around the normalized middle equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport
  Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase.
Import ListNotations.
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
  all: apply (run_sound [] 70 D _ formed); destruct variance, side; vm_compute; reflexivity.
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
