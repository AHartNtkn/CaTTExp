(* Solve the outgoing boundary comparison by cancelling its final edge. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.
Local Abbreviation v := var.

Definition outgoing_boundary_solution variance side W X a b y yf yd combined point :=
  glue (view (arrv variance side W X a b)) [y;yf;yd] [(0,1,combined);(2,1,point)] 0 2.
Definition solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor :=
  let D := arrv variance side W X a b in
  eqT (eqT D y yd) actor (outgoing_boundary_solution variance side W X a b y yf yd combined point).
Local Definition parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);D;D;D;
   eqT D (v 4) (v 5);eqT D (v 6) (v 5);eqT D (v 4) (v 6);
   eqT (eqT D (v 4) (v 5)) (v 7)
     (directed_arrow_equality_chain variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 5) (v 9) (v 8))].
Local Definition template variance side := lower_ty 11
  (solve_outgoing_boundary_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).
Definition solve_outgoing_boundary variance side W X a b y yf yd combined point actor checked :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [checked;actor;point;combined;yd;yf;y;b;a;X;W].
Theorem solve_outgoing_boundary_typed Sigma Gamma variance side W X a b y yf yd combined point actor checked :
  let D := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma y D) -> derivable Sigma (j_tm Gamma yf D) -> derivable Sigma (j_tm Gamma yd D) ->
  derivable Sigma (j_tm Gamma combined (eqT D y yf)) -> derivable Sigma (j_tm Gamma point (eqT D yd yf)) ->
  derivable Sigma (j_tm Gamma actor (eqT D y yd)) ->
  derivable Sigma (j_tm Gamma checked (eqT (eqT D y yf) combined
    (directed_arrow_equality_chain variance side W X a b y yd yf actor point))) ->
  derivable Sigma (j_tm Gamma (solve_outgoing_boundary variance side W X a b y yf yd combined point actor checked)
    (solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor)).
Proof.
  intros D W_type X_type a_type b_type y_type yf_type yd_type combined_type point_type actor_type checked_type.
  set (args := [checked;actor;point;combined;yd;yf;y;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (parameters variance side)) (template variance side) args 105 90).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
