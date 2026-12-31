(* Replace the final edge of a three-edge coordinate route. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping EndpointPathNormalForms PullbackConeComparison Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapTriple LastRelativeMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 4) (v 5); eqq (v 0) (v 1) (v 4) (v 5) (v 8) (v 9)].
Local Definition comparison_type W T a b c d e f g h :=
  eqq W T a d (chain_three_maps W T a b c d e f g) (chain_three_maps W T a b c d e f h).

Definition chi_coordinate_route_congruence W T a b c d e f g h compared :=
  gencoh parameters (comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; T; a; b; c; d; e; f; g; h; compared].

Theorem chi_coordinate_route_congruence_typed Sigma Gamma W T a b c d e f g h compared :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma (chain_three_maps W T a b c d e f g) (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma h (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma compared (eqq W T c d g h)) ->
  derivable Sigma (j_tm Gamma (chi_coordinate_route_congruence W T a b c d e f g h compared)
    (comparison_type W T a b c d e f g h)).
Proof.
  intros W_type T_type route h_type compared_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T a b c d e f g route)
    as (a_type & b_type & c_type & d_type & e_type & f_type & g_type).
  set (D := tel_ctx parameters).
  set (C := comparison_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [compared; h; g; f; e; d; c; b; a; T; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Opaque thenm wh glue.

Section CoordinateChange.
Context (W U R T k p f0 f1 g0 g1 e0 e1 nf ng last_edge naturality comparison : tm).
Local Definition assoc := assoc3 W U R T k f1 p.
Local Definition target := thenm U R T f1 p.
Local Definition start := thenm W R T (thenm W U R k f1) p.
Local Definition nested := thenm W U T k target.
Local Definition endpoint := thenm W U T k g1.
Local Definition whisker := wh W U T k target g1 e1.
Local Definition current_route := relative_map_equation_right W U R T k p f1 g0 g1 e1 ng.
Local Definition new_route := relative_map_equation_right W U R T k p f1 g0 g1 e1 last_edge.
Local Definition first_route := relative_map_equation_left W U R T k p f0 f1 g0 e0 nf.
Local Definition change_route :=
  chi_coordinate_route_congruence W T start nested endpoint g0 assoc whisker ng last_edge comparison.

Definition relative_coordinate_change :=
  PullbackConeComparison.square_chain W T start g0 first_route current_route new_route naturality change_route.

Theorem relative_coordinate_change_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma naturality (relative_map_equation_naturality_type W U R T k p f0 f1 g0 g1 e0 e1 nf ng)) ->
  derivable Sigma (j_tm Gamma comparison (eqq W T endpoint g0 ng last_edge)) ->
  derivable Sigma (j_tm Gamma relative_coordinate_change
    (relative_map_equation_naturality_type W U R T k p f0 f1 g0 g1 e0 e1 nf last_edge)).
Proof.
  intros registry W_type T_type natural comparison_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (path & first & current & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (_ & start_type & target_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison_typed)) as edge_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ edge_formed) as (_ & _ & final_edge & _).
  pose proof (chi_coordinate_route_congruence_typed Sigma Gamma W T start nested endpoint g0 assoc whisker ng last_edge comparison
    W_type T_type current final_edge comparison_typed) as changed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry changed)) as changed_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ changed_formed) as (_ & _ & updated & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T start g0 first_route current_route new_route
    naturality change_route W_type T_type start_type target_type first current updated natural changed).
Qed.
End CoordinateChange.
