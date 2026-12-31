(* Replace the final edge of a three-edge coordinate route. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapTriple.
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
