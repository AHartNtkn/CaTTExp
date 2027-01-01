(* Paste two map paths that preserve a relative equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  GenericTemplateInstantiation Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 7);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 7);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 3)) (v 7);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 10) (v 11) (v 8);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 11) (v 12) (v 9)].

Local Definition pasted_type W R T p a b c z e f eta theta :=
  map_path_projection_type W R T p a c z eta theta (cylinder_endpoint_chain W R a b c e f).

Definition map_path_projection_paste W R T p a b c z e f eta0 eta1 eta2 h0 h1 :=
  gencoh parameters (pasted_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 12))
    [W; R; T; p; a; b; c; z; e; f; eta0; eta1; eta2; h0; h1].

Theorem map_path_projection_paste_typed Sigma Gamma W R T p a b c z e f eta0 eta1 eta2 h0 h1 :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W R)) -> derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (eqm W R a b)) -> derivable Sigma (j_tm Gamma f (eqm W R b c)) ->
  derivable Sigma (j_tm Gamma eta0 (eqm W T (thenm W R T a p) z)) ->
  derivable Sigma (j_tm Gamma eta1 (eqm W T (thenm W R T b p) z)) ->
  derivable Sigma (j_tm Gamma eta2 (eqm W T (thenm W R T c p) z)) ->
  derivable Sigma (j_tm Gamma h0 (map_path_projection_type W R T p a b z eta0 eta1 e)) ->
  derivable Sigma (j_tm Gamma h1 (map_path_projection_type W R T p b c z eta1 eta2 f)) ->
  derivable Sigma (j_tm Gamma (map_path_projection_paste W R T p a b c z e f eta0 eta1 eta2 h0 h1)
    (pasted_type W R T p a b c z e f eta0 eta2)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type z_type e_type f_type eta0_type eta1_type eta2_type h0_type h1_type.
  set (D := tel_ctx parameters).
  set (C := pasted_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 2)).
  set (args := [h1; h0; eta2; eta1; eta0; f; e; z; c; b; a; p; T; R; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 54 [] _ empty). vm_compute. reflexivity. }
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 34). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
