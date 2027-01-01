(* Solve the boundary comparison for the transported inverse coordinate witness. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_reverse_transport_coordinate W T a b c d left comma image :=
  cylinder_endpoint_chain W T c a d
    (cylinder_endpoint_chain W T c b a
      (reverse_map_equality W T b c comma) (reverse_map_equality W T a b left)) image.
Definition chi_reverse_coordinate_transport_type W T a b c d left comma image right :=
  eqq W T c d (chi_reverse_transport_coordinate W T a b c d left comma image) right.

Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 5) (v 8)
     (chain_three_maps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9))].
Local Definition template :=
  lower_ty 11 (chi_reverse_coordinate_transport_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 80 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 80 _ _ context_formed). vm_compute. reflexivity. Qed.
Definition chi_reverse_coordinate_transport W T a b c d left comma image right compared :=
  coh (tel_ctx parameters) template [compared;right;image;comma;left;d;c;b;a;T;W].

Theorem chi_reverse_coordinate_transport_typed Sigma Gamma W T a b c d left comma image right compared :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma left (eqm W T a b)) -> derivable Sigma (j_tm Gamma comma (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma image (eqm W T a d)) -> derivable Sigma (j_tm Gamma right (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma compared (eqq W T a d image
    (chain_three_maps W T a b c d left comma right))) ->
  derivable Sigma (j_tm Gamma (chi_reverse_coordinate_transport W T a b c d left comma image right compared)
    (chi_reverse_coordinate_transport_type W T a b c d left comma image right)).
Proof.
  intros W_type T_type a_type b_type c_type d_type left_type comma_type image_type right_type compared_type.
  set (args := [compared;right;image;comma;left;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
