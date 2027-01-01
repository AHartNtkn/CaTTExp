(* Replace the three supplied χ edges by the paths of their first coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  PasteSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiPostMapTriple RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Section EdgePasting.
Context (W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord : tm).
Local Definition image f := thenm W R T f p.
Local Definition backward := reverse_map_equality W R d c e2.
Local Definition posted_supplied := chi_post_map_triple_path false W R T p a b c d e0 e1 backward.

Definition chi_coordinate_bridge :=
  cylinder_endpoint_chain W T (image a) z (image d) right_coord
    (reverse_map_equality W T (image d) z left_coord).

Definition chi_coordinate_edge_pasting_type :=
  eqq W T (image a) (image d) chi_coordinate_bridge posted_supplied.
End EdgePasting.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 7) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 3)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 7) (v 3)) (v 8);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 14) (v 12) (v 9);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 8) (v 12) (v 13) (v 10);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 7) (v 6) (v 8) (v 15) (v 13) (v 11)].

Definition chi_coordinate_edge_pasting W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl :=
  gencoh parameters (chi_coordinate_edge_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 14) (v 15))
    [W; R; T; p; a; b; c; d; z; e0; e1; e2; eta_b; eta_c; right_coord; left_coord; br; bc; bl].

Local Definition template_type :=
  chi_coordinate_edge_pasting_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 4) (v 3).

Local Lemma template_instance W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl :
  template_type[^ [bl; bc; br; left_coord; right_coord; eta_c; eta_b; e2; e1; e0; z; d; c; b; a; p; T; R; W]] =
  chi_coordinate_edge_pasting_type W R T p a b c d z e0 e1 e2 right_coord left_coord.
Proof.
  unfold template_type, chi_coordinate_edge_pasting_type, chi_coordinate_bridge,
    image, posted_supplied, backward, cylinder_endpoint_chain, chi_post_map_triple_path,
    chi_map_triple, three, ChiLeftInverse.chain_three_maps, PullbackEndpointProjectionPasting.post_path.
  cbv beta iota zeta.
  rewrite subst_eqq, !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_thenm, !reverse_map_equality_substitution.
  reflexivity.
Qed.

Local Lemma template_formed : derivable [] (j_ty (tel_ctx parameters) template_type).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (context : derivable [] (j_ctx (tel_ctx parameters))) by
    (apply (run_sound [] 48 [] _ empty); vm_compute; reflexivity).
  apply (run_sound [] 48 _ _ context). vm_compute. reflexivity.
Qed.

Local Lemma edge_pasting_arguments_typed Sigma Gamma W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W R)) -> derivable Sigma (j_tm Gamma d (mapT W R)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W R a b)) -> derivable Sigma (j_tm Gamma e1 (eqm W R b c)) ->
  derivable Sigma (j_tm Gamma e2 (eqm W R d c)) ->
  derivable Sigma (j_tm Gamma eta_b (eqm W T (thenm W R T b p) z)) ->
  derivable Sigma (j_tm Gamma eta_c (eqm W T (thenm W R T c p) z)) ->
  derivable Sigma (j_tm Gamma right_coord (eqm W T (thenm W R T a p) z)) ->
  derivable Sigma (j_tm Gamma left_coord (eqm W T (thenm W R T d p) z)) ->
  derivable Sigma (j_tm Gamma br (map_path_projection_type W R T p a b z right_coord eta_b e0)) ->
  derivable Sigma (j_tm Gamma bc (map_path_projection_type W R T p b c z eta_b eta_c e1)) ->
  derivable Sigma (j_tm Gamma bl (map_path_projection_type W R T p d c z left_coord eta_c e2)) ->
  derivable Sigma (j_sub Gamma [bl; bc; br; left_coord; right_coord; eta_c; eta_b; e2; e1; e0; z; d; c; b; a; p; T; R; W] (tel_ctx parameters)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type d_type z_type e0_type e1_type e2_type eta_b_type eta_c_type
    right_type left_type br_type bc_type bl_type.
  apply substitution_iff. split.
  - exact (type_context _ _ _ (derivable_registry_extension [] Sigma _ template_formed)).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem chi_coordinate_edge_pasting_typed Sigma Gamma W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W R)) -> derivable Sigma (j_tm Gamma d (mapT W R)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W R a b)) -> derivable Sigma (j_tm Gamma e1 (eqm W R b c)) ->
  derivable Sigma (j_tm Gamma e2 (eqm W R d c)) ->
  derivable Sigma (j_tm Gamma eta_b (eqm W T (thenm W R T b p) z)) ->
  derivable Sigma (j_tm Gamma eta_c (eqm W T (thenm W R T c p) z)) ->
  derivable Sigma (j_tm Gamma right_coord (eqm W T (thenm W R T a p) z)) ->
  derivable Sigma (j_tm Gamma left_coord (eqm W T (thenm W R T d p) z)) ->
  derivable Sigma (j_tm Gamma br (map_path_projection_type W R T p a b z right_coord eta_b e0)) ->
  derivable Sigma (j_tm Gamma bc (map_path_projection_type W R T p b c z eta_b eta_c e1)) ->
  derivable Sigma (j_tm Gamma bl (map_path_projection_type W R T p d c z left_coord eta_c e2)) ->
  derivable Sigma (j_tm Gamma (chi_coordinate_edge_pasting W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl)
    (chi_coordinate_edge_pasting_type W R T p a b c d z e0 e1 e2 right_coord left_coord)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type d_type z_type e0_type e1_type e2_type eta_b_type eta_c_type
    right_type left_type br_type bc_type bl_type.
  pose proof (edge_pasting_arguments_typed Sigma Gamma W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl
    W_type R_type T_type p_type a_type b_type c_type d_type z_type e0_type e1_type e2_type eta_b_type eta_c_type
    right_type left_type br_type bc_type bl_type) as arguments.
  rewrite <- (template_instance W R T p a b c d z e0 e1 e2 eta_b eta_c right_coord left_coord br bc bl).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template_type [bl; bc; br; left_coord; right_coord; eta_c; eta_b; e2; e1; e0; z; d; c; b; a; p; T; R; W])
    (template_type[^ [bl; bc; br; left_coord; right_coord; eta_c; eta_b; e2; e1; e0; z; d; c; b; a; p; T; R; W]]))).
  apply reflexivity_apply_coherence.
  - exact (derivable_registry_extension [] Sigma _ template_formed).
  - apply (coherent_b_sound 44). vm_compute. reflexivity.
  - exact arguments.
Qed.
