From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiPullbackSection.
From CaTTExp.Derived Require ChiPostMapTriple.
From CaTTExp.Derived Require FamilyChiReverseImageBoundaryReturn.
From CaTTExp.Derived Require FamilyChiReverseRightPaths.
From CaTTExp.Derived Require FamilyChiRestrictionSquareProjection.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FamilyChiReverseWhiskering.
From CaTTExp.Derived Require FamilyChiReverseRightPosting.
From CaTTExp.Derived Require FamilyChiReverseImageRoutes.
From CaTTExp.Derived Require FamilyChiReverseLeftPosting.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Facts Require UnaryArrowTransport.
From Stdlib Require Lia.
From CaTTExp.Facts Require FamilyPullbackCommaTyping.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Derived Require ChiRightCoordinatePathTransport.
From CaTTExp.Derived Require ChiRightUnrestrictionOfMap.
From CaTTExp.Derived Require ChiRightUnrestrictionPathCongruence.

Module ChiReverseCompareImageRoutes.
(* Compare the two projected paths using the four boundary faces. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition RunSound SubstitutionJudgment TermFormation.
Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation pair := cylinder_endpoint_chain.
Local Abbreviation triple := chain_three_maps.
Definition chi_reverse_compare_image_type W T a b c d e f p q r s t u :=
  eqq W T a f (pair W T a e f (triple W T a b c e p q r) s)
    (triple W T a d e f t u s).
Local Definition parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 2) (v 5);eqm (v 0) (v 1) (v 5) (v 6);eqm (v 0) (v 1) (v 5) (v 3);eqm (v 0) (v 1) (v 4) (v 6);
   eqm (v 0) (v 1) (v 3) (v 6);
   eqq (v 0) (v 1) (v 4) (v 6) (v 10) (v 15);
   eqq (v 0) (v 1) (v 3) (v 6) (pair (v 0) (v 1) (v 3) (v 4) (v 6) (v 9) (v 15)) (v 16);
   eqq (v 0) (v 1) (v 2) (v 3) (v 8) (pair (v 0) (v 1) (v 2) (v 5) (v 3) (v 12) (v 14));
   eqq (v 0) (v 1) (v 5) (v 6) (v 13) (pair (v 0) (v 1) (v 5) (v 3) (v 6) (v 14) (v 16))].
Local Definition template :=
  lower_ty 21 (chi_reverse_compare_image_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 100). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 90 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 90 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_compare_image W T a b c d e f p q r s t u v' w x eq_r eq_qw eq_p eq_u :=
  coh (tel_ctx parameters) template [eq_u;eq_p;eq_qw;eq_r;x;w;v';u;t;s;r;q;p;f;e;d;c;b;a;T;W].
Theorem chi_reverse_compare_image_typed Sigma Gamma W T a b c d e f p q r s t u v' w x
  eq_r eq_qw eq_p eq_u :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) -> derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c e)) -> derivable Sigma (j_tm Gamma s (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma t (eqm W T a d)) -> derivable Sigma (j_tm Gamma u (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T d b)) -> derivable Sigma (j_tm Gamma w (eqm W T c e)) ->
  derivable Sigma (j_tm Gamma x (eqm W T b e)) ->
  derivable Sigma (j_tm Gamma eq_r (eqq W T c e r w)) ->
  derivable Sigma (j_tm Gamma eq_qw (eqq W T b e (pair W T b c e q w) x)) ->
  derivable Sigma (j_tm Gamma eq_p (eqq W T a b p (pair W T a d b t v'))) ->
  derivable Sigma (j_tm Gamma eq_u (eqq W T d e u (pair W T d b e v' x))) ->
  derivable Sigma (j_tm Gamma (chi_reverse_compare_image W T a b c d e f p q r s t u v' w x eq_r eq_qw eq_p eq_u)
    (chi_reverse_compare_image_type W T a b c d e f p q r s t u)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type f_type p_type q_type r_type s_type t_type u_type
    v_type w_type x_type r_match qw_match p_match u_match.
  set (args := [eq_u;eq_p;eq_qw;eq_r;x;w;v';u;t;s;r;q;p;f;e;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
End ChiReverseCompareImageRoutes.

Module FamilyChiReverseProjectedPathComparison.
(* The two paths through the first pullback projection agree over the original comma object. *)
Import Judgments.
Import ContractionReflexivityTyping PullbackConeComparison PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation.
Import ChiLeftInverse ChiConeStructures ChiPullbackSection ChiPostMapTriple FamilyChiReverseImageBoundaryReturn FamilyChiReverseRightPaths FamilyChiRestrictionSquareProjection FamilyChiTriangleCoordinates.
Import FamilyChiReverseWhiskering FamilyChiReverseRightPosting FamilyChiReverseImageRoutes FamilyChiReverseLeftPosting FamilyChiRestrictionCones.
Import FamilyChiReverseLeftWhiskeredReturn ChiReverseCompareImageRoutes ChiReverseForwardWhisker ChiReverseLeftWhiskeredReturn ChiReverseRightBoundary ChiReverseRightPosted FamilyChiReverseForwardWhisker FamilyChiReverseImageInverse FamilyChiReversePostedLeftCoordinate FamilyChiReverseRightBoundary FamilyChiReverseRightPosted FamilyChiRestrictionReverse.
Import ListNotations.
Module Image := FamilyChiReverseImageBoundaryReturn.
Module Inverse := FamilyChiReverseImageInverse.
Module Forward := FamilyChiRestrictionSquareProjection.
Module Right := FamilyChiReverseRightPosted.
Module Pair := FamilyChiReversePostedLeftCoordinate.

Section PathComparison.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation m := (FamilyChiReverseSecondProjection.family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation q := (gen H 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.J variance side S X t G) 1).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_right variance side S X t G).
Local Abbreviation pi := (Image.pi variance side X G).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation chi := (FamilyChiTriangleCoordinates.restricted_chi variance side S X t G).
Local Abbreviation beta := (FamilyChiRestrictionCone.family_chi_restriction_projection variance side S X t G).
Local Abbreviation chi_beta := (FamilyChiTriangleCoordinates.chi_beta variance side S X t G).
Local Abbreviation b_beta := (FamilyChiTriangleCoordinates.reverse_beta variance side S X t G true).
Local Abbreviation a0 := (Image.x0 variance side S X t G).
Local Abbreviation a1 := (Image.x1 variance side S X t G).
Local Abbreviation a2 := (Image.x2 variance side S X t G).
Local Abbreviation a3 := (Image.x6 variance side S X t G).
Local Abbreviation a4 := (Image.x7 variance side S X t G).
Local Definition comma_start := thenm A V T (FamilyChiReverseRightPaths.composite_coord variance side S X t G) h.
Local Definition posted_comma :=
  PullbackEndpointProjectionPasting.post_path A V T h
    (FamilyChiReverseRightPaths.composite_coord variance side S X t G)
    (FamilyChiReverseRightPaths.first_coord variance side S X t G)
    (family_chi_reverse_right_comma_path variance side S X t G).
Local Definition first_bound := chi_reverse_right_boundary_at_composite A A H0 R V T m e r q h pi
  (FamilyChiReverseRightBoundary.beta variance side S X t G).
Local Definition prefix := chi_reverse_right_posted_prefix A W A H0 V T b f e q h.
Local Definition middle := chi_reverse_right_posted_middle A W A H0 V T b f e q h chi j
  (Right.target variance side S X t G) beta chi_beta b_beta.
Local Definition normalized_left := ChiReverseForwardWhisker.tail_left A W A T b f
  (Inverse.left_coordinate variance side S X t G) (Forward.endpoint variance side S X t G)
  (Pair.endpoint variance side S X t G) (Forward.family_chi_left_forward_coordinate_return variance side S X t G)
  (Pair.canonical_eta variance side S X t G).
Local Abbreviation right_at_m := (Image.p0 variance side S X t G).
Local Abbreviation coordinate_at_m := (Image.p1 variance side S X t G).
Local Abbreviation left_return := (Image.left_return variance side S X t G).
Local Abbreviation inverse_right := (Image.p7 variance side S X t G).
Local Abbreviation posted_image := (Image.source variance side S X t G).
Local Abbreviation image_boundary := (family_chi_reverse_image_boundary_route variance side S X t G).

Definition family_chi_reverse_projected_path_comparison_route :=
  ChiLeftInverse.chain_three_maps A T a0 comma_start a3 a4 first_bound posted_comma inverse_right.
Definition family_chi_reverse_projected_path_comparison_type :=
  eqq A T a0 a4 posted_image family_chi_reverse_projected_path_comparison_route.
Local Definition paste :=
  chi_reverse_compare_image A T a0 a1 a2 comma_start a3 a4 right_at_m coordinate_at_m left_return inverse_right
    first_bound posted_comma prefix normalized_left middle
    (family_chi_reverse_left_whiskered_return variance side S X t G)
    (family_chi_reverse_forward_whisker variance side S X t G)
    (family_chi_reverse_right_boundary variance side S X t G)
    (family_chi_reverse_right_posted variance side S X t G).
Definition family_chi_reverse_projected_path_comparison :=
  PullbackConeComparison.square_chain A T a0 a4 posted_image image_boundary family_chi_reverse_projected_path_comparison_route
    (family_chi_reverse_image_boundary variance side S X t G) paste.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_projected_path_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_projected_path_comparison family_chi_reverse_projected_path_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_image_boundary_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as image.
  pose proof (family_chi_reverse_left_whiskered_return_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as left_match.
  pose proof (family_chi_reverse_forward_whisker_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as middle_match.
  pose proof (family_chi_reverse_right_boundary_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as right_match.
  pose proof (family_chi_reverse_right_posted_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as comma_match.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry image)) as image_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_formed) as (image_path & image_type & source_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_path) as (image_map & a0_type & a4_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) image_map) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  destruct (Pair.pair_edges Sigma Gamma A T _ _ _ _ _ source_type) as (_ & a3_type & _ & triple_type & inverse_type).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T a0 a1 a2 a3 right_at_m coordinate_at_m left_return
    triple_type) as (_ & a1_type & a2_type & _ & right_type & coord_type & left_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_match)) as left_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & _ & normalized_left_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry middle_match)) as middle_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ middle_formed) as (_ & _ & middle_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_match)) as right_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_formed) as (_ & _ & bound_path & _).
  destruct (Pair.pair_edges Sigma Gamma A T a0 comma_start a1 first_bound prefix bound_path)
    as (_ & comma_start_type & _ & bound_type & prefix_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comma_match)) as comma_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comma_formed) as (_ & comma_type & _ & _).
  pose proof (chi_reverse_compare_image_typed Sigma Gamma A T a0 a1 a2 comma_start a3 a4 right_at_m coordinate_at_m left_return
    inverse_right first_bound posted_comma prefix normalized_left middle _ _ _ _
    A_type T_type a0_type a1_type a2_type comma_start_type a3_type a4_type right_type coord_type left_type inverse_type
    bound_type comma_type prefix_type normalized_left_type middle_type left_match middle_match right_match comma_match) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & compared_route & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T a0 a4 posted_image image_boundary
    family_chi_reverse_projected_path_comparison_route _ _ A_type T_type a0_type a4_type image_type source_type compared_route
    image compared).
Qed.
End PathComparison.
End FamilyChiReverseProjectedPathComparison.

Module ChiReverseCoordinateTransport.
(* Solve the boundary comparison for the transported inverse coordinate witness. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiLeftInverse.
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
End ChiReverseCoordinateTransport.

Module FamilyChiReverseUnrestrictionComparison.
(* Compare the unrestriction of both first-projection maps in the reverse triangle. *)
Import Lia.
Import Judgments.
Import ContractionReflexivityTyping CylinderEvaluationPostcomposition FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation UnaryArrowTransport.
Import ChiConeStructures ChiPostMapTriple ChiPullbackSection ChiRightCoordinatePathTransport ChiRightUnrestrictionOfMap ChiRightUnrestrictionPathCongruence FamilyChiReverseImageBoundaryReturn FamilyChiReverseRightPaths FamilyChiTriangleCoordinates.
Import FamilyChiReverseImageRoutes.
Import ChiReverseCoordinateTransport FamilyChiReverseImageInverse FamilyChiReversePostedImage FamilyChiReverseProjectedPathComparison.
Import ListNotations.
Module Paths := FamilyChiReverseRightPaths.
Module Projected := FamilyChiReverseProjectedPathComparison.
Module Image := FamilyChiReverseImageBoundaryReturn.

Section Comparison.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation u' := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation u := (FamilyChiTriangleCoordinates.u variance side X G).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation H := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation t0 := (Paths.composite_coord variance side S X t G).
Local Abbreviation t1 := (Paths.first_coord variance side S X t G).
Local Abbreviation j0 := (Paths.image_composite variance side S X t G).
Local Abbreviation j1 := (Paths.left_image variance side S X t G).
Local Definition c0 := reverse_map_equality A T (Image.x0 variance side S X t G)
  (Projected.comma_start variance side S X t G) (Projected.first_bound variance side S X t G).
Local Abbreviation c1 := (Image.p7 variance side S X t G).
Local Abbreviation build := (right_unrestriction_of_map variance side E X p T u u' ell V h A).

Definition family_chi_reverse_coordinate_transport :=
  chi_reverse_coordinate_transport A T
    (Image.x0 variance side S X t G) (Projected.comma_start variance side S X t G)
    (Image.x6 variance side S X t G) (Image.x7 variance side S X t G)
    (Projected.first_bound variance side S X t G) (Projected.posted_comma variance side S X t G)
    (Image.source variance side S X t G)
    (Image.p7 variance side S X t G)
    (family_chi_reverse_projected_path_comparison variance side S X t G).
Definition family_chi_reverse_coordinate_transport_type :=
  chi_reverse_coordinate_transport_type A T
    (Image.x0 variance side S X t G) (Projected.comma_start variance side S X t G)
    (Image.x6 variance side S X t G) (Image.x7 variance side S X t G)
    (Projected.first_bound variance side S X t G) (Projected.posted_comma variance side S X t G)
    (Image.source variance side S X t G) (Image.p7 variance side S X t G).

Definition family_chi_reverse_unrestriction_comparison :=
  right_unrestriction_path_congruence variance side E X p T u u' ell V h A t0 j0 c0 t1 j1
    (family_chi_reverse_right_comma_path variance side S X t G)
    (family_chi_reverse_right_image_path variance side S X t G) c1
    (family_chi_reverse_coordinate_transport).
Definition family_chi_reverse_unrestriction_comparison_type := eqm A H (build t0 j0 c0) (build t1 j1 c1).

Local Opaque thenm reverse_map_equality right_unrestriction_of_map.
Local Lemma transported_coordinate_shape :
  let R := Rsg variance side E X p T u u' ell in
  let p1 := gen R 1 in
  let mid := move_right_coordinate_left A V T h t0 t1 (thenm A (gen R 0) T j0 p1) c0
    (family_chi_reverse_right_comma_path variance side S X t G) in
  family_chi_reverse_coordinate_transport_type =
  eqq A T (thenm A V T t1 h) (thenm A (gen R 0) T j1 p1)
    (move_right_coordinate_right A (gen R 0) T p1 j0 j1 (thenm A V T t1 h) mid
      (family_chi_reverse_right_image_path variance side S X t G)) c1.
Proof.
  cbv beta iota zeta delta [family_chi_reverse_coordinate_transport_type chi_reverse_coordinate_transport_type
    chi_reverse_transport_coordinate move_right_coordinate_left move_right_coordinate_right c0
    Image.x0 Image.x6 Image.x7 Image.source Image.pi Projected.comma_start Projected.posted_comma
    FamilyChiReversePostedImage.image FamilyChiReversePostedImage.post
    FamilyChiReverseImageInverse.right_coordinate Paths.first_coord ChiPullbackSection.chosen_chi_right
    ChiPullbackSection.E ChiPullbackSection.p ChiPullbackSection.a ChiPullbackSection.ell ChiPullbackSection.T
    ChiPullbackSection.u].
  reflexivity.
Qed.

Local Lemma reverse_coordinate_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_coordinate_transport family_chi_reverse_coordinate_transport_type) /\
  derivable Sigma (j_tm Gamma c0
    (eqm A T (Projected.comma_start variance side S X t G) (Image.x0 variance side S X t G))).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_projected_path_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (path & image & route & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) maps) as (_ & T_type & carriers).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T _ _ _ _ _ _ _ route)
    as (a_type & b_type & c_type & d_type & left & comma & right).
  pose proof (Forall_inv carriers) as A_type.
  split.
  - exact (chi_reverse_coordinate_transport_typed Sigma Gamma A T _ _ _ _ _ _ _ _ _
      A_type T_type a_type b_type c_type d_type left comma image right compared).
  - exact (reverse_map_equality_typed Sigma Gamma A T _ _ _ A_type T_type a_type b_type left).
Qed.

Theorem family_chi_reverse_coordinate_transport_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_coordinate_transport family_chi_reverse_coordinate_transport_type).
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj1 (reverse_coordinate_data_typed Sigma Gamma registry X_type S_type t_type family)).
Qed.

Theorem family_chi_reverse_unrestriction_comparison_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_unrestriction_comparison
    family_chi_reverse_unrestriction_comparison_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as E_type.
  pose proof (field 1 ltac:(cbv; lia)) as p_type.
  pose proof (field 2 ltac:(cbv; lia)) as u'_type.
  pose proof (field 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (comma_path & image_path).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comma_path)) as comma_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry image_path)) as image_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ comma_formed) as (A_map & t0_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ image_formed) as (_ & j0_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] V) A_map) as (_ & _ & As).
  pose proof (Forall_inv As) as A_type.
  destruct (reverse_coordinate_data_typed Sigma Gamma registry X_type S_type t_type family)
    as (coordinate & c0_type).
  rewrite transported_coordinate_shape in coordinate.
  unfold family_chi_reverse_unrestriction_comparison, family_chi_reverse_unrestriction_comparison_type.
  exact (right_unrestriction_path_congruence_typed variance side E X p T u u' ell V h A t0 j0 c0
    t1 j1 _ _ c1 _ Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type A_type h_type t0_type j0_type c0_type comma_path image_path coordinate).
Qed.
End Comparison.
End FamilyChiReverseUnrestrictionComparison.
