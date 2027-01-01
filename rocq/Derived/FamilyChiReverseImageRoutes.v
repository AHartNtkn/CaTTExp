From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Derived Require ChiPostMapTriple.
From CaTTExp.Facts Require FamilyPullbackCommaTyping.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require PullbackConeCenterComputation.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require PullbackFormation.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require SelfPullSupportingCoherences.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiProjectedPullbackReturn.
From CaTTExp.Derived Require ChiRestrictionCoordinates.
From CaTTExp.Derived Require FamilyChiReverseRightPaths.
From CaTTExp.Derived Require FamilyChiReverseSecondProjection.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require ChiPullbackSection.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Derived Require FamilyChiTriangleArrows.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Derived Require ChiForwardCoordinateReturn.
From CaTTExp.Derived Require PullbackCoordinateComparison.

Module ChiReverseImagePasting.
(* Regroup the image path so that the pullback square is the first edge. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiLeftInverse ChiPostMapTriple.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_reverse_image_original A R a b c d e f x y z p q :=
  chain_three_maps A R a b e f x
    (chain_three_maps A R b c d e y (reverse_map_equality A R d c z) p) q.
Definition chi_reverse_image_regrouped A R a b c d e f x y z p q :=
  chain_three_maps A R a d e f (three (mH A R) a b c d x y z) p q.
Definition chi_reverse_image_pasting_type A R a b c d e f x y z p q :=
  eqq A R a f (chi_reverse_image_original A R a b c d e f x y z p q)
    (chi_reverse_image_regrouped A R a b c d e f x y z p q).

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition template :=
  lower_ty 13 (chi_reverse_image_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.
Definition chi_reverse_image_pasting A R a b c d e f x y z p q :=
  coh (tel_ctx parameters) template [q;p;z;y;x;f;e;d;c;b;a;R;A].

Theorem chi_reverse_image_pasting_typed Sigma Gamma A R a b c d e f x y z p q :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma a (mapT A R)) -> derivable Sigma (j_tm Gamma b (mapT A R)) ->
  derivable Sigma (j_tm Gamma c (mapT A R)) -> derivable Sigma (j_tm Gamma d (mapT A R)) ->
  derivable Sigma (j_tm Gamma e (mapT A R)) -> derivable Sigma (j_tm Gamma f (mapT A R)) ->
  derivable Sigma (j_tm Gamma x (eqm A R a b)) -> derivable Sigma (j_tm Gamma y (eqm A R b c)) ->
  derivable Sigma (j_tm Gamma z (eqm A R d c)) -> derivable Sigma (j_tm Gamma p (eqm A R d e)) ->
  derivable Sigma (j_tm Gamma q (eqm A R e f)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_pasting A R a b c d e f x y z p q)
    (chi_reverse_image_pasting_type A R a b c d e f x y z p q)).
Proof.
  intros A_type R_type a_type b_type c_type d_type e_type f_type x_type y_type z_type p_type q_type.
  set (args := [q;p;z;y;x;f;e;d;c;b;a;R;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.

Local Definition edge_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)].
Local Definition edge_type A R a b c d x x' y z :=
  eqq A R a d (chain_three_maps A R a b c d x y z) (chain_three_maps A R a b c d x' y z).
Local Definition edge_template :=
  lower_ty 11 (edge_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).
Local Lemma edge_coherent : side_holds (s_coherent (tel_ctx edge_parameters) edge_template).
Proof. apply (coherent_b_sound 65). vm_compute. reflexivity. Qed.
Local Lemma edge_context_formed : derivable [] (j_ctx (tel_ctx edge_parameters)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma edge_formed : derivable [] (j_ty (tel_ctx edge_parameters) edge_template).
Proof. apply (run_sound [] 60 _ _ edge_context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_image_change_first A R a b c d x x' y z agreement :=
  coh (tel_ctx edge_parameters) edge_template [agreement;z;y;x';x;d;c;b;a;R;A].

Theorem chi_reverse_image_change_first_typed Sigma Gamma A R a b c d x x' y z agreement :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma (chain_three_maps A R a b c d x y z) (eqm A R a d)) ->
  derivable Sigma (j_tm Gamma x' (eqm A R a b)) ->
  derivable Sigma (j_tm Gamma agreement (eqq A R a b x x')) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_change_first A R a b c d x x' y z agreement)
    (edge_type A R a b c d x x' y z)).
Proof.
  intros A_type R_type original x'_type agreement_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R a b c d x y z original)
    as (a_type & b_type & c_type & d_type & x_type & y_type & z_type).
  set (args := [agreement;z;y;x';x;d;c;b;a;R;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx edge_parameters) edge_template args) (edge_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ edge_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact edge_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.
End ChiReverseImagePasting.

Module FamilyChiReversePostedImage.
(* Project the complete reverse image path and compute its middle pullback square. *)
Import Judgments.
Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping ProductProjectionTyping PullbackConeCenterComputation PullbackConeComparison PullbackEndpointProjectionPasting PullbackFormation ResidualFormation ResultTypeFormation SelfPullSupportingCoherences UnaryArrowTransport.
Import ChiLeftInverse ChiConeStructures ChiPostMapTriple ChiProjectedPullbackReturn ChiRestrictionCoordinates FamilyChiReverseRightPaths FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping ChiPullbackSection.
Import FamilyChiRestrictionCones FamilyChiTriangleArrows.
Import ChiReverseImagePasting FamilyChiRestriction FamilyChiRestrictionCone FamilyChiTriangleArrow.
Import ListNotations.
Module Paths := FamilyChiReverseRightPaths.

Section Image.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation u := (FamilyChiTriangleCoordinates.u variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation H0 := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation q := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.L variance side X G) 1).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation chi := (chosen_chi_forward variance side X G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation image_left := (Paths.left_image variance side S X t G).
Local Abbreviation image_right := (Paths.right_image variance side S X t G).
Local Abbreviation start := (Paths.image_composite variance side S X t G).
Local Abbreviation right := (Paths.image_through_d variance side S X t G).
Local Abbreviation original := (family_chi_reverse_right_image_path variance side S X t G).
Local Definition first_corner := thenm A A R m image_left.
Local Definition second_corner := thenm A A R m image_right.
Local Abbreviation pi := (gen (Rsg variance side E X p T u a ell) 1).
Local Definition x := assoc3 A A H0 R m e r.
Local Definition y := wh A A R m image_left image_right (gen Q 3).
Local Definition z := assoc3 A A L R m d chi.
Local Definition second := PullbackEndpointProjectionPasting.post_path A L R chi (thenm A A L m d) d beta_d.
Local Definition inverse := reverse_map_equality A R image_left image_right (gen Q 3).
Local Definition middle := three (mH A R) start first_corner second_corner right x y z.
Local Definition regrouped :=
  chi_reverse_image_regrouped A R start first_corner second_corner right image_right image_left x y z second inverse.
Definition post x y e := PullbackEndpointProjectionPasting.post_path A R T pi x y e.
Definition image x := thenm A R T x pi.
Local Definition distributed :=
  chi_post_map_triple_path false A R T pi start right image_right image_left middle second inverse.
Local Definition regroup :=
  chi_reverse_image_pasting A R start first_corner second_corner right image_right image_left x y z second inverse.
Local Definition beta_q := chi_restriction_first_coordinate variance side E X p T u a ell V h.
Local Definition beta_l := chi_first_coordinate variance side E X p T u a ell.

Local Definition distributed_image_type :=
  eqq A T (image start) (image image_left) (post start image_left original) distributed.
Local Definition distributed_comparison :=
  PullbackConeComparison.square_chain A T (image start) (image image_left)
    (post start image_left original) (post start image_left regrouped) distributed
    (PullbackConeCenterComputation.post_equation A R T pi start image_left original regrouped regroup)
    (chi_post_map_triple true false A R T pi start right image_right image_left middle second inverse).

Local Definition square_comparison :=
  chi_projected_pullback_return_comparison A A H0 L R V T m e d r chi q j h pi beta_q beta_l (gen Q 3).
Local Definition distributed_square :=
  chi_post_map_triple_path true A R T pi start first_corner second_corner right x y z.
Local Definition distribute_square :=
  chi_post_map_triple true true A R T pi start first_corner second_corner right x y z.

Local Definition canonical_square :=
  chi_projected_pullback_return A A H0 L R V T m e d r chi q j h pi beta_q beta_l (gen Q 3).
Definition family_chi_reverse_image_coordinate_square :=
  PullbackConeComparison.square_chain A T (image start) (image right)
    (post start right middle) distributed_square canonical_square distribute_square square_comparison.
Definition family_chi_reverse_image_coordinate_square_type :=
  eqq A T (image start) (image right) (post start right middle) canonical_square.
Local Definition canonical_route :=
  chain_three_maps A T (image start) (image right) (image image_right) (image image_left)
    canonical_square (post right image_right second) (post image_right image_left inverse).
Definition family_chi_reverse_projected_image_type :=
  eqq A T (image start) (image image_left) (post start image_left original) canonical_route.
Definition family_chi_reverse_projected_image :=
  PullbackConeComparison.square_chain A T (image start) (image image_left)
    (post start image_left original) distributed canonical_route distributed_comparison
    (chi_reverse_image_change_first A T (image start) (image right) (image image_right) (image image_left)
      (post start right middle) canonical_square (post right image_right second) (post image_right image_left inverse)
      family_chi_reverse_image_coordinate_square).

(* Prefer unfolding the named route pieces over the shared pasting operations. *)
Local Strategy 1000 [thenm postc glue PullbackConeComparison.square_chain].
Local Lemma distributed_and_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma distributed_comparison distributed_image_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_image_coordinate_square family_chi_reverse_image_coordinate_square_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 1 ltac:(cbv; repeat constructor)) as p_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  pose proof (field 4 ltac:(cbv; repeat constructor)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] H0) map_formed) as (_ & H_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (r_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & _).
  pose proof (pull_first_projection_typed Sigma Gamma H0 L R r chi registry H_type L_type R_type r_type chi_type)
    as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma H0 L R r chi registry H_type L_type R_type r_type chi_type)
    as (d_type & sq_type).
  cbv zeta in e_type, d_type, sq_type.
  destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & pi_type & beta_l_type & beta_q_type).
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as m_type.
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & old).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R start first_corner image_right image_left
    x _ inverse old) as (start_type & first_corner_type & right_image_type & left_image_type & x_type & subpath & inv_type).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R first_corner second_corner right image_right
    y _ second subpath) as (_ & second_corner_type & right_type & _ & y_type & _ & second_type).
  pose proof (assoc3_typed Sigma Gamma A A L R m d chi A_type A_type L_type R_type m_type d_type chi_type) as z_type.
  pose proof (chi_reverse_image_pasting_typed Sigma Gamma A R start first_corner second_corner right image_right
    image_left x y z second inverse A_type R_type start_type first_corner_type second_corner_type right_type
    right_image_type left_image_type x_type y_type z_type second_type inv_type) as paste.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry paste)) as paste_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paste_formed) as (_ & _ & grouped_type & _).
  pose proof (PullbackConeCenterComputation.post_equation_typed Sigma Gamma A R T pi start image_left original regrouped
    regroup A_type R_type T_type pi_type start_type left_image_type old grouped_type paste) as posted.
  pose proof (chi_post_map_triple_typed Sigma Gamma true false A R T pi start right image_right image_left
    middle second inverse A_type R_type T_type pi_type grouped_type) as expanded.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted)) as posted_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posted_formed) as (paths & post_old & post_regrouped & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paths) as (_ & image_start & image_finish & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry expanded)) as expanded_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ expanded_formed) as (_ & _ & distributed_type & _).
  split.
  - exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (image start) (image image_left)
      (post start image_left original) (post start image_left regrouped) distributed _ _
      A_type T_type image_start image_finish post_old post_regrouped distributed_type posted expanded).
  - destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
      as (_ & j_type & _ & _).
    pose proof (chi_projected_pullback_return_comparison_typed Sigma Gamma A A H0 L R V T m e d r chi q j h pi
      beta_q beta_l (gen Q 3) registry A_type A_type H_type L_type R_type V_type T_type m_type
      e_type d_type r_type chi_type q_type j_type h_type pi_type beta_q_type beta_l_type sq_type) as compared.
    destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R start right image_right image_left middle second inverse
      grouped_type) as (_ & _ & _ & _ & middle_type & _ & _).
    pose proof (chi_post_map_triple_typed Sigma Gamma true true A R T pi start first_corner second_corner right x y z
      A_type R_type T_type pi_type middle_type) as distributed_middle.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distributed_middle)) as distributed_formed.
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ distributed_formed)
      as (square_paths & posted_square & distributed_square_type & _).
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_paths) as (_ & image_start' & image_right_type & _).
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & canonical_square_type & _).
    exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (image start) (image right)
      (post start right middle) distributed_square canonical_square distribute_square square_comparison
      A_type T_type image_start' image_right_type posted_square distributed_square_type canonical_square_type
      distributed_middle compared).
Qed.
Theorem family_chi_reverse_projected_image_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_projected_image family_chi_reverse_projected_image_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (distributed_and_square_typed Sigma Gamma registry X_type S_type t_type family)
    as (expanded & square).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry expanded)) as expanded_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ expanded_formed) as (paths & orig_type & dist_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paths) as (map_formed & image_start & image_finish & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square)) as square_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_formed) as (_ & _ & canonical_square_type & _).
  pose proof (chi_reverse_image_change_first_typed Sigma Gamma A T (image start) (image right)
    (image image_right) (image image_left) (post start right middle) canonical_square
    (post right image_right second) (post image_right image_left inverse)
    family_chi_reverse_image_coordinate_square A_type T_type dist_type canonical_square_type square) as replaced.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry replaced)) as replaced_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ replaced_formed) as (_ & _ & canonical_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (image start) (image image_left)
    (post start image_left original) distributed canonical_route distributed_comparison _
    A_type T_type image_start image_finish orig_type dist_type canonical_type expanded replaced).
Qed.
End Image.
End FamilyChiReversePostedImage.

Module ChiReverseImageInverse.
(* Read the inverse image square through its two coordinate boundaries. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackEndpointProjectionPasting ConeSubstitution PasteSubstitution RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.

Section Inverse.
Context (W R T p a b c d alpha beta square : tm).
Local Definition image x := thenm W R T x p.
Local Definition post x y proof := PullbackEndpointProjectionPasting.post_path W R T p x y proof.
Definition chi_reverse_image_square_route :=
  chain_three_maps W T c (image a) (image b) d
    (reverse_map_equality W T (image a) c alpha) (post a b square) beta.
Definition chi_reverse_image_inverse_route :=
  chain_three_maps W T (image b) d c (image a) beta
    (reverse_map_equality W T c d chi_reverse_image_square_route)
    (reverse_map_equality W T (image a) c alpha).
Definition chi_reverse_image_inverse_type :=
  eqq W T (image b) (image a) (post b a (reverse_map_equality W R a b square)) chi_reverse_image_inverse_route.
End Inverse.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 7);
   eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition template :=
  chi_reverse_image_inverse_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_image_inverse W R T p a b c d alpha beta square :=
  coh (tel_ctx parameters) template [square;beta;alpha;d;c;b;a;p;T;R;W].

Local Lemma template_instance W R T p a b c d alpha beta square :
  template[^ [square;beta;alpha;d;c;b;a;p;T;R;W]] = chi_reverse_image_inverse_type W R T p a b c d alpha beta square.
Proof.
  unfold template, chi_reverse_image_inverse_type, chi_reverse_image_inverse_route, chi_reverse_image_square_route,
    image, post, chain_three_maps.
  rewrite subst_eqq.
  repeat first [rewrite reverse_map_equality_substitution | rewrite unary_post_path_substitution |
    rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | progress cbn [sub_args map]].
  reflexivity.
Qed.

Theorem chi_reverse_image_inverse_typed Sigma Gamma W R T p a b c d alpha beta square :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma a (mapT W R)) -> derivable Sigma (j_tm Gamma b (mapT W R)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W T (thenm W R T a p) c)) ->
  derivable Sigma (j_tm Gamma beta (eqm W T (thenm W R T b p) d)) ->
  derivable Sigma (j_tm Gamma square (eqm W R a b)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_image_inverse W R T p a b c d alpha beta square)
    (chi_reverse_image_inverse_type W R T p a b c d alpha beta square)).
Proof.
  intros W_type R_type T_type p_type a_type b_type c_type d_type alpha_type beta_type square_type.
  rewrite <- (template_instance W R T p a b c d alpha beta square).
  set (args := [square;beta;alpha;d;c;b;a;p;T;R;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
End ChiReverseImageInverse.

Module FamilyChiReverseImageInverse.
(* The last edge of the projected reverse image is the inverse coordinate square. *)
Import Judgments.
Import FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping ProductProjectionTyping ContractionReflexivityTyping JudgmentPresentations Presupposition PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiForwardCoordinateReturn FamilyChiReverseSecondProjection FibrationCommaTyping ChiRestrictionCoordinates ChiLeftInverse ChiConeStructures ChiPullbackSection FamilyChiTriangleCoordinates ChiPostMapTriple ChiProjectedPullbackReturn FamilyChiReverseRightPaths PullbackCoordinateComparison.
Import FamilyChiTriangleArrows FamilyChiRestrictionCones.
Import FamilyChiTriangleArrow FamilyChiRestriction ChiReverseImageInverse FamilyChiRestrictionReverse FamilyChiReversePostedImage.
Import ListNotations.
Module Image := FamilyChiReversePostedImage.

Local Lemma inverse_argument Sigma Gamma W X a b e :
  derivable Sigma (j_tm Gamma (reverse_map_equality W X a b e) (eqm W X b a)) ->
  derivable Sigma (j_tm Gamma e (eqm W X a b)).
Proof.
  intro typed.
  apply term_derivation_iff in typed as (ps & row & checked).
  set (D := tel_ctx [star;star;mapT (var 0) (var 1);mapT (var 0) (var 1);eqm (var 0) (var 1) (var 2) (var 3)]).
  set (C := eqm (var 4) (var 3) (var 1) (var 2)).
  change (Some ([j_ty D C;j_side (s_coherent D C);j_sub Gamma [e;b;a;X;W] D], eqm W X b a) = Some (ps, eqm W X b a)) in row.
  inversion row; subst ps.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as input.
  apply substitution_iff in input as (_ & arguments).
  apply arguments_ext_iff in arguments as (_ & edge).
  exact edge.
Qed.

Section Inverse.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation L := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation H0 := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation q := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.L variance side X G) 1).
Local Abbreviation pi := (gen (Rsg variance side (part_of G 0) X (part_of G 1) T (FamilyChiTriangleCoordinates.u variance side X G) (part_of G 2) (part_of G 4)) 1).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation chi := (chosen_chi_forward variance side X G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation left_image := (FamilyChiReverseRightPaths.left_image variance side S X t G).
Local Abbreviation right_image := (FamilyChiReverseRightPaths.right_image variance side S X t G).
Local Abbreviation beta_q := (Image.beta_q variance side S X t G).
Local Abbreviation beta_l := (Image.beta_l variance side X G).
Local Definition left_boundary := ChiProjectedPullbackReturn.compare_left_at A H0 R V T e r q h pi beta_q.
Local Definition right_boundary := ChiProjectedPullbackReturn.compare_right_at A L R T d chi j pi beta_l.
Definition right_coordinate := thenm A V T (thenm A H0 V e q) h.
Local Definition left_coordinate := thenm A L T d j.
Local Definition coord := family_chi_coordinate_comparison variance side S X t G.
Local Definition reverse_square := reverse_map_equality A R left_image right_image (gen Q 3).

Definition family_chi_reverse_image_inverse :=
  chi_reverse_image_inverse A R T pi left_image right_image right_coordinate left_coordinate
    left_boundary right_boundary (gen Q 3).
Definition family_chi_reverse_image_inverse_route :=
  chain_three_maps A T (thenm A R T right_image pi) left_coordinate right_coordinate (thenm A R T left_image pi)
    right_boundary (reverse_map_equality A T right_coordinate left_coordinate coord)
    (reverse_map_equality A T (thenm A R T left_image pi) right_coordinate left_boundary).
Definition family_chi_reverse_image_inverse_type :=
  eqq A T (thenm A R T right_image pi) (thenm A R T left_image pi)
    (PullbackEndpointProjectionPasting.post_path A R T pi right_image left_image reverse_square)
    family_chi_reverse_image_inverse_route.

Local Opaque thenm assoc3 wh glue postc cone_beta.
Local Lemma coordinate_shape :
  coord = chi_reverse_image_square_route A R T pi left_image right_image right_coordinate left_coordinate
    left_boundary right_boundary (gen Q 3).
Proof.
  unfold coord, family_chi_coordinate_comparison.
  rewrite pullback_coordinate_comparison_shape.
  reflexivity.
Qed.

Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Definition coordinate_back := reverse_map_equality A T right_coordinate left_coordinate coord.
Definition family_chi_reverse_image_left_return :=
  chi_left_forward_coordinate_return_comparison A A L R T m d chi j pi right_coordinate d beta_l beta_d coordinate_back.
Definition family_chi_reverse_image_left_return_type :=
  chi_left_forward_coordinate_return_type A A L R T m d chi j pi right_coordinate d beta_l beta_d coordinate_back.

Theorem family_chi_reverse_image_endpoints_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_image_inverse family_chi_reverse_image_inverse_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_image_left_return family_chi_reverse_image_left_return_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coordinate & _).
  change (derivable Sigma (j_tm Gamma coord (eqm A T right_coordinate left_coordinate))) in coordinate.
  rewrite coordinate_shape in coordinate.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T right_coordinate _ _ left_coordinate _ _ right_boundary coordinate)
    as (right_type & _ & _ & left_type & edge & _ & right_boundary_type).
  pose proof (inverse_argument Sigma Gamma A T (thenm A R T left_image pi) right_coordinate left_boundary edge) as left_boundary_type.
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & image_path).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R _ _ right_image left_image _ _ reverse_square image_path)
    as (_ & _ & right_image_type & left_image_type & _ & _ & reverse_square_type).
  pose proof (inverse_argument Sigma Gamma A R left_image right_image (gen Q 3) reverse_square_type) as square_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square_type)) as square_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_formed) as (maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] R) maps) as (_ & R_type & carriers).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coordinate)) as coord_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ coord_formed) as (T_maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) T_maps) as (_ & T_type & _).
  set (E := part_of G 0).
  set (base := part_of G 1).
  set (a := part_of G 2).
  set (ell := part_of G 4).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 1 ltac:(cbv; repeat constructor)) as base_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  pose proof (field 4 ltac:(cbv; repeat constructor)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X base registry E_type X_type base_type)
    as (_ & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X base t registry
    E_type S_type X_type base_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (chi_restriction_coordinates_typed variance side E X base T _ a ell V h Sigma Gamma registry
    E_type X_type base_type T_type u_type a_type ell_type V_type h_type) as (_ & pi_type & beta_l_type & _).
  pose proof (Forall_inv carriers) as A_type.
  split.
  - unfold family_chi_reverse_image_inverse, family_chi_reverse_image_inverse_type, family_chi_reverse_image_inverse_route.
    rewrite coordinate_shape.
    exact (chi_reverse_image_inverse_typed Sigma Gamma A R T pi left_image right_image right_coordinate left_coordinate
      left_boundary right_boundary (gen Q 3) A_type R_type T_type pi_type
      left_image_type right_image_type right_type left_type left_boundary_type right_boundary_type square_type).
  - destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
      as (L_type & _ & chi_type & _).
    destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
      as [_ d_type _ _ _ _].
    destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
      as (_ & j_type & _ & _).
    destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
      as (_ & _ & W_type & _ & _ & _ & _ & _ & f_type & b_type).
    pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma A _ A _ _ A_type W_type A_type b_type f_type) as m_type.
    pose proof (family_chi_reverse_second_projection_typed variance side S X t G Sigma Gamma
      registry X_type S_type t_type family) as beta_d_type.
    pose proof (reverse_map_equality_typed Sigma Gamma A T right_coordinate left_coordinate coord
      A_type T_type right_type left_type ltac:(rewrite coordinate_shape; exact coordinate)) as rev_type.
    exact (chi_left_forward_coordinate_return_comparison_typed Sigma Gamma A A L R T m d chi j pi
      right_coordinate d beta_l beta_d coordinate_back A_type A_type L_type R_type T_type m_type d_type chi_type
      j_type pi_type right_type d_type beta_l_type beta_d_type rev_type).
Qed.
End Inverse.
End FamilyChiReverseImageInverse.
