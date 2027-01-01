From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  CylinderEvaluationPostcomposition PullbackConeComparison ResultTypeFormation Presupposition RunSound
  SubstitutionJudgment TermFormation ResidualFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiCoordinateRouteCongruence ChiLeftInverse ChiPostMapTriple
  ChiConeStructures ChiPullbackSection ChiForwardCoordinateReturn ChiProjectedPullbackReturn
  FamilyChiReverseRightPaths FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates
  FamilyChiReverseImageRoutes FamilyChiRestrictionCones FamilyChiReverseLeftPosting.

Section ChiReverseImageBoundaryReturnProofs.
(* Cancel the left boundary after projecting the image of a reverse composite. *)
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (W T a b c d e f g h i p q s l u0 u1 v' w r old_inverse : tm).
Local Definition inverse_path :=
  chain_three_maps W T e g h i (chain W T e f g u0 u1) v' w.
Local Definition left_switch :=
  chain W T d e h l (chain_three_maps W T e f g h u0 u1 v').
Local Definition boundary_left_return := chain W T d c h s r.
Definition chi_reverse_image_boundary_return_source :=
  chain_three_maps W T a d e i (three (mH W T) a b c d p q s) l old_inverse.
Definition chi_reverse_image_boundary_return_target :=
  chain W T a h i (chain_three_maps W T a b c h p q r) w.
Definition chi_reverse_image_boundary_return_type :=
  eqq W T a i chi_reverse_image_boundary_return_source chi_reverse_image_boundary_return_target.
End Return.

Local Definition regroup_type W T a d e f g h i first l u0 u1 v' w :=
  eqq W T a i (chain_three_maps W T a d e i first l (inverse_path W T e f g h i u0 u1 v' w))
    (chain_three_maps W T a d h i first (left_switch W T d e f g h l u0 u1 v') w).

Local Definition regroup_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 7) (v 8)].
Local Definition regroup_template := lower_ty 15 (regroup_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)).
Local Definition regroup W T a d e f g h i first l u0 u1 v' w :=
  coh (tel_ctx regroup_parameters) regroup_template [w;v';u1;u0;l;first;i;h;g;f;e;d;a;T;W].
Local Lemma regroup_coherent : side_holds (s_coherent (tel_ctx regroup_parameters) regroup_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma regroup_context : derivable [] (j_ctx (tel_ctx regroup_parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma regroup_formed : derivable [] (j_ty (tel_ctx regroup_parameters) regroup_template).
Proof. apply (run_sound [] 85 _ _ regroup_context). vm_compute. reflexivity. Qed.

Local Lemma regroup_typed Sigma Gamma W T a d e f g h i first l u0 u1 v' w :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma g (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma i (mapT W T)) ->
  derivable Sigma (j_tm Gamma first (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma l (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma u0 (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma u1 (eqm W T f g)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T g h)) ->
  derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma (regroup W T a d e f g h i first l u0 u1 v' w) (regroup_type W T a d e f g h i first l u0 u1 v' w)).
Proof.
  intros W_type T_type a_type d_type e_type f_type g_type h_type i_type first_type l_type u0_type u1_type v'_type w_type.
  set (args := [w;v';u1;u0;l;first;i;h;g;f;e;d;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx regroup_parameters) regroup_template args) (regroup_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ regroup_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact regroup_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition cancel_type W T a b c d h i p q s middle r w :=
  eqq W T a i (chain_three_maps W T a d h i (three (mH W T) a b c d p q s) middle w)
    (chain W T a h i (chain_three_maps W T a b c h p q r) w).

Local Definition cancel_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 5) (v 4);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 6) (v 7);
   eqq (v 0) (v 1) (v 5) (v 6) (v 11) (chain (v 0) (v 1) (v 5) (v 4) (v 6) (v 10) (v 12))].
Local Definition cancel_template := lower_ty 15 (cancel_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Definition cancel W T a b c d h i p q s middle r w agreement :=
  coh (tel_ctx cancel_parameters) cancel_template [agreement;w;r;middle;s;q;p;i;h;d;c;b;a;T;W].
Local Lemma cancel_coherent : side_holds (s_coherent (tel_ctx cancel_parameters) cancel_template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.
Local Lemma cancel_context : derivable [] (j_ctx (tel_ctx cancel_parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma cancel_formed : derivable [] (j_ty (tel_ctx cancel_parameters) cancel_template).
Proof. apply (run_sound [] 85 _ _ cancel_context). vm_compute. reflexivity. Qed.

Local Lemma cancel_typed Sigma Gamma W T a b c d h i p q s middle r w agreement :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma i (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d c)) ->
  derivable Sigma (j_tm Gamma middle (eqm W T d h)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c h)) ->
  derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T d h middle (chain W T d c h s r))) ->
  derivable Sigma (j_tm Gamma (cancel W T a b c d h i p q s middle r w agreement) (cancel_type W T a b c d h i p q s middle r w)).
Proof.
  intros W_type T_type a_type b_type c_type d_type h_type i_type p_type q_type s_type middle_type r_type w_type agreement_type.
  set (args := [agreement;w;r;middle;s;q;p;i;h;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx cancel_parameters) cancel_template args) (cancel_template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ cancel_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact cancel_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Assemble.
Context (W T a b c d e f g h i p q s l u0 u1 v' w r old_inverse inverse left : tm).
Local Definition first := three (mH W T) a b c d p q s.
Local Definition restored := inverse_path W T e f g h i u0 u1 v' w.
Local Definition switched := left_switch W T d e f g h l u0 u1 v'.
Local Definition boundary_source := chi_reverse_image_boundary_return_source W T a b c d e i p q s l old_inverse.
Local Definition through_inverse := chain_three_maps W T a d e i first l restored.
Local Definition through_left := chain_three_maps W T a d h i first switched w.
Local Definition target := chi_reverse_image_boundary_return_target W T a b c h i p q w r.
Local Definition replace_inverse := chi_coordinate_route_congruence W T a d e i first l old_inverse restored inverse.
Local Definition regroup_left := regroup W T a d e f g h i first l u0 u1 v' w.
Local Definition return_left := cancel W T a b c d h i p q s switched r w left.

Definition chi_reverse_image_boundary_return :=
  PullbackConeComparison.square_chain W T a i boundary_source through_left target
    (PullbackConeComparison.square_chain W T a i boundary_source through_inverse through_left replace_inverse regroup_left)
    return_left.

Theorem chi_reverse_image_boundary_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT W T)) -> derivable Sigma (j_tm Gamma c (mapT W T)) ->
  derivable Sigma (j_tm Gamma f (mapT W T)) -> derivable Sigma (j_tm Gamma g (mapT W T)) ->
  derivable Sigma (j_tm Gamma h (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma s (eqm W T d c)) ->
  derivable Sigma (j_tm Gamma u0 (eqm W T e f)) -> derivable Sigma (j_tm Gamma u1 (eqm W T f g)) ->
  derivable Sigma (j_tm Gamma v' (eqm W T g h)) -> derivable Sigma (j_tm Gamma w (eqm W T h i)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c h)) ->
  derivable Sigma (j_tm Gamma boundary_source (eqm W T a i)) ->
  derivable Sigma (j_tm Gamma inverse (eqq W T e i old_inverse restored)) ->
  derivable Sigma (j_tm Gamma left (eqq W T d h switched (boundary_left_return W T c d h s r))) ->
  derivable Sigma (j_tm Gamma chi_reverse_image_boundary_return
    (chi_reverse_image_boundary_return_type W T a b c d e h i p q s l w r old_inverse)).
Proof.
  intros registry W_type T_type b_type c_type f_type g_type h_type p_type q_type s_type
    u0_type u1_type v_type w_type r_type source_type inverse_type left_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T a d e i first l old_inverse source_type)
    as (a_type & d_type & e_type & i_type & first_type & l_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse_type)) as inverse_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ inverse_formed) as (_ & _ & restored_type & _).
  pose proof (chi_coordinate_route_congruence_typed Sigma Gamma W T a d e i first l old_inverse restored inverse
    W_type T_type source_type restored_type inverse_type) as first_step.
  pose proof (regroup_typed Sigma Gamma W T a d e f g h i first l u0 u1 v' w W_type T_type
    a_type d_type e_type f_type g_type h_type i_type first_type l_type u0_type u1_type v_type w_type) as second_step.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_type)) as left_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & switched_type & _ & _).
  pose proof (cancel_typed Sigma Gamma W T a b c d h i p q s switched r w left
    W_type T_type a_type b_type c_type d_type h_type i_type p_type q_type s_type switched_type r_type w_type left_type)
    as last_step.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_step)) as last_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ last_formed) as (_ & through_left_type & target_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_step)) as first_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (_ & _ & through_inverse_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T a i boundary_source through_left target _ _
    W_type T_type a_type i_type source_type through_left_type target_type
    (PullbackConeComparison.square_chain_typed Sigma Gamma W T a i boundary_source through_inverse through_left _ _
      W_type T_type a_type i_type source_type through_inverse_type through_left_type first_step second_step) last_step).
Qed.
End Assemble.
End ChiReverseImageBoundaryReturnProofs.

(* Cancel the original left boundary in the complete projected image of the reverse composite. *)
Import FamilyChiReverseImageInverse FamilyChiReversePostedImage FamilyChiRestrictionReverse FamilyChiReversePostedLeftCoordinate.
Import ListNotations.
Module Image := FamilyChiReversePostedImage.
Module Bound := FamilyChiReverseImageInverse.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation L0 := (gen L 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation q := (gen H 1).
Local Abbreviation j := (gen L 1).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_right variance side S X t G).
Local Abbreviation chi := (FamilyChiTriangleCoordinates.old_chi variance side X G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation beta_q := (Image.beta_q variance side S X t G).
Local Abbreviation beta_l := (Image.beta_l variance side X G).
Local Definition pi := gen (Rsg variance side (part_of G 0) X (part_of G 1) T (FamilyChiTriangleCoordinates.u variance side X G) (part_of G 2) (part_of G 4)) 1.
Local Abbreviation project := (Image.image variance side S X t G).
Local Abbreviation post := (Image.post variance side S X t G).
Local Definition x0 := project (FamilyChiReverseRightPaths.image_composite variance side S X t G).
Local Definition x1 := thenm A A T m (Bound.right_coordinate variance side S X t G).
Local Definition x2 := thenm A A T m (Bound.left_coordinate variance side S X t G).
Local Definition xd := project (FamilyChiReverseRightPaths.image_through_d variance side S X t G).
Local Definition x3 := project (FamilyChiReverseRightPaths.right_image variance side S X t G).
Local Definition x4 := thenm A L0 T d (thenm L0 R T chi pi).
Local Definition x5 := Bound.left_coordinate variance side S X t G.
Local Definition x6 := Bound.right_coordinate variance side S X t G.
Local Definition x7 := project (FamilyChiReverseRightPaths.left_image variance side S X t G).
Local Definition p0 := chi_projected_right_return A A H0 R V T m e r q h pi beta_q.
Local Definition p1 := wh A A T m x6 x5 (family_chi_coordinate_comparison variance side S X t G).
Local Definition p2 := chi_projected_left_return A A L0 R T m d chi j pi beta_l.
Local Definition p3 := post (FamilyChiReverseRightPaths.image_through_d variance side S X t G)
  (FamilyChiReverseRightPaths.right_image variance side S X t G) (Image.second variance side S X t G).
Local Definition p4 := assoc3 A L0 R T d chi pi.
Local Definition p5 := wh A L0 T d (thenm L0 R T chi pi) j beta_l.
Local Definition p6 := Bound.coordinate_back variance side S X t G.
Local Definition p7 := reverse_map_equality A T x7 x6 (Bound.left_boundary variance side S X t G).
Local Definition left_return :=
  chi_left_forward_coordinate_return A A L0 T m d j x6 d beta_d p6.
Local Definition old_inverse := post (FamilyChiReverseRightPaths.right_image variance side S X t G)
  (FamilyChiReverseRightPaths.left_image variance side S X t G) (Image.inverse variance side S X t G).
Local Definition source := post (FamilyChiReverseRightPaths.image_composite variance side S X t G)
  (FamilyChiReverseRightPaths.left_image variance side S X t G)
  (family_chi_reverse_right_image_path variance side S X t G).
Local Definition canonical := Image.canonical_route variance side S X t G.
Definition family_chi_reverse_image_boundary_route :=
  chi_reverse_image_boundary_return_target A T x0 x1 x2 x6 x7 p0 p1 p7 left_return.
Definition family_chi_reverse_image_boundary_type :=
  eqq A T x0 x7 source family_chi_reverse_image_boundary_route.
Definition family_chi_reverse_image_boundary :=
  PullbackConeComparison.square_chain A T x0 x7 source canonical family_chi_reverse_image_boundary_route
    (family_chi_reverse_projected_image variance side S X t G)
    (chi_reverse_image_boundary_return A T x0 x1 x2 xd x3 x4 x5 x6 x7
      p0 p1 p2 p3 p4 p5 p6 p7 left_return old_inverse
      (family_chi_reverse_image_inverse variance side S X t G)
      (family_chi_reverse_image_left_return variance side S X t G)).

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_image_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_image_boundary family_chi_reverse_image_boundary_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_projected_image_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as projected.
  destruct (family_chi_reverse_image_endpoints_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (inverse & returned).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projected)) as projected_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ projected_formed) as (path_formed & source_type & canonical_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path_formed) as (map_formed & x0_type & x7_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T x0 xd x3 x7 _ p3 old_inverse canonical_type)
    as (_ & _ & _ & _ & first & _ & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma true A T x0 x1 x2 xd p0 p1 p2 first)
    as (_ & x1_type & x2_type & _ & p0_type & p1_type & p2_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse)) as inverse_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ inverse_formed) as (_ & _ & restored & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T x3 x5 x6 x7 _ p6 p7 restored)
    as (_ & x5_type & x6_type & _ & right_boundary & p6_type & p7_type).
  destruct (FamilyChiReversePostedLeftCoordinate.pair_edges Sigma Gamma A T x3 x4 x5 p4 p5 right_boundary)
    as (_ & x4_type & _ & p4_type & p5_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as return_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ return_formed) as (_ & _ & left_face & _).
  destruct (FamilyChiReversePostedLeftCoordinate.pair_edges Sigma Gamma A T xd x2 x6 p2 left_return left_face)
    as (_ & _ & _ & _ & left_return_type).
  pose proof (chi_reverse_image_boundary_return_typed A T x0 x1 x2 xd x3 x4 x5 x6 x7
    p0 p1 p2 p3 p4 p5 p6 p7 left_return old_inverse _ _ Sigma Gamma registry A_type T_type
    x1_type x2_type x4_type x5_type x6_type p0_type p1_type p2_type p4_type p5_type p6_type p7_type
    left_return_type canonical_type inverse returned) as combined.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry combined)) as combined_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ combined_formed) as (_ & _ & route_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T x0 x7 source canonical family_chi_reverse_image_boundary_route
    _ _ A_type T_type x0_type x7_type source_type canonical_type route_type projected combined).
Qed.
End Return.
