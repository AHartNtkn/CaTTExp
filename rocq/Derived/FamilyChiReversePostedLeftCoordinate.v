(* The final two edges of the reverse left-projection path agree after projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms
  FibrationCommaFormation FibrationPremiseTyping JudgmentPresentations ProductProjectionTyping ResultTypeFormation
  SubstitutionJudgment TermFormation ResidualFormation.
From CaTTExp.Derived Require Import ChiCoordinateRouteCongruence ChiRightCoordinatePostcomposition ChiLeftCoordinates ChiLeftRestrictionNaturality ChiLeftRestrictionCoordinateNaturality
  ChiPostMapTriple ChiPostedCoordinatePaste ChiRightKNormalization FamilyChiReverseLeftCoordinate
  FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping LastMapNaturality.
Import ListNotations.

Local Lemma pair_edges Sigma Gamma W U a b c p q :
  derivable Sigma (j_tm Gamma (cylinder_endpoint_chain W U a b c p q) (eqm W U a c)) ->
  derivable Sigma (j_tm Gamma a (mapT W U)) /\ derivable Sigma (j_tm Gamma b (mapT W U)) /\
  derivable Sigma (j_tm Gamma c (mapT W U)) /\
  derivable Sigma (j_tm Gamma p (eqm W U a b)) /\ derivable Sigma (j_tm Gamma q (eqm W U b c)).
Proof.
  intro path.
  apply term_derivation_iff in path as (premises & row & typed).
  change (Some ([j_ty ChiRightKNormalization.pair_domain ChiRightKNormalization.pair_codomain;
    j_side (s_coherent ChiRightKNormalization.pair_domain ChiRightKNormalization.pair_codomain);
    j_sub Gamma [q;p;c;b;a;U;W] ChiRightKNormalization.pair_domain], eqm W U a c) =
    Some (premises, eqm W U a c)) in row.
  inversion row; subst premises.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail typed))) as supplied.
  apply substitution_iff in supplied as (_ & arguments).
  do 5 (apply arguments_ext_iff in arguments as (arguments & ?)).
  repeat split; assumption.
Qed.

Module R := FamilyChiReverseSecondProjection.

Section Reverse.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation U := (gen L 0).
Local Abbreviation j := (gen L 1).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation left_restriction := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation t_R := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Definition left := R.left_composite variance side S X t G.
Local Definition point := R.point_lift variance side S X t G.
Local Definition endpoint := R.point_coordinate variance side S X t G.
Local Definition n := chi_left_restriction_naturality variance side E T a V h A t_R z w.
Local Definition p := R.point_comparison variance side S X t G.
Local Definition r := R.beta_point variance side S X t G.
Local Definition beta := ChiLeftRestrictionCoordinateNaturality.point_equation variance side E T a V h A t_R z w.
Local Definition target_beta :=
  ChiLeftRestrictionCoordinateNaturality.point_equation variance side E T a V h W (gen J 1) (gen J 2) (gen J 3).
Local Definition q := thenm W V T (gen J 1) h.
Local Definition q' := thenm W U T left_restriction j.
Local Definition eta := natural_last_map J [w;z;t_R;A] (gens J) (lifts J [w;z;t_R;A] 4) T
  (ChiLeftRestrictionCoordinateNaturality.coordinate T V h).
Local Definition canonical_eta :=
  post_chi_coordinate A W V T b (gen J 1) h t_R (FamilyChiTriangleCoordinates.reverse_beta variance side S X t G true).
Local Definition route last_edge :=
  three_endpoint_paths A T endpoint (thenm A W T b q) (thenm A W T b q') (thenm A U T left j)
    last_edge (wh A W T b q' q target_beta) (assoc3 A W U T b left_restriction j).
Local Definition normalized :=
  relative_coordinate_change A W U T b j point left_restriction endpoint q beta target_beta n eta canonical_eta
    (family_chi_reverse_left_coordinate variance side S X t G)
    (family_chi_reverse_left_coordinate_postcomposition variance side S X t G).
Definition family_chi_reverse_posted_left_coordinate_type :=
  chi_posted_coordinate_paste_type A U T j left point d endpoint n p r (route canonical_eta).
Definition family_chi_reverse_posted_left_coordinate :=
  chi_posted_coordinate_paste A U T j left point d endpoint n p r beta (route canonical_eta)
    (R.reverse_point_projection variance side S X t G) normalized.

Local Opaque thenm glue postc cone_beta assoc3 wh.
Theorem family_chi_reverse_posted_left_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_posted_left_coordinate family_chi_reverse_posted_left_coordinate_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (R.family_chi_reverse_projections_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (second & last).
  destruct (family_chi_reverse_left_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (whole & postcomparison).
  unfold R.family_chi_reverse_second_projection in second.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A U _ _ _ _ _ _ _ second)
    as (_ & _ & _ & _ & _ & _ & computed).
  destruct (pair_edges Sigma Gamma A U left point d n p computed)
    as (left_type & point_type & d_type & n_type & p_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry whole)) as whole_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ whole_formed) as (_ & left_route & _ & _).
  destruct (pair_edges Sigma Gamma A T _ _ _ _ _ left_route)
    as (_ & _ & endpoint_type & _ & beta_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last)) as last_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ last_formed) as (_ & edge & _ & _).
  destruct (pair_edges Sigma Gamma A T _ _ _ _ _ edge)
    as (_ & _ & _ & _ & r_type).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as base_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X (part_of G 1) registry E_type X_type base_type)
    as (T_type & _).
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (U_type & j_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_type)) as left_formed.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] U) left_formed) as (_ & _ & carriers).
  pose proof (relative_coordinate_change_typed A W U T b j point left_restriction endpoint q beta target_beta
    n eta canonical_eta _ _ Sigma Gamma registry (Forall_inv carriers) T_type whole postcomparison) as normalized_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized_type)) as normalized_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ normalized_formed) as (_ & _ & route_type & _).
  exact (chi_posted_coordinate_paste_typed A U T j left point d endpoint n p r beta (route canonical_eta) _ _
    Sigma Gamma registry (Forall_inv carriers) U_type T_type j_type left_type point_type d_type endpoint_type
    n_type p_type r_type beta_type route_type last normalized_type).
Qed.
End Reverse.
