From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require ContractionReflexivity.
From CaTTExp.Facts Require EqualityTelescopeFormation.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require SphereBridgeTyping.
From CaTTExp.Derived Require ChiPostMapPasting.
From CaTTExp.Derived Require ChiLeftInverse.
From Stdlib Require Lia.
From CaTTExp.Facts Require EndpointPathNormalForms.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Derived Require ChiCoordinateRouteCongruence.
From CaTTExp.Derived Require ChiRightCoordinatePostcomposition.
From CaTTExp.Derived Require ChiLeftCoordinates.
From CaTTExp.Derived Require ChiLeftRestrictionNaturality.
From CaTTExp.Derived Require ChiPostMapTriple.
From CaTTExp.Derived Require ChiRightKNormalization.
From CaTTExp.Derived Require FamilyChiReverseSecondProjection.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require LastMapNaturality.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Derived Require ChiLeftRestrictionCoordinates.

Module ChiReverseCoordinatePaste.
Import Judgments.
Import CoherenceSound CylinderEvaluationPostcomposition ContractionReflexivityTyping Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Local Definition parameters :=
  [star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 2) (v 5);
   eqq (v 0) (v 1) (v 3) (v 5) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) (v 8)) (v 9);
   eqq (v 0) (v 1) (v 2) (v 5) (chain (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 9)) (v 10)].
Definition reverse_coordinate_paste_type W T a b c d p q r s :=
  eqq W T a d (chain W T a c d (chain W T a b c p q) r) s.
Local Definition template :=
  lower_ty 13 (reverse_coordinate_paste_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 10)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.

Definition reverse_coordinate_paste W T a b c d p q r s endpoint last whole :=
  coh (tel_ctx parameters) template [whole;last;endpoint;s;r;q;p;d;c;b;a;T;W].

Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof.
  apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity.
Qed.

Theorem reverse_coordinate_paste_typed Sigma Gamma W T a b c d p q r s endpoint last whole :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c d)) -> derivable Sigma (j_tm Gamma s (eqm W T b d)) ->
  derivable Sigma (j_tm Gamma endpoint (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma last (eqq W T b d (chain W T b c d q r) s)) ->
  derivable Sigma (j_tm Gamma whole (eqq W T a d (chain W T a b d p s) endpoint)) ->
  derivable Sigma (j_tm Gamma (reverse_coordinate_paste W T a b c d p q r s endpoint last whole)
    (reverse_coordinate_paste_type W T a b c d p q r endpoint)).
Proof.
  intros W_type T_type a_type b_type c_type d_type p_type q_type r_type s_type endpoint_type last_type whole_type.
  set (args := [whole;last;endpoint;s;r;q;p;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
End ChiReverseCoordinatePaste.

Module ChiPostedCoordinatePaste.
(* Compose two coordinate comparison faces after postcomposing their common map. *)
Import Judgments.
Import ContractionReflexivity ContractionReflexivityTyping CylinderEvaluationPostcomposition EqualityTelescopeFormation ProductProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting ResultTypeFormation SphereBridgeTyping.
Import ChiPostMapPasting.
Import ChiReverseCoordinatePaste.
Import ListNotations.

Section Paste.
Context (W L T t a b c d n p r s endpoint last whole : tm).
Local Abbreviation chain := cylinder_endpoint_chain.
Local Definition at_t x := thenm W L T x t.
Local Definition post x y e := PullbackEndpointProjectionPasting.post_path W L T t x y e.
Local Definition normal := chain W T (at_t a) (at_t b) (at_t c) (post a b n) (post b c p).
Local Definition posted := post a c (chain W L a b c n p).
Local Definition source := chain W T (at_t a) (at_t c) d posted r.
Local Definition middle := chain W T (at_t a) (at_t c) d normal r.

Definition chi_posted_coordinate_paste_type :=
  eqq W T (at_t a) d source endpoint.
Definition chi_posted_coordinate_paste :=
  PullbackConeComparison.square_chain W T (at_t a) d source middle endpoint
    (chi_map_paste_congruence W T (at_t a) (at_t c) d posted normal r r
      (chi_post_map_paste true W L T t a b c n p) (reflT (eqm W T (at_t c) d) r))
    (reverse_coordinate_paste W T (at_t a) (at_t b) (at_t c) d (post a b n) (post b c p) r s endpoint last whole).

Theorem chi_posted_coordinate_paste_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma L star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma t (mapT L T)) ->
  derivable Sigma (j_tm Gamma a (mapT W L)) -> derivable Sigma (j_tm Gamma b (mapT W L)) ->
  derivable Sigma (j_tm Gamma c (mapT W L)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma n (eqm W L a b)) -> derivable Sigma (j_tm Gamma p (eqm W L b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T (at_t c) d)) -> derivable Sigma (j_tm Gamma s (eqm W T (at_t b) d)) ->
  derivable Sigma (j_tm Gamma endpoint (eqm W T (at_t a) d)) ->
  derivable Sigma (j_tm Gamma last (eqq W T (at_t b) d (chain W T (at_t b) (at_t c) d (post b c p) r) s)) ->
  derivable Sigma (j_tm Gamma whole (eqq W T (at_t a) d (chain W T (at_t a) (at_t b) d (post a b n) s) endpoint)) ->
  derivable Sigma (j_tm Gamma chi_posted_coordinate_paste chi_posted_coordinate_paste_type).
Proof.
  intros registry W_type L_type T_type t_type a_type b_type c_type d_type n_type p_type r_type s_type
    endpoint_type last_type whole_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W L T x t W_type L_type T_type typed t_type) as image.
  pose proof (image a a_type) as image_a.
  pose proof (image b b_type) as image_b.
  pose proof (image c c_type) as image_c.
  pose proof (sphere_post_equation_typed Sigma Gamma W L T a b n t
    registry W_type L_type T_type a_type b_type n_type t_type) as posted_n.
  pose proof (sphere_post_equation_typed Sigma Gamma W L T b c p t
    registry W_type L_type T_type b_type c_type p_type t_type) as posted_p.
  pose proof (reverse_coordinate_paste_typed Sigma Gamma W T (at_t a) (at_t b) (at_t c) d
    (post a b n) (post b c p) r s endpoint last whole W_type T_type image_a image_b image_c d_type
    posted_n posted_p r_type s_type endpoint_type last_type whole_type) as trim.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W L T t a b c n p
    W_type L_type T_type t_type a_type b_type c_type n_type p_type) as distribute.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distribute)) as distribute_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ distribute_formed) as (_ & posted_type & normal_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as r_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm W T (at_t c) d) r r
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ r_formed r_type r_type)) as same.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (at_t a) (at_t c) d posted normal r r _ _
    W_type T_type image_a image_c d_type posted_type normal_type r_type r_type distribute same) as align.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry align)) as align_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ align_formed) as (_ & source_type & middle_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T (at_t a) d source middle endpoint _ _
    W_type T_type image_a d_type source_type middle_type endpoint_type align trim).
Qed.
End Paste.
End ChiPostedCoordinatePaste.

Module ChiCoordinatePrefixPaste.
(* Attach two map-path edges to a checked return of the final edge. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition RunSound SubstitutionJudgment TermFormation.
Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Definition parameters :=
  [star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 4) (v 6);
   eqq (v 0) (v 1) (v 4) (v 6) (chain (v 0) (v 1) (v 4) (v 5) (v 6) (v 9) (v 10)) (v 11)].

Definition chi_coordinate_prefix_paste_type W T a b c d e p q r s final :=
  eqq W T a e (chain W T a d e (chain_three_maps W T a b c d p q r) s)
    (chain_three_maps W T a b c e p q final).
Local Definition template :=
  lower_ty 13 (chi_coordinate_prefix_paste_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 85). vm_compute. reflexivity. Qed.

Definition chi_coordinate_prefix_paste W T a b c d e p q r s final agreement :=
  coh (tel_ctx parameters) template [agreement;final;s;r;q;p;e;d;c;b;a;T;W].

Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 65 _ _ context_formed). vm_compute. reflexivity. Qed.

Theorem chi_coordinate_prefix_paste_typed Sigma Gamma W T a b c d e p q r s final agreement :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c d)) -> derivable Sigma (j_tm Gamma s (eqm W T d e)) ->
  derivable Sigma (j_tm Gamma final (eqm W T c e)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T c e (chain W T c d e r s) final)) ->
  derivable Sigma (j_tm Gamma (chi_coordinate_prefix_paste W T a b c d e p q r s final agreement)
    (chi_coordinate_prefix_paste_type W T a b c d e p q r s final)).
Proof.
  intros W_type T_type a_type b_type c_type d_type e_type p_type q_type r_type s_type final_type agreement_type.
  set (args := [agreement;final;s;r;q;p;e;d;c;b;a;T;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
End ChiCoordinatePrefixPaste.

Module FamilyChiReversePostedLeftCoordinate.
(* The final two edges of the reverse left-projection path agree after projection. *)
Import Lia.
Import Judgments.
Import ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms FibrationCommaFormation FibrationPremiseTyping JudgmentPresentations ProductProjectionTyping ResultTypeFormation PullbackConeComparison PullbackEndpointProjectionPasting EqualityTelescopeFormation ContractionReflexivity SphereBridgeTyping SubstitutionJudgment TermFormation ResidualFormation.
Import ChiPostMapPasting ChiLeftInverse ChiCoordinateRouteCongruence ChiRightCoordinatePostcomposition ChiLeftCoordinates ChiLeftRestrictionNaturality ChiPostMapTriple ChiRightKNormalization FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping LastMapNaturality.
Import FamilyChiRestrictionCones ChiLeftRestrictionCoordinates.
Import ChiCoordinatePrefixPaste FamilyChiRestrictionCone ChiLeftRestrictionCoordinateNaturality ChiPostedCoordinatePaste FamilyChiReverseLeftCoordinate.
Import ListNotations.

Lemma pair_edges Sigma Gamma W U a b c p q :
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
Local Definition before := thenm A A U (R.family_chi_reverse_then_forward variance side S X t G) d.
Local Definition corner := thenm A W U b (thenm W A U f d).
Local Definition first_edge := assoc3 A W A U b f d.
Local Definition second_edge :=
  wh A W U b (thenm W A U f d) left_restriction
    (family_chi_restriction_second_projection variance side S X t G).
Local Definition last_edge := cylinder_endpoint_chain A U left point d n p.
Local Definition left_projection := R.family_chi_reverse_second_projection variance side S X t G.
Local Definition projected x := thenm A U T x j.
Local Definition post x y e := PullbackEndpointProjectionPasting.post_path A U T j x y e.
Local Definition original_route := cylinder_endpoint_chain A T (projected before) (projected d) endpoint
  (post before d left_projection) r.
Local Definition distributed :=
  chi_post_map_triple_path false A U T j before corner left d first_edge second_edge last_edge.
Local Definition grouped := cylinder_endpoint_chain A T (projected before) (projected d) endpoint distributed r.
Local Definition complete_route :=
  chain_three_maps A T (projected before) (projected corner) (projected left) endpoint
    (post before corner first_edge) (post corner left second_edge) (route canonical_eta).
Definition family_chi_reverse_full_left_coordinate_type :=
  eqq A T (projected before) endpoint original_route complete_route.
Definition family_chi_reverse_full_left_coordinate :=
  PullbackConeComparison.square_chain A T (projected before) endpoint original_route grouped complete_route
    (chi_map_paste_congruence A T (projected before) (projected d) endpoint
      (post before d left_projection) distributed r r
      (chi_post_map_triple true false A U T j before corner left d first_edge second_edge last_edge)
      (reflT (eqm A T (projected d) endpoint) r))
    (chi_coordinate_prefix_paste A T (projected before) (projected corner) (projected left) (projected d) endpoint
      (post before corner first_edge) (post corner left second_edge) (post left d last_edge) r (route canonical_eta)
      family_chi_reverse_posted_left_coordinate).

Theorem family_chi_reverse_full_left_coordinate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_full_left_coordinate family_chi_reverse_full_left_coordinate_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_posted_left_coordinate_typed Sigma Gamma registry X_type S_type t_type family) as returned.
  pose proof (R.family_chi_reverse_second_projection_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as projected_typed.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A U before corner left d first_edge second_edge last_edge projected_typed)
    as (before_type & corner_type & left_type & d_type & first_type & second_type & last_type).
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
  pose proof (Forall_inv carriers) as A_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma A U T x j A_type U_type T_type typed j_type) as image.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as return_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ return_formed) as (_ & return_path & route_type & _).
  destruct (pair_edges Sigma Gamma A T _ _ _ _ _ return_path) as (_ & _ & endpoint_type & last_post & r_type).
  pose proof (sphere_post_equation_typed Sigma Gamma A U T before corner first_edge j
    registry A_type U_type T_type before_type corner_type first_type j_type) as first_post.
  pose proof (sphere_post_equation_typed Sigma Gamma A U T corner left second_edge j
    registry A_type U_type T_type corner_type left_type second_type j_type) as second_post.
  pose proof (chi_coordinate_prefix_paste_typed Sigma Gamma A T (projected before) (projected corner)
    (projected left) (projected d) endpoint (post before corner first_edge) (post corner left second_edge)
    (post left d last_edge) r (route canonical_eta) family_chi_reverse_posted_left_coordinate A_type T_type
    (image _ before_type) (image _ corner_type) (image _ left_type) (image _ d_type) endpoint_type
    first_post second_post last_post r_type route_type returned) as prefixed.
  pose proof (chi_post_map_triple_typed Sigma Gamma true false A U T j before corner left d first_edge second_edge last_edge
    A_type U_type T_type j_type projected_typed) as distribute.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distribute)) as distribute_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ distribute_formed) as (_ & post_type & distributed_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as r_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm A T (projected d) endpoint) r r
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ r_formed r_type r_type)) as unchanged.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma A T (projected before) (projected d) endpoint
    (post before d left_projection) distributed r r _ _
    A_type T_type (image _ before_type) (image _ d_type) endpoint_type post_type distributed_type r_type r_type
    distribute unchanged) as align.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry align)) as align_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ align_formed) as (_ & original_type & grouped_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefixed)) as prefixed_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ prefixed_formed) as (_ & _ & complete_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (projected before) endpoint
    original_route grouped complete_route _ _ A_type T_type (image _ before_type) endpoint_type
    original_type grouped_type complete_type align prefixed).
Qed.
End Reverse.
End FamilyChiReversePostedLeftCoordinate.
