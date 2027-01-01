From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ContractionReflexivity.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require EqualityTelescopeFormation.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Derived Require ChiForwardCoordinateReturn.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Derived Require ChiPostMapPasting.
From CaTTExp.Derived Require ChiPostMapTriple.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Derived Require ChiLeftCoordinates.
From CaTTExp.Derived Require FamilyChiLeftRestriction.
From CaTTExp.Derived Require FamilyChiReverseSecondProjection.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require FamilyChiRestrictionCones.
From CaTTExp.Derived Require FamilyChiReverseImageRoutes.
From CaTTExp.Derived Require ChiLeftRestrictionCoordinates.
From CaTTExp.Derived Require FamilyChiReverseLeftPosting.
From CaTTExp.Derived Require FamilyChiRestrictionSquareProjection.
From CaTTExp.Derived Require FamilyChiTriangleArrows.

Module ChiReverseLeftWhiskeredReturn.
(* Reassociate the normalized reverse left return as a whiskered forward return. *)
Import Judgments.
Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation PullbackConeComparison ResultTypeFormation CylinderEvaluationPostcomposition Presupposition PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ChiForwardCoordinateReturn ChiLeftInverse ChiPostMapPasting ChiPostMapTriple.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (A W B L T b f d r j s z beta point tail : tm).
Local Definition first := thenm W B L f d.
Local Definition m := thenm A W B b f.
Local Definition raw := thenm A B L m d.
Local Definition corner := thenm A W L b first.
Local Definition left := thenm A W L b r.
Local Definition at_j x := thenm A L T x j.
Local Definition post x y p := PullbackEndpointProjectionPasting.post_path A L T j x y p.
Local Definition coord := thenm B L T d j.
Local Definition start := thenm A B T m coord.
Local Definition near := thenm A W T b (thenm W L T r j).
Local Definition goal := thenm A W T b s.
Local Definition first_edge := post raw corner (assoc3 A W B L b f d).
Local Definition middle_edge := post corner left (wh A W L b first r beta).
Local Definition last_edge :=
  chain_three_maps A T (at_j left) near goal z (assoc3 A W L T b r j)
    (wh A W T b (thenm W L T r j) s point) tail.
Definition chi_reverse_left_whiskered_expanded :=
  chain A T start (at_j raw) z
    (reverse_map_equality A T (at_j raw) start (assoc3 A B L T m d j))
    (chain_three_maps A T (at_j raw) (at_j corner) (at_j left) z first_edge middle_edge last_edge).
Definition chi_reverse_left_whiskered_route :=
  chain_three_maps A T start (thenm A W T b (thenm W B T f coord)) goal z
    (assoc3 A W B T b f coord)
    (wh A W T b (thenm W B T f coord) s (chi_left_forward_coordinate_return W B L T f d j s r beta point)) tail.
Definition chi_reverse_left_whiskered_return_type :=
  eqq A T start z chi_reverse_left_whiskered_expanded chi_reverse_left_whiskered_route.
End Return.

Local Definition parameters :=
  [star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 1) (v 3); mapT (v 3) (v 4);
   mapT (v 1) (v 4); mapT (v 0) (v 4);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)) (v 8);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 8) (v 9)) (v 10);
   eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 5) (v 10)) (v 11)].
Local Definition template :=
  lower_ty 15 (chi_reverse_left_whiskered_return_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 100). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 85 _ _ context_formed). vm_compute. reflexivity. Qed.
Definition chi_reverse_left_whiskered_return A W B L T b f d r j s z beta point tail :=
  coh (tel_ctx parameters) template [tail;point;beta;z;s;j;r;d;f;b;T;L;B;W;A].

Theorem chi_reverse_left_whiskered_return_typed Sigma Gamma A W B L T b f d r j s z beta point tail :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W B)) ->
  derivable Sigma (j_tm Gamma d (mapT B L)) -> derivable Sigma (j_tm Gamma r (mapT W L)) ->
  derivable Sigma (j_tm Gamma j (mapT L T)) -> derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma beta (eqm W L (thenm W B L f d) r)) ->
  derivable Sigma (j_tm Gamma point (eqm W T (thenm W L T r j) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_left_whiskered_return A W B L T b f d r j s z beta point tail)
    (chi_reverse_left_whiskered_return_type A W B L T b f d r j s z beta point tail)).
Proof.
  intros A_type W_type B_type L_type T_type b_type f_type d_type r_type j_type s_type z_type beta_type point_type tail_type.
  set (args := [tail;point;beta;z;s;j;r;d;f;b;T;L;B;W;A]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.

Local Definition split_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition split_type W T a b c d p q r :=
  eqq W T a d (chain_three_maps W T a b c d p q r) (chain W T a b d p (chain W T b c d q r)).
Local Definition split_template :=
  lower_ty 9 (split_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Local Lemma split_coherent : side_holds (s_coherent (tel_ctx split_parameters) split_template).
Proof. apply (coherent_b_sound 65). vm_compute. reflexivity. Qed.
Local Lemma split_context : derivable [] (j_ctx (tel_ctx split_parameters)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma split_formed : derivable [] (j_ty (tel_ctx split_parameters) split_template).
Proof. apply (run_sound [] 60 _ _ split_context). vm_compute. reflexivity. Qed.

Local Definition split_first W T a b c d p q r :=
  coh (tel_ctx split_parameters) split_template [r;q;p;d;c;b;a;T;W].
Local Lemma split_first_typed Sigma Gamma W T a b c d p q r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma (chain_three_maps W T a b c d p q r) (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma (split_first W T a b c d p q r) (split_type W T a b c d p q r)).
Proof.
  intros W_type T_type path.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T a b c d p q r path)
    as (a_type & b_type & c_type & d_type & p_type & q_type & r_type).
  set (args := [r;q;p;d;c;b;a;T;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx split_parameters) split_template args) (split_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ split_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact split_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Normalize.
Context (A W L T b f d r j s z beta point tail composite back returned : tm).
Local Abbreviation m := (thenm A W A b f).
Local Abbreviation start := (start A W A L T b f d j).
Local Abbreviation raw := (raw A W A L b f d).
Local Abbreviation at_j := (at_j A L T j).
Local Abbreviation old := (chi_left_forward_coordinate_return A A L T m d j z d composite back).
Local Definition unassociate := reverse_map_equality A T (at_j raw) start (assoc3 A A L T m d j).
Local Definition posted := post A L T j raw d composite.
Local Definition simple := chain A T (at_j raw) (at_j d) z posted back.
Local Definition expanded :=
  chain_three_maps A T (at_j raw) (at_j (corner A W A L b f d)) (at_j (left A W L b r)) z
    (first_edge A W A L T b f d j) (middle_edge A W A L T b f d r j beta)
    (last_edge A W L T b r j s z point tail).
Local Definition grouped := chain A T start (at_j raw) z unassociate simple.
Local Definition normalized := chi_reverse_left_whiskered_expanded A W A L T b f d r j s z beta point tail.
Local Definition target := chi_reverse_left_whiskered_route A W A L T b f d r j s z beta point tail.
Local Definition trim :=
  chi_map_paste_congruence A T start (at_j raw) z unassociate unassociate simple expanded
    (reflT (eqm A T start (at_j raw)) unassociate) returned.
Definition chi_reverse_left_whiskered_normalization :=
  PullbackConeComparison.square_chain A T start z old normalized target
    (PullbackConeComparison.square_chain A T start z old grouped normalized
      (split_first A T start (at_j raw) (at_j d) z unassociate posted back) trim)
    (chi_reverse_left_whiskered_return A W A L T b f d r j s z beta point tail).
Definition chi_reverse_left_whiskered_normalization_type := eqq A T start z old target.

Local Opaque thenm wh glue assoc3 postc.
Theorem chi_reverse_left_whiskered_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W A)) ->
  derivable Sigma (j_tm Gamma d (mapT A L)) -> derivable Sigma (j_tm Gamma r (mapT W L)) ->
  derivable Sigma (j_tm Gamma j (mapT L T)) -> derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma beta (eqm W L (thenm W A L f d) r)) ->
  derivable Sigma (j_tm Gamma point (eqm W T (thenm W L T r j) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma old (eqm A T start z)) ->
  derivable Sigma (j_tm Gamma returned (eqq A T (at_j raw) z simple expanded)) ->
  derivable Sigma (j_tm Gamma chi_reverse_left_whiskered_normalization chi_reverse_left_whiskered_normalization_type).
Proof.
  intros registry A_type W_type L_type T_type b_type f_type d_type r_type j_type s_type z_type
    beta_type point_type tail_type old_type returned_type.
  pose proof (chi_reverse_left_whiskered_return_typed Sigma Gamma A W A L T b f d r j s z beta point tail
    A_type W_type A_type L_type T_type b_type f_type d_type r_type j_type s_type z_type beta_type point_type tail_type)
    as whiskered.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T start (at_j raw) (at_j d) z unassociate posted back old_type)
    as (start_type & raw_type & _ & _ & unassociate_type & _ & _).
  pose proof (split_first_typed Sigma Gamma A T start (at_j raw) (at_j d) z unassociate posted back A_type T_type old_type)
    as rebracket.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned_type)) as returned_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ returned_formed) as (_ & simple_type & expanded_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry unassociate_type)) as assoc_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm A T start (at_j raw)) unassociate unassociate
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ assoc_formed unassociate_type unassociate_type)) as same.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma A T start (at_j raw) z unassociate unassociate simple expanded
    _ _ A_type T_type start_type raw_type z_type unassociate_type unassociate_type simple_type expanded_type same returned_type)
    as trim_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry trim_type)) as trim_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ trim_formed) as (_ & grouped_type & normalized_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry whiskered)) as whiskered_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ whiskered_formed) as (_ & _ & target_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T start z old normalized target _ _
    A_type T_type start_type z_type old_type normalized_type target_type
    (PullbackConeComparison.square_chain_typed Sigma Gamma A T start z old grouped normalized _ _
      A_type T_type start_type z_type old_type grouped_type normalized_type rebracket trim_type) whiskered).
Qed.
End Normalize.
End ChiReverseLeftWhiskeredReturn.

Module ChiReverseForwardWhisker.
(* Whisker the forward coordinate triangle along the reverse map. *)
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition RunSound SubstitutionJudgment TermFormation.
Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (A W B T b f c d s z coord right left tail : tm).
Local Definition m := thenm A W B b f.
Local Definition on_a u := thenm A B T m u.
Local Definition on_w u := thenm W B T f u.
Local Definition pre u := thenm A W T b u.
Definition tail_left :=
  chain_three_maps A T (on_a d) (pre (on_w d)) (pre s) z
    (assoc3 A W B T b f d) (wh A W T b (on_w d) s left) tail.
Definition chi_reverse_forward_whisker_source := chain A T (on_a c) (on_a d) z (wh A B T m c d coord) tail_left.
Definition chi_reverse_forward_whisker_target :=
  chain_three_maps A T (on_a c) (pre (on_w c)) (pre s) z
    (assoc3 A W B T b f c) (wh A W T b (on_w c) s right) tail.
Definition chi_reverse_forward_whisker_type := eqq A T (on_a c) z
  chi_reverse_forward_whisker_source chi_reverse_forward_whisker_target.
End Return.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3);
   mapT (v 1) (v 3); mapT (v 0) (v 3); eqm (v 2) (v 3) (v 6) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 8);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 7)) (v 8);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 8)) (v 9);
   eqq (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 8) (v 11)
     (chain (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (thenm (v 1) (v 2) (v 3) (v 5) (v 7)) (v 8)
       (wh (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 10)) (v 12))].
Local Definition template := lower_ty 15 (chi_reverse_forward_whisker_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 95). vm_compute. reflexivity. Qed.


Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 85 _ _ context_formed). vm_compute. reflexivity. Qed.

Definition chi_reverse_forward_whisker A W B T b f c d s z coord right left tail agreement :=
  coh (tel_ctx parameters) template [agreement;tail;left;right;coord;z;s;d;c;f;b;T;B;W;A].

Theorem chi_reverse_forward_whisker_typed Sigma Gamma A W B T b f c d s z coord right left tail agreement :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT B T)) -> derivable Sigma (j_tm Gamma d (mapT B T)) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma coord (eqm B T c d)) ->
  derivable Sigma (j_tm Gamma right (eqm W T (thenm W B T f c) s)) ->
  derivable Sigma (j_tm Gamma left (eqm W T (thenm W B T f d) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma agreement (eqq W T (thenm W B T f c) s right
    (chain W T (thenm W B T f c) (thenm W B T f d) s (wh W B T f c d coord) left))) ->
  derivable Sigma (j_tm Gamma (chi_reverse_forward_whisker A W B T b f c d s z coord right left tail agreement)
    (chi_reverse_forward_whisker_type A W B T b f c d s z coord right left tail)).
Proof.
  intros A_type W_type B_type T_type b_type f_type c_type d_type s_type z_type coord_type right_type left_type tail_type agreement_type.
  set (args := [agreement;tail;left;right;coord;z;s;d;c;f;b;T;B;W;A]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.
End ChiReverseForwardWhisker.

Module FamilyChiReverseLeftWhiskeredReturn.
(* Match the reverse composite's left return with the forward left return whiskered by the reverse map. *)
Import Judgments.
Import ContractionReflexivityTyping FibrationCommaFormation FibrationPremiseTyping Presupposition ResidualFormation ResultTypeFormation.
Import ChiLeftCoordinates FamilyChiLeftRestriction FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping.
Import FamilyChiRestrictionCones FamilyChiReverseImageRoutes ChiLeftRestrictionCoordinates FamilyChiReverseLeftPosting.
Import ChiReverseLeftWhiskeredReturn FamilyChiRestrictionCone FamilyChiRestrictionReverse FamilyChiReverseImageInverse FamilyChiReverseLeftCoordinate FamilyChiReversePostedLeftCoordinate.
Import ListNotations.
Module Inverse := FamilyChiReverseImageInverse.
Module Left := FamilyChiReversePostedLeftCoordinate.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation a := (part_of G 2).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation L0 := (gen L 0).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation j := (gen L 1).
Local Abbreviation s := (FamilyChiLeftRestriction.f_old variance side S X t G).
Local Abbreviation z := (Left.endpoint variance side S X t G).
Local Abbreviation beta := (family_chi_restriction_second_projection variance side S X t G).
Local Abbreviation back := (Inverse.coordinate_back variance side S X t G).
Local Abbreviation composite := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation point := (Left.target_beta variance side S X t G).
Local Abbreviation tail := (Left.canonical_eta variance side S X t G).

Definition family_chi_reverse_left_whiskered_return :=
  chi_reverse_left_whiskered_normalization A W L0 T b f d r j s z beta point tail composite back
    (family_chi_reverse_full_left_coordinate variance side S X t G).
Definition family_chi_reverse_left_whiskered_return_type :=
  chi_reverse_left_whiskered_normalization_type A W L0 T b f d r j s z beta point tail composite back.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_left_whiskered_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_whiskered_return family_chi_reverse_left_whiskered_return_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_full_left_coordinate_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as full.
  destruct (family_chi_reverse_left_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & postcomp).
  destruct (family_chi_reverse_image_endpoints_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & returned).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as returned_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ returned_formed) as (_ & _ & pair & _).
  destruct (Left.pair_edges Sigma Gamma A T _ _ _ _ _ pair) as (_ & _ & z_type & _ & old_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry postcomp)) as postcomp_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ postcomp_formed) as (map_path & _ & tail_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ map_path) as (map_formed & _ & _ & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & A_args).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (f_type & _ & beta_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (left_maps & _ & r_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] L0) left_maps) as (_ & L_type & W_args).
  destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as [_ d_type _ _ _ _].
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & b_type).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & j_type & _ & _).
  destruct (left_lift_coordinate_pair_typed variance side E T a Sigma Gamma W s
    (FamilyChiLeftRestriction.z variance side S X t G) (FamilyChiLeftRestriction.w_old variance side S X t G)
    registry T_type E_type a_type r_type) as (point_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry point_type)) as point_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ point_formed) as (_ & _ & s_type & _).
  exact (chi_reverse_left_whiskered_normalization_typed A W L0 T b f d r j s z beta point tail composite back _
    Sigma Gamma registry (Forall_inv A_args) (Forall_inv W_args) L_type T_type b_type f_type d_type r_type j_type
    s_type z_type beta_type point_type tail_type old_type full).
Qed.
End Return.
End FamilyChiReverseLeftWhiskeredReturn.

Module FamilyChiReverseForwardWhisker.
(* Apply the forward coordinate triangle inside the reverse image comparison. *)
Import Judgments.
Import ContractionReflexivityTyping ResidualFormation ResultTypeFormation.
Import FamilyChiRestrictionSquareProjection FamilyChiTriangleCoordinates.
Import FamilyChiRestrictionCones FamilyChiReverseImageRoutes ChiLeftRestrictionCoordinates FamilyChiReverseLeftPosting FamilyChiTriangleArrows.
Import ChiReverseForwardWhisker FamilyChiRestrictionReverse FamilyChiReverseImageInverse FamilyChiReverseLeftCoordinate FamilyChiReversePostedLeftCoordinate FamilyChiTriangleArrow.
Import ListNotations.
Module Inverse := FamilyChiReverseImageInverse.
Module Left := FamilyChiReversePostedLeftCoordinate.
Module Forward := FamilyChiRestrictionSquareProjection.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation c := (Inverse.right_coordinate variance side S X t G).
Local Abbreviation d := (Inverse.left_coordinate variance side S X t G).
Local Abbreviation s := (Forward.endpoint variance side S X t G).
Local Abbreviation z := (Left.endpoint variance side S X t G).
Local Abbreviation coord := (family_chi_coordinate_comparison variance side S X t G).
Local Abbreviation right := (Forward.return_right variance side S X t G).
Local Abbreviation left := (Forward.family_chi_left_forward_coordinate_return variance side S X t G).
Local Abbreviation tail := (Left.canonical_eta variance side S X t G).

Definition family_chi_reverse_forward_whisker :=
  chi_reverse_forward_whisker A W A T b f c d s z coord right left tail
    (family_chi_first_coordinate_return variance side S X t G).
Definition family_chi_reverse_forward_whisker_type :=
  chi_reverse_forward_whisker_type A W A T b f c d s z coord right left tail.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_forward_whisker_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_forward_whisker family_chi_reverse_forward_whisker_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_first_coordinate_return_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as boundary.
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coord_type & b_type).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & _).
  destruct (family_chi_reverse_left_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & postcomp).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry postcomp)) as tail_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_formed) as (tail_path & _ & tail_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_path) as (map_formed & _ & z_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry boundary)) as boundary_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ boundary_formed) as (path & right_type & pair & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path) as (_ & _ & s_type & _).
  destruct (Left.pair_edges Sigma Gamma W T _ _ _ _ _ pair) as (_ & _ & _ & _ & left_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coord_type)) as coord_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ coord_formed) as (_ & c_type & d_type & _).
  exact (chi_reverse_forward_whisker_typed Sigma Gamma A W A T b f c d s z coord right left tail _
    A_type W_type A_type T_type b_type f_type c_type d_type s_type z_type coord_type right_type left_type tail_type boundary).
Qed.
End Return.
End FamilyChiReverseForwardWhisker.
