(* Transport a right unrestriction while varying either of its two maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ConeSubstitution CylinderEvaluationPostcomposition EqualityTelescopeFormation
  FibrationSubstitution FibrationUnaryWhiskering MorphismTelescopeFormation PasteSubstitution Presupposition ProductProjectionTyping PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting RenamingSound ResidualFormation ResultTypeFormation SelfPullSubstitution
  SourceSubstitution SphereBridgeTyping TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionEquation ChiRightCoordinate
  ChiRightCoordinatePathTransport ChiRightKNormalization ChiRightUnrestrictionCongruence ChiRightUnrestrictionOfMap
  ChiRightUnrestrictionOfMapSubstitution EqualityMapCongruence.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma maps_equality_frame_typed Sigma Gamma W P x :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma (mapT W P)) ->
  derivable Sigma (j_tm Gamma x (mapT W P)) ->
  side_holds (s_gap Eq 1 (mapT W P)) ->
  let D := equality_path_frame true 1 (mapT W P) x ++ Gamma in
  derivable Sigma (j_ctx D) /\
  derivable Sigma (j_tm D (v 1) (mapT (wk 2 W) (wk 2 P))) /\
  derivable Sigma (j_tm D (v 0) (eqm (wk 2 W) (wk 2 P) (wk 2 x) (v 1))).
Proof.
  intros registry A_type x_type gap D.
  pose proof (equality_path_contraction Sigma Gamma true 1 (mapT W P) x A_type x_type gap) as contract.
  destruct (equality_telescope_formation Sigma Gamma true 1 (mapT W P) x _ _ registry contract) as (frame & _).
  split; [exact frame|]. split.
  - change (derivable Sigma (j_tm D (v 1) (wk_ty 2 (mapT W P)))).
    apply variable_derivable; [exact frame|reflexivity].
  - replace (wk 2 W) with (wk 1 (wk 1 W)) by now rewrite wk_add.
    replace (wk 2 P) with (wk 1 (wk 1 P)) by now rewrite wk_add.
    replace (wk 2 x) with (wk 1 (wk 1 x)) by now rewrite wk_add.
    change (derivable Sigma (j_tm D (v 0) (wk_ty 1 (eqm (wk 1 W) (wk 1 P) (wk 1 x) (v 0))))).
    apply variable_derivable; [exact frame|reflexivity].
Qed.

Local Lemma move_left_typed Sigma Gamma W V T h x y z coordinate path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma x (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W V)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T (thenm W V T x h) z)) ->
  derivable Sigma (j_tm Gamma path (eqm W V x y)) ->
  derivable Sigma (j_tm Gamma (move_right_coordinate_left W V T h x y z coordinate path)
    (eqm W T (thenm W V T y h) z)).
Proof.
  intros registry W_type V_type T_type h_type x_type y_type z_type coord_type path_type.
  pose proof (thenm_typed Sigma Gamma W V T x h W_type V_type T_type x_type h_type) as x_post.
  pose proof (thenm_typed Sigma Gamma W V T y h W_type V_type T_type y_type h_type) as y_post.
  pose proof (sphere_post_equation_typed Sigma Gamma W V T x y path h registry
    W_type V_type T_type x_type y_type path_type h_type) as posted.
  unfold move_right_coordinate_left.
  eapply ChiRightKNormalization.pair_map_comparison_typed; try eassumption.
  eapply reverse_map_equality_typed; eassumption.
Qed.

Local Lemma move_right_typed Sigma Gamma W R T pi x y z coordinate path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma pi (mapT R T)) ->
  derivable Sigma (j_tm Gamma x (mapT W R)) -> derivable Sigma (j_tm Gamma y (mapT W R)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma coordinate (eqm W T z (thenm W R T x pi))) ->
  derivable Sigma (j_tm Gamma path (eqm W R x y)) ->
  derivable Sigma (j_tm Gamma (move_right_coordinate_right W R T pi x y z coordinate path)
    (eqm W T z (thenm W R T y pi))).
Proof.
  intros registry W_type R_type T_type pi_type x_type y_type z_type coord_type path_type.
  pose proof (thenm_typed Sigma Gamma W R T x pi W_type R_type T_type x_type pi_type) as x_post.
  pose proof (thenm_typed Sigma Gamma W R T y pi W_type R_type T_type y_type pi_type) as y_post.
  pose proof (sphere_post_equation_typed Sigma Gamma W R T x y path pi registry
    W_type R_type T_type x_type y_type path_type pi_type) as posted.
  unfold move_right_coordinate_right.
  eapply ChiRightKNormalization.pair_map_comparison_typed; eassumption.
Qed.

Section Path.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t j coord : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation w := (wk 2).
Local Abbreviation unrestrict := (right_unrestriction_of_map variance side E X p T u u' ell V h W).
Local Abbreviation unrestrict_w :=
  (right_unrestriction_of_map variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h) (w W)).
Local Definition domain (left : bool) := if left then V else U.
Local Definition source (left : bool) := if left then t else j.
Local Definition result (left : bool) x path :=
  if left then unrestrict x j (move_right_coordinate_left W V T h t x (thenm W U T j pi) coord path)
  else unrestrict t x (move_right_coordinate_right W U T pi j x (thenm W V T t h) coord path).
Local Definition var_coordinate (left : bool) :=
  if left then move_right_coordinate_left (w W) (w V) (w T) (w h) (w t) (v 1) (w (thenm W U T j pi)) (w coord) (v 0)
  else move_right_coordinate_right (w W) (w U) (w T) (w pi) (w j) (v 1) (w (thenm W V T t h)) (w coord) (v 0).
Local Definition body (left : bool) :=
  if left then unrestrict_w (v 1) (w j) (var_coordinate true)
  else unrestrict_w (w t) (v 1) (var_coordinate false).
Local Definition motive left := eqm (w W) (w (gen H 0)) (w (unrestrict t j coord)) (body left).

Local Lemma move_left_instance x path : (var_coordinate true)[! [path;x]] =
  move_right_coordinate_left W V T h t x (thenm W U T j pi) coord path.
Proof.
  unfold var_coordinate, move_right_coordinate_left, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite reverse_map_equality_substitution, PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma move_right_instance x path : (var_coordinate false)[! [path;x]] =
  move_right_coordinate_right W U T pi j x (thenm W V T t h) coord path.
Proof.
  unfold var_coordinate, move_right_coordinate_right, cylinder_endpoint_chain, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  rewrite PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma motive_instance left x path :
  (motive left)[^ [path;x]] = eqm W (gen H 0) (unrestrict t j coord) (result left x path).
Proof.
  unfold motive. rewrite subst_eqm, !SourceSubstitution.subst_args_cancel_wk.
  destruct left; unfold body, result; rewrite right_unrestriction_of_map_substitution;
    rewrite ?move_left_instance, ?move_right_instance; now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Definition reflexive_coordinate (left : bool) :=
  if left then move_right_coordinate_left W V T h t t (thenm W U T j pi) coord (reflT (mapT W V) t)
  else move_right_coordinate_right W U T pi j j (thenm W V T t h) coord (reflT (mapT W U) j).
Local Definition unit (left : bool) :=
  if left then move_right_coordinate_unit true W V T h t (thenm W U T j pi) coord
  else move_right_coordinate_unit false W U T pi j (thenm W V T t h) coord.
Local Definition point left :=
  right_unrestriction_of_map_coordinate_congruence variance side E X p T u u' ell V h W t j
    coord (reflexive_coordinate left) (unit left).
Definition right_unrestriction_move_map left x path :=
  con (ordinary_motive (ePt true 1 (mapT W (domain left)) (source left))) (motive left) (point left) [path;x].

Local Lemma weakened_generator i :
  w (gen R i) = gen (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)) i.
Proof.
  rewrite wk_as_sub. cbn [sub tr_tm]. fold sub_sg.
  rewrite rsg_substitution. now rewrite <- !wk_as_sub.
Qed.
Local Lemma weakened_carrier :
  w (gen H 0) =
  gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0.
Proof.
  rewrite wk_as_sub. cbn [sub tr_tm]. fold sub_sg.
  rewrite restricted_chi_right_signature_substitution. now rewrite <- !wk_as_sub.
Qed.

Theorem right_unrestriction_move_map_typed Sigma Gamma left x path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma coord (eqm W T (thenm W V T t h) (thenm W U T j pi))) ->
  derivable Sigma (j_tm Gamma path (eqm W (domain left) (source left) x)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_move_map left x path)
    (eqm W (gen H 0) (unrestrict t j coord) (result left x path))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type
    t_type j_type coord_type path_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (right_coordinate_typed variance side E X p T u u' ell Sigma Gamma signed) as pi_type.
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed variance side E X p T u u' ell
    Sigma Gamma signed) as generated.
  pose proof (ChiRightUnrestrictionOfMap.generated_carrier_typed variance side E X p T u u' ell
    Sigma Gamma generated) as U_type.
  pose proof (right_unrestriction_of_map_typed variance side E X p T u u' ell V h W t j Sigma Gamma coord
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type t_type j_type coord_type)
    as original.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry original))) as (_ & H_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path_type)) as path_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path_formed) as (A_type & source_type & x_type & gap).
  set (F := equality_path_frame true 1 (mapT W (domain left)) (source left)).
  destruct (maps_equality_frame_typed Sigma Gamma W (domain left) (source left) registry A_type source_type gap)
    as (frame & input & input_path).
  fold F in frame, input, input_path.
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma F value A registry frame typed) as weaken.
  change (length F) with 2 in weaken.
  pose proof (weaken _ _ ell_type) as ell_w.
  pose proof (weaken _ _ coord_type) as coord_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, FibrationUnaryWhiskering.whisker_type_substitution in ell_w.
  rewrite ChiRightUnrestrictionCongruence.wk_ty_as_sub, subst_eqm, !subst_thenm in coord_w.
  unfold shift_variables in ell_w, coord_w. rewrite <- !wk_as_sub in ell_w, coord_w.
  rewrite <- (wk_as_sub 2 h), <- (wk_as_sub 2 U), <- (wk_as_sub 2 j), <- (wk_as_sub 2 pi) in coord_w.
  pose proof (weaken _ _ E_type) as E_w.
  pose proof (weaken _ _ X_type) as X_w.
  pose proof (weaken _ _ p_type) as p_w.
  pose proof (weaken _ _ T_type) as T_w.
  pose proof (weaken _ _ u_type) as u_w.
  pose proof (weaken _ _ u'_type) as u'_w.
  pose proof (weaken _ _ V_type) as V_w.
  pose proof (weaken _ _ W_type) as W_w.
  pose proof (weaken _ _ U_type) as U_w.
  pose proof (weaken _ _ h_type) as h_w.
  pose proof (weaken _ _ t_type) as t_w.
  pose proof (weaken _ _ j_type) as j_w.
  pose proof (weaken _ _ pi_type) as pi_w.
  assert (body_type : derivable Sigma (j_tm (F ++ Gamma) (body left) (mapT (w W) (w (gen H 0))))).
  {
    rewrite weakened_carrier. destruct left.
    - unfold body. eapply right_unrestriction_of_map_typed; try eassumption.
      + rewrite <- weakened_generator. exact j_w.
      + unfold var_coordinate, ChiRightUnrestrictionOfMap.original_coordinate. cbn iota.
        rewrite (wk_as_sub 2 (thenm W U T j pi)), subst_thenm, <- !wk_as_sub.
        rewrite <- !weakened_generator.
        eapply move_left_typed; try eassumption.
        eapply thenm_typed; eassumption.
    - unfold body. eapply right_unrestriction_of_map_typed; try eassumption.
      + rewrite <- weakened_generator. exact input.
      + unfold var_coordinate, ChiRightUnrestrictionOfMap.original_coordinate. cbn iota.
        rewrite (wk_as_sub 2 (thenm W V T t h)), subst_thenm, <- !wk_as_sub.
        rewrite <- !weakened_generator.
        eapply move_right_typed; try eassumption.
        eapply thenm_typed; eassumption.
  }
  assert (motive_formed : derivable Sigma (j_ty (F ++ Gamma) (motive left))).
  {
    unfold motive. apply equality_type_formation_at_last_gap; [|exact (weaken _ _ original)|exact body_type].
    apply maps_formation_iff. split; [exact frame|]. split; [exact (weaken _ _ H_type)|].
    constructor; [exact (weaken _ _ W_type)|constructor].
  }
  assert (point_typed : derivable Sigma (j_tm Gamma (point left)
    ((motive left)[^ equality_path_point 1 (mapT W (domain left)) (source left)]))).
  {
    unfold equality_path_point. rewrite motive_instance.
    destruct left; unfold point, result; eapply right_unrestriction_of_map_coordinate_congruence_typed;
      try eassumption; unfold unit; eapply move_right_coordinate_unit_typed; try eassumption;
      eapply thenm_typed; eassumption.
  }
  rewrite <- motive_instance. unfold right_unrestriction_move_map.
  apply equality_path_eliminate_typed; try assumption.
  unfold motive. discriminate.
Qed.

End Path.

Section Both.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t j coord : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation unrestrict := (right_unrestriction_of_map variance side E X p T u u' ell V h W).
Context (t' j' l r coord' comparison : tm).
Local Abbreviation start := (unrestrict t j coord).
Local Abbreviation moved_left :=
  (move_right_coordinate_left W V T h t t' (thenm W U T j pi) coord l).
Local Abbreviation moved :=
  (move_right_coordinate_right W U T pi j j' (thenm W V T t' h) moved_left r).
Local Abbreviation intermediate := (unrestrict t' j moved_left).
Local Abbreviation transported := (unrestrict t' j' moved).
Local Abbreviation finish := (unrestrict t' j' coord').
Local Abbreviation chain := cylinder_endpoint_chain.

Definition right_unrestriction_path_congruence :=
  chain W (gen H 0) start transported finish
    (chain W (gen H 0) start intermediate transported
      (right_unrestriction_move_map variance side E X p T u u' ell V h W t j coord true t' l)
      (right_unrestriction_move_map variance side E X p T u u' ell V h W t' j moved_left false j' r))
    (right_unrestriction_of_map_coordinate_congruence variance side E X p T u u' ell V h W t' j'
      moved coord' comparison).

Theorem right_unrestriction_path_congruence_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma coord (eqm W T (thenm W V T t h) (thenm W U T j pi))) ->
  derivable Sigma (j_tm Gamma l (eqm W V t t')) ->
  derivable Sigma (j_tm Gamma r (eqm W U j j')) ->
  derivable Sigma (j_tm Gamma comparison (eqq W T (thenm W V T t' h) (thenm W U T j' pi) moved coord')) ->
  derivable Sigma (j_tm Gamma right_unrestriction_path_congruence (eqm W (gen H 0) start finish)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type
    t_type j_type coord_type l_type r_type comparison_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signed & _).
  pose proof (right_coordinate_typed variance side E X p T u u' ell Sigma Gamma signed) as pi_type.
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed variance side E X p T u u' ell
    Sigma Gamma signed) as generated.
  pose proof (ChiRightUnrestrictionOfMap.generated_carrier_typed variance side E X p T u u' ell
    Sigma Gamma generated) as U_type.
  pose proof (right_unrestriction_move_map_typed variance side E X p T u u' ell V h W t j coord Sigma Gamma true t' l
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type t_type j_type coord_type l_type)
    as left_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry l_type)) as l_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as r_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ l_formed) as (_ & _ & t'_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ r_formed) as (_ & _ & j'_type & _).
  pose proof (thenm_typed Sigma Gamma W U T j pi W_type U_type T_type j_type pi_type) as j_post.
  pose proof (move_left_typed Sigma Gamma W V T h t t' (thenm W U T j pi) coord l
    registry W_type V_type T_type h_type t_type t'_type j_post coord_type l_type) as moved_left_type.
  pose proof (right_unrestriction_move_map_typed variance side E X p T u u' ell V h W t' j moved_left
    Sigma Gamma false j' r registry E_type X_type p_type T_type u_type u'_type ell_type V_type W_type h_type
    t'_type j_type moved_left_type r_type) as right_path.
  pose proof (right_unrestriction_of_map_coordinate_congruence_typed variance side E X p T u u' ell V h W t' j'
    Sigma Gamma moved coord' comparison registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type W_type h_type t'_type j'_type comparison_type) as coord_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_path)) as left_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coord_path)) as coord_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (A_type & start_type & middle_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ coord_formed) as (_ & transported_type & finish_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0)) A_type) as (_ & H_type & _).
  unfold right_unrestriction_path_congruence.
  eapply ChiRightKNormalization.pair_map_comparison_typed; try eassumption.
  eapply ChiRightKNormalization.pair_map_comparison_typed; eassumption.
Qed.
End Both.
