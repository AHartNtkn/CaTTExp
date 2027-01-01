(* Assemble the identity point of the ordinary-morphism comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition JudgmentPresentations
  ContractionReflexivityTyping CylinderEvaluationPostcomposition FibrationUnaryWhiskering Presupposition
  ProductProjectionTyping ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport
  CoherenceSound PullbackSquarePastingLaws RunSound SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightCanonicalCoordinate
  ChiRightConePrecomposition ChiRightConePrecompositionInput ChiRightConeTyping ChiForwardNaturality ChiRightRestrictionPoint ChiLeftCoordinateIdentity ChiRightUnrestriction
  ChiRightUnrestrictionCoordinateCongruence ChiRightUnrestrictionMorphismPoint ChiRightUnrestrictionWhiskeredEquation LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Abbreviation inv := reverse_map_equality.
Local Definition reverse_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Local Definition reverse_template :=
  eqq (v 6) (v 5) (v 3) (v 4) (inv (v 6) (v 5) (v 4) (v 3) (v 2)) (inv (v 6) (v 5) (v 4) (v 3) (v 1)).
Definition reverse_coordinate_comparison W T a b x y q :=
  coh (tel_ctx reverse_parameters) reverse_template [q;y;x;b;a;T;W].
Theorem reverse_coordinate_comparison_typed Sigma Gamma W T a b x y q :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma x (eqm W T a b)) -> derivable Sigma (j_tm Gamma y (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma q (eqq W T a b x y)) ->
  derivable Sigma (j_tm Gamma (reverse_coordinate_comparison W T a b x y q)
    (eqq W T b a (inv W T a b x) (inv W T a b y))).
Proof.
  intros W_type T_type a_type b_type x_type y_type q_type.
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx reverse_parameters) reverse_template [q;y;x;b;a;T;W])
    (reverse_template[^ [q;y;x;b;a;T;W]]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx reverse_parameters) reverse_template [q;y;x;b;a;T;W] 33 23).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Point.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation args := [r;k;m;z;s;W].
Local Abbreviation Id := (id_ob W).
Local Abbreviation s0 := (thenm W W T Id s).
Local Abbreviation b0 := (unit_l W T s).
Local Abbreviation b1 := (ChiLeftCoordinateIdentity.canonical T W s).
Local Abbreviation reverse := (reverse_map_equality W T s0 s).
Local Abbreviation old := (reverse b0).
Local Abbreviation new := (reverse b1).
Local Abbreviation carried := (ChiRightUnrestrictionMorphismPoint.carried variance side E X p T u u' ell W s z m k r).
Local Abbreviation explicit := (ChiRightUnrestrictionMorphismPoint.explicit variance side E X p T u u' ell W s z m k r).
Local Abbreviation bridge := (right_identity_equation_bridge variance side E X p T u u' ell W s z m k r).
Local Abbreviation back x v := (right_unrestriction_from_whiskered_equation variance side W W E X T Id p u u' ell V h t s v z m k x).
Local Abbreviation inv_compare := (reverse_coordinate_comparison W T s0 s b0 b1
  (ChiRightCanonicalCoordinate.canonical_identity_point T W s)).
Local Definition replace_equation :=
  right_unrestriction_whiskered_equation_congruence variance side W W E X T Id p u u' ell V h t s new z m k
    carried explicit bridge.
Local Definition replace_coord :=
  right_unrestriction_coordinate_congruence variance side W E X p T u u' ell V h t s0
    (ChiRightConePrecomposition.precomposed_right_total W W E Id z)
    (ChiRightConePrecomposition.precomposed_right_first variance side W W E T Id u s z m)
    (ChiRightConePrecomposition.precomposed_right_second variance side W W E X T Id p u' s z k)
    (ChiRightConePrecompositionInput.precomposed_right_equation_from_whiskered variance side W W E X T Id p u u' ell s z m k explicit)
    old new inv_compare.
Local Definition returned :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s (reflT (mapT W T) s) z m k r.
Definition right_identity_unrestriction_point_type := eqm W (gen H 0) (back carried new) returned.
Definition right_identity_unrestriction_point q :=
  cylinder_endpoint_chain W (gen H 0) (back carried new) (back explicit new) returned replace_equation
    (cylinder_endpoint_chain W (gen H 0) (back explicit new) (back explicit old) returned
      (reverse_map_equality W (gen H 0) (back explicit old) (back explicit new) replace_coord) q).

Theorem right_identity_unrestriction_point_typed Sigma Gamma q :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma q (eqm W (gen H 0) (back explicit old) returned)) ->
  derivable Sigma (j_tm Gamma (right_identity_unrestriction_point q) right_identity_unrestriction_point_type).
Proof.
  intros registry sig_R fields E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type endpoint.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields)
    as (left & k_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & _).
  pose proof (object_identity_typed Sigma Gamma W W_type) as Id_type.
  pose proof (thenm_typed Sigma Gamma W W T Id s W_type W_type T_type Id_type s_type) as s0_type.
  pose proof (ChiRightCanonicalCoordinate.canonical_point_typed T W s Sigma Gamma registry W_type T_type s_type)
    as canonical_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_comparison)) as canonical_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & b0_type & b1_type & _).
  pose proof (reverse_coordinate_comparison_typed Sigma Gamma W T s0 s b0 b1 _
    W_type T_type s0_type s_type b0_type b1_type canonical_comparison) as coordinate_comparison.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s b1 W_type T_type s0_type s_type b1_type) as new_type.
  pose proof (right_identity_equation_bridge_typed variance side E X p T u u' ell W s z m k r Sigma Gamma
    registry sig_R fields E_type X_type p_type T_type u_type u'_type ell_type) as equation_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry equation_comparison)) as equation_formed.
  assert (equations : derivable Sigma (j_tm Gamma carried (right_whiskered_equation_type variance side W W E X T Id p u u' ell s z m k)) /\
    derivable Sigma (j_tm Gamma explicit (right_whiskered_equation_type variance side W W E X T Id p u u' ell s z m k))).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ equation_formed). }
  destruct equations as (carried_type & explicit_type).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p T u u' ell W s z m k left k_type) as tail.
  pose proof (right_unrestriction_whiskered_equation_congruence_typed variance side W W E X T Id p u u' ell
    V h t s new z m k Sigma Gamma carried explicit bridge registry W_type W_type E_type X_type T_type V_type
    Id_type h_type p_type u_type u'_type ell_type t_type new_type tail carried_type explicit_type equation_comparison)
    as equation_path.
  pose proof (ChiRightConePrecompositionInput.precomposed_right_fields_from_whiskered_typed variance side W W E X T Id
    p u u' ell s z m k Sigma Gamma explicit registry W_type W_type E_type X_type T_type Id_type p_type u_type u'_type
    ell_type tail explicit_type) as precomposed.
  assert (first_shape :
    ChiRightConePrecompositionInput.precomposed_right_first variance side W W E T Id u s z m =
    ChiRightConePrecomposition.precomposed_right_first variance side W W E T Id u s z m).
  { unfold ChiRightConePrecompositionInput.precomposed_right_first, ChiRightConePrecomposition.precomposed_right_first,
      ChiRightConePrecompositionInput.pulled_m, ChiRightConePrecomposition.pulled_m,
      ChiRightConePrecompositionInput.a, ChiRightConePrecomposition.a,
      ChiRightConePrecompositionInput.pulled, ChiRightConePrecomposition.pulled. reflexivity. }
  assert (second_shape :
    ChiRightConePrecompositionInput.precomposed_right_second variance side W W E X T Id p u' s z k =
    ChiRightConePrecomposition.precomposed_right_second variance side W W E X T Id p u' s z k).
  { unfold ChiRightConePrecompositionInput.precomposed_right_second, ChiRightConePrecomposition.precomposed_right_second,
      ChiRightConePrecompositionInput.pulled_k, ChiRightConePrecomposition.pulled_k,
      ChiRightConePrecompositionInput.nested_k, ChiRightConePrecomposition.nested_k,
      ChiRightConePrecompositionInput.b, ChiRightConePrecomposition.b,
      ChiRightConePrecompositionInput.base, ChiRightConePrecomposition.base,
      ChiRightConePrecompositionInput.pulled_base, ChiRightConePrecomposition.pulled_base,
      ChiRightConePrecompositionInput.flat_base, ChiRightConePrecomposition.flat_base,
      ChiRightConePrecompositionInput.pulled, ChiRightConePrecomposition.pulled,
      ChiRightConePrecompositionInput.boundary, ChiRightConePrecomposition.boundary. reflexivity. }
  unfold ChiRightConePrecompositionInput.precomposed_right_fields_from_whiskered in precomposed.
  rewrite first_shape, second_shape in precomposed.
  pose proof (right_unrestriction_coordinate_congruence_typed variance side W E X p T u u' ell V h t s0
    (ChiRightConePrecomposition.precomposed_right_total W W E Id z) (ChiRightConePrecomposition.precomposed_right_first variance side W W E T Id u s z m)
    (ChiRightConePrecomposition.precomposed_right_second variance side W W E X T Id p u' s z k) _
    Sigma Gamma old new inv_compare registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type
    t_type precomposed coordinate_comparison) as coordinate_path.
  (* Read the endpoints of the three checked paths, then compose. *)
  assert (coordinate_checked : derivable Sigma (j_tm Gamma replace_coord
    (eqm W (gen H 0) (back explicit old) (back explicit new)))).
  { unfold replace_coord, right_unrestriction_from_whiskered_equation,
      ChiRightUnrestrictionCoordinateCongruence.body_at in *.
    exact coordinate_path. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry equation_path)) as eq_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry endpoint)) as endpoint_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ eq_formed) as (start & via1).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ endpoint_formed) as (via2 & finish).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry finish))) as (_ & H_type & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W (gen H 0) (back explicit old) (back explicit new)
    replace_coord W_type H_type via2 via1 coordinate_checked) as reverse_path.
  unfold right_identity_unrestriction_point, right_identity_unrestriction_point_type.
  apply cylinder_endpoint_chain_typed; try eassumption.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0) _ _ _ _ _
    W_type H_type via1 via2 finish reverse_path endpoint).
Qed.
End Point.
