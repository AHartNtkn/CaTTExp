(* Project the naturality of the forward χ carrier map to its comma coordinate. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution JudgmentPresentations LiftCarrierFormation LiftRenaming
  PasteSubstitution Presupposition RecordedSignatureSyntax RenamingSound ResidualFormation ResultTypeFormation RuleWidths SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiForwardNaturality ChiLeftInverse
  ChiRestrictionCoordinates ChiRightCoordinate ChiRightRestrictionNaturality ChiSourceChange FibrationCommaTyping
  LastMapNaturality LastMapNaturalitySubstitution LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Lemma right_coordinate_beta_substitution f variance side E X p T u a ell W t z m k r :
  sub f (right_coordinate_beta variance side E X p T u a ell W t z m k r) =
  right_coordinate_beta variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f a) (sub f ell)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  pose proof (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (width & _).
  unfold right_coordinate_beta.
  rewrite natural_last_map_substitution by (rewrite width; simpl; lia).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution, rsg_substitution, width.
  change (sub (up_sub 6 f) (v 4)) with (up_sub 6 f 4).
  now rewrite PlacesAmbientSyntax.up_sub_keeps by lia.
Qed.

Section Forward.
Context (variance : sign) (side : side) (E X p T u a ell : tm).
Local Definition L := Lsg variance side T E a.
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition frame := sg_ctx (entries L).
Local Definition body := ChiForwardNaturality.chi_forward_body variance side E X p T u a ell.

Local Definition point_coordinate W t z m :=
  let args := chi_cone_arguments variance side E X p T u a ell W t z m in
  right_coordinate_beta variance side E X p T u a ell W t z (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).
Local Definition body_equation :=
  let w := wk 4 in
  let args := chi_cone_arguments variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell) (v 3) (v 2) (v 1) (v 0) in
  right_coordinate_beta variance side (w E) (w X) (w p) (w T) (w u) (w a) (w ell)
    (v 3) (v 2) (v 1) (nth 2 args (v 0)) (nth 1 args (v 0)) (nth 0 args (v 0)).

Local Lemma coordinate_variable_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 2) (mapT (v 3) (wk 4 T))).
Proof.
  intro context. replace (wk 4 T) with (wk 3 (wk 1 T)) by now rewrite wk_add.
  change (derivable Sigma (j_tm (frame ++ Gamma) (v 2) (wk_ty 3 (mapT (v 0) (wk 1 T))))).
  apply variable_derivable; [exact context|]. unfold frame, L. now rewrite ChiSourceChange.left_chi_shape.
Qed.

Local Lemma point_equation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) body_equation
    (eqm (v 3) (wk 4 T) (thenm (v 3) (wk 4 (gen R 0)) (wk 4 T) body (wk 4 (gen R 1))) (v 2))).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type context.
  pose proof (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type context) as lifted.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame T star registry context T_type) as T_frame.
  assert (width : length frame = 4) by (unfold frame, L; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  rewrite width in T_frame.
  set (Rw := Rsg variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)).
  assert (image : wk_sg 4 R = Rw).
  { unfold R, Rw. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 3) (gen (wk_sg 4 R) 0)))) in lifted.
  rewrite image in lifted.
  set (fields := chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
    (v 3) (v 2) (v 1) (v 0)).
  change (derivable Sigma (j_tm (frame ++ Gamma) (lft Rw fields 0) (mapT (v 3) (gen Rw 0)))) in lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
  change (wk 4 (gen R 0)) with (gen (wk_sg 4 R) 0).
  change (wk 4 (gen R 1)) with (gen (wk_sg 4 R) 1).
  rewrite image.
  exact (right_coordinate_beta_typed variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a)
    (wk 4 ell) Sigma (frame ++ Gamma) (v 3) (v 2) (v 1) (nth 2 fields (v 0)) (nth 1 fields (v 0))
    (nth 0 fields (v 0)) registry T_frame signature args).
Qed.

Local Lemma body_equation_at W t z m :
  body_equation[! [m; z; t; W]] = point_coordinate W t z m.
Proof.
  set (args := [m; z; t; W]).
  set (sigma := at_ args).
  unfold body_equation, point_coordinate. fold sigma.
  rewrite right_coordinate_beta_substitution. unfold sigma.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  assert (matched : forall j, j < 3 ->
    sub sigma (nth j
        (chi_cone_arguments variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (wk 4 a) (wk 4 ell)
          (v 3) (v 2) (v 1) (v 0)) (v 0)) =
      nth j (chi_cone_arguments variance side E X p T u a ell W t z m) (v 0)).
    { intros j inside.
      rewrite sub_nth_inside by (unfold chi_cone_arguments; simpl; lia).
      rewrite chi_cone_arguments_substitution. unfold sigma.
      now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  rewrite !matched by lia. reflexivity.
Qed.

Definition chi_left_lift_coordinate_naturality W t z m :=
  natural_last_map_equation L [m; z; t; W] (gen R 0) T (gen R 1) body (v 2) body_equation (gens L) (lifts L [m; z; t; W] 4).

Definition chi_left_lift_coordinate_naturality_type W t z m :=
  relative_map_equation_naturality_type W (gen L 0) (gen R 0) T (lft L [m; z; t; W] 0) (gen R 1)
    (chi_cone_lift variance side E X p T u a ell W t z m) (chi variance side E X p T u a ell)
    t (gen L 1) (point_coordinate W t z m) (chi_first_coordinate variance side E X p T u a ell)
    (chi_left_lift_naturality variance side E X p T u a ell W t z m)
    (natural_last_map L [m; z; t; W] (gens L) (lifts L [m; z; t; W] 4) T (v 2)).

Theorem chi_left_lift_coordinate_naturality_typed Sigma Gamma W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u a)) ->
  derivable Sigma (j_args Gamma [m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (chi_left_lift_coordinate_naturality W t z m) (chi_left_lift_coordinate_naturality_type W t z m)).
Proof.
  intros registry E_type X_type p_type T_type u_type a_type ell_type fields.
  destruct (read_left_cone Sigma Gamma variance side E T a W t z m fields) as (W_type & t_type & z_type & m_type).
  pose proof (lax_comma_signature_formed Sigma Gamma variance side T E a registry T_type E_type a_type) as signed.
  change (signature_over Sigma Gamma Last (entries L)) in signed.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries L)) signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  destruct (chi_right_structure Sigma Gamma variance side E X p T u a ell registry
    E_type X_type p_type T_type u_type a_type ell_type) as (R_signed & _).
  pose proof (right_coordinate_typed variance side E X p T u a ell Sigma Gamma R_signed) as projection.
  pose proof (chi_cone_lift_typed Sigma Gamma variance side E X p T u a ell W t z m registry
    E_type X_type p_type T_type u_type a_type ell_type W_type t_type z_type m_type) as point.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen R 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & R_type & _).
  set (later := ChiLeftInverse.left_fields variance side E T a).
  pose proof (ChiLeftInverse.left_carrier_shape variance side E T a) as L_shape.
  unfold identity_chi_left in L_shape.
  fold later L in L_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [m; z; t; W]
    (gen R 0) T (gen R 1) body (v 2) body_equation registry) as naturality.
  cbv zeta in naturality. rewrite L_shape in naturality.
  assert (width : sg_size L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor_width : sg_mor L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width, mor_width in naturality.
  assert (source_F : derivable Sigma (j_tm Gamma (body[! [m; z; t; W]]) (mapT W (gen R 0)))).
  { unfold body. now rewrite ChiForwardNaturality.chi_forward_body_at. }
  pose proof (naturality (identity_chi_left_operations variance side E T a) signed fields R_type T_type projection
    source_F t_type (ChiForwardNaturality.chi_forward_body_typed Sigma Gamma variance side E X p T u a ell registry
      E_type X_type p_type T_type u_type a_type ell_type context)
    (coordinate_variable_typed Sigma Gamma context) (point_equation_typed Sigma Gamma registry
      E_type X_type p_type T_type u_type a_type ell_type context)) as comparison.
  assert (generators : gens L = [gen L 3; gen L 2; gen L 1; gen L 0]) by (unfold gens; now rewrite width).
  fold (chi_left_lift_coordinate_naturality W t z m) in comparison.
  assert (F_source : body[! [m; z; t; W]] = chi_cone_lift variance side E X p T u a ell W t z m)
    by apply ChiForwardNaturality.chi_forward_body_at.
  assert (F_target : body[! gens L] = chi variance side E X p T u a ell).
  { unfold body. rewrite generators, ChiForwardNaturality.chi_forward_body_at. reflexivity. }
  assert (G_target : (v 2)[! gens L] = gen L 1) by (rewrite generators; reflexivity).
  assert (t_source : (v 2)[! [m; z; t; W]] = t) by reflexivity.
  assert (e_target : body_equation[! gens L] = chi_first_coordinate variance side E X p T u a ell).
  { rewrite generators, body_equation_at. reflexivity. }
  rewrite F_source, F_target, t_source, G_target, body_equation_at, e_target in comparison.
  exact comparison.
Qed.
End Forward.
