(* Read the directed base field of a right cone through a left-cone signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import MorphismTelescopeFormation InverseResidualSubstitution ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering
  JudgmentPresentations PasteSubstitution ProductProjectionTyping RecordedSignatureSyntax
  PullbackLiftTotalArrow SelfPullDataSubstitution SelfPullSupportingCoherences UnaryArrowTransport UnaryMapEquations RenamingSound ResidualFormation ResultTypeFormation SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTopChange
  ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Definition right_base_arrow variance side E X p T u' W t z k :=
  let old := thenm W E X (thenm W T E t u') p in
  let new := thenm W T X t (thenm T E X u' p) in
  let final := thenm W E X z p in
  let edge := reverse_map_equality W X old new (assoc3 W T E X t u' p) in
  PullbackLiftTotalArrow.move_lift_leg variance side W X old final new final
    edge (reflT (mapT W X) final) k.

Definition right_base_cone variance side E X p T u' W t z k :=
  lft (Lsg variance side T X (thenm T E X u' p))
    [right_base_arrow variance side E X p T u' W t z k;thenm W E X z p;t;W] 0.

Section Coordinate.
Context (variance : sign) (side : side) (E X p T u u' a : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation L := (Lsg variance side T X (thenm T E X u' p)).
Local Definition frame := sg_ctx (entries R).

Local Lemma base_point_typed Σ Γ W t z m k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_args Γ [r;k;m;z;t;W] frame) ->
  derivable Σ (j_tm Γ (right_base_cone variance side E X p T u' W t z k) (mapT W (gen L 0))).
Proof.
  intros checked Et Xt Tt pt u't fields.
  destruct (read_right_cone Σ Γ variance side E X p T u u' a W t z m k r fields) as (left & kt & _).
  destruct (read_left_cone Σ Γ variance side E T u W t z m left) as (Wt & tt & zt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt u't pt) as target.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt zt pt) as total.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Et tt u't) as tu.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt tu pt) as old.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt tt target) as new.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Tt Et Xt tt u't pt) as assoc.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Xt old new assoc) as edge.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Xt total) as ident.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed _ _ variance side W X _ _ _ _ _ _ k
    Wt Xt old total new total edge ident kt) as moved.
  exact (chi_into_left_typed Σ Γ variance side X T (thenm T E X u' p) W t (thenm W E X z p) _
    checked Xt Tt target Wt tt total moved).
Qed.

End Coordinate.

Section Naturality.
Context (variance : sign) (side : side) (E X p T u u' a : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Abbreviation L := (Lsg variance side T X (thenm T E X u' p)).
Local Definition frame_nat := sg_ctx (entries R).
Local Definition body :=
  let w := wk 6 in
  right_base_cone variance side (w E) (w X) (w p) (w T) (w u') (v 5) (v 4) (v 3) (v 1).

Local Lemma body_at W t z m k r :
  body[! [r;k;m;z;t;W]] = right_base_cone variance side E X p T u' W t z k.
Proof.
  assert (map_shape : (mapT (v 5) (wk 6 X))[^ [r;k;m;z;t;W]] = mapT W X).
  { change (mapT W ((wk 6 X)[! [r;k;m;z;t;W]]) = mapT W X).
    now rewrite (SourceSubstitution.subst_args_cancel_wk [r;k;m;z;t;W]). }
  unfold body, right_base_cone, right_base_arrow. cbv zeta.
  cbn [sub tr_tm sub_args map].
  rewrite lsg_substitution, !subst_thenm.
  destruct variance; cbn [PullbackLiftTotalArrow.move_lift_leg];
    rewrite move_unary_arrow_substitution, reverse_map_equality_substitution,
      subst_reflT, subst_assoc3, !subst_thenm;
    rewrite map_shape;
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [r;k;m;z;t;W]).

Qed.

Local Lemma relative_body_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_ctx (frame_nat ++ Γ)) ->
  derivable Σ (j_tm (frame_nat ++ Γ) body (mapT (v 5) (wk 6 (gen L 0)))).
Proof.
  intros checked Et Xt Tt pt u't formed.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as [size _].
  assert (width : length frame_nat = 6) by (unfold frame_nat; rewrite right_cone_shape, ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (fun z A typed => weaken_typed_term_aligned Σ Γ frame_nat z A checked formed typed) as weaken.
  change (length frame_nat) with 6 in weaken.
  pose proof (weaken _ _ Et) as e.
  pose proof (weaken _ _ Xt) as x.
  pose proof (weaken _ _ Tt) as t.
  pose proof (weaken _ _ pt) as p'.
  pose proof (weaken _ _ u't) as u''.
  pose proof (variables_of_weakened_telescope Σ Γ frame_nat [] formed) as values.
  change (derivable Σ (j_args (frame_nat ++ Γ) (vs 0 (length frame_nat)) (sub_ctx (shift_variables (length frame_nat)) frame_nat))) in values.
  rewrite width in values. change (vs 0 6) with [v 0;v 1;v 2;v 3;v 4;v 5] in values.
  unfold frame_nat at 2 in values.
  rewrite <- (weakened_operation_signature_context Last 6 (entries R)) in values by apply right_cone_operations.
  assert (shape : Sg Last (entries R) = R) by (rewrite right_cone_shape; reflexivity).
  rewrite shape, ConeSubstitution.wk_sg_as_sub, rsg_substitution in values.
  rewrite <- !SourceSubstitution.wk_as_sub in values.
  pose proof (base_point_typed variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T)
    (wk 6 u) (wk 6 u') (wk 6 a) Σ (frame_nat++Γ) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)
    checked e x t p' u'' values) as point.
  assert (L_wk : wk_sg 6 L = Lsg variance side (wk 6 T) (wk 6 X) (thenm (wk 6 T) (wk 6 E) (wk 6 X) (wk 6 u') (wk 6 p))).
  { rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm. now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (wk 6 (gen L 0)) with (gen (wk_sg 6 L) 0). rewrite L_wk. exact point.
Qed.

Definition right_base_projection := right_base_cone variance side E X p T u' (gen R 0) (gen R 1) (gen R 2) (gen R 4).

Local Lemma right_generators_shape :
  gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0].
Proof.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as [width _].
  unfold gens. rewrite width. reflexivity.
Qed.

Local Opaque thenm postc pre glue reverse_map_equality.
Theorem right_base_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_tm Γ right_base_projection (mapT (gen R 0) (gen L 0))).
Proof.
  intros checked Et Xt Tt pt u't signed.
  pose proof (generated_structure_typed Σ Γ Last (entries R) signed) as fields.
  assert (shape : Sg Last (entries R) = R) by (rewrite right_cone_shape; reflexivity).
  rewrite shape in fields.
  rewrite right_generators_shape in fields.
  exact (base_point_typed variance side E X p T u u' a Σ Γ
    (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5) checked Et Xt Tt pt u't fields).
Qed.

Definition right_base_cone_naturality W t z m k r :=
  let args := [r;k;m;z;t;W] in
  natural_last_map R args (gens R) (lifts R args 6) (gen L 0) body.

Theorem right_base_cone_naturality_typed Σ Γ W t z m k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [r;k;m;z;t;W] frame_nat) ->
  derivable Σ (j_tm Γ (right_base_cone_naturality W t z m k r)
    (eqm W (gen L 0) (thenm W (gen R 0) (gen L 0) (lft R [r;k;m;z;t;W] 0) right_base_projection)
      (right_base_cone variance side E X p T u' W t z k))).
Proof.
  intros checked Et Xt Tt pt u't signed fields.
  pose proof (base_point_typed variance side E X p T u u' a Σ Γ W t z m k r checked Et Xt Tt pt u't fields) as point.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked point)) as map_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen L 0)) map_type) as (_ & Lt & _).
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries R)) signed) as declaration.
  pose proof (Forall_inv (Forall_inv_tail declaration)) as formed.
  pose proof (relative_body_typed Σ Γ checked Et Xt Tt pt u't formed) as relative.
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as [shape _].
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as [width mor_width].
  set (args := [r;k;m;z;t;W]).
  pose proof (last_relative_map_naturality (firstn 5 (entries R)) Σ Γ args (gen L 0) body checked) as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  assert (point_form : derivable Σ (j_tm Γ (body[! args]) (mapT W (gen L 0)))).
  { unfold args. now rewrite body_at. }
  specialize (natural (right_cone_operations variance side E X p T u u' a) signed fields Lt point_form relative).
  rewrite right_generators_shape in natural. unfold args in natural. rewrite !body_at in natural.
  unfold right_base_cone_naturality, right_base_projection. cbv zeta. rewrite right_generators_shape.
  exact natural.
Qed.
End Naturality.
