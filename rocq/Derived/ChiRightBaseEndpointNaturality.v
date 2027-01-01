(* Canonical coordinates of the right-cone base projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationCommaFormation FibrationSubstitution JudgmentPresentations
  LastMapNaturalitySyntax LastRelativeEquationSyntax LastRelativeMapEquationSyntax PasteSubstitution
  Presupposition ProductProjectionTyping RenamingSound ResidualFormation ResultTypeFormation TermFormation
  SignatureOverCellPartsSubstitution SourceSubstitution TypedRenaming UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRightRestrictionPoint ChiCoordinateRouteCongruence ChiRightCoordinatePostcomposition
  ChiRightCoordinate ChiRightRestrictionTotalCoordinate ChiConeStructures ChiLeftCoordinates ChiRightConeTopChange ChiRightBaseCoordinate
  ChiRightRestrictionNaturality ChiSourceChange FibrationCommaTyping LastRelativeMapNaturality.
Import ListNotations.

Section Coordinate.
Context (variance : sign) (side : side) (E X p T u u' a : tm) (first : bool).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition endpoint := thenm T E X u' p.
Local Abbreviation L := (Lsg variance side T X endpoint).
Local Abbreviation B := (gen L 0).
Local Definition C := if first then T else X.
Local Definition pi := gen L (if first then 1 else 2).
Local Definition frame := sg_ctx (entries R).
Local Definition at_base W t z k := right_base_cone variance side E X p T u' W t z k.
Local Definition at_coordinate W t z := if first then t else thenm W E X z p.
Local Definition beta W t z k :=
  left_coordinate_beta variance side X T endpoint first W t (thenm W E X z p)
    (right_base_arrow variance side E X p T u' W t z k).
Local Definition F := ChiRightBaseCoordinate.body variance side E X p T u'.
Local Definition G :=
  if first then var 4 else thenm (var 5) (wk 6 E) (wk 6 X) (var 3) (wk 6 p).
Local Definition body_beta :=
  left_coordinate_beta variance side (wk 6 X) (wk 6 T)
    (thenm (wk 6 T) (wk 6 E) (wk 6 X) (wk 6 u') (wk 6 p))
    first (var 5) (var 4) (thenm (var 5) (wk 6 E) (wk 6 X) (var 3) (wk 6 p))
    (right_base_arrow variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T) (wk 6 u')
      (var 5) (var 4) (var 3) (var 1)).

Local Lemma G_at W t z m k r : G[! [r;k;m;z;t;W]] = at_coordinate W t z.
Proof.
  unfold G, at_coordinate. destruct first; [reflexivity|].
  rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma left_beta_substitution ρ Y A f W t z m :
  sub ρ (left_coordinate_beta variance side Y A f first W t z m) =
  left_coordinate_beta variance side (sub ρ Y) (sub ρ A) (sub ρ f) first
    (sub ρ W) (sub ρ t) (sub ρ z) (sub ρ m).
Proof.
  unfold left_coordinate_beta. change (Lsg variance side A Y f) with (comma_sg variance side A Y f).
  change (Lsg variance side (sub ρ A) (sub ρ Y) (sub ρ f)) with
    (comma_sg variance side (sub ρ A) (sub ρ Y) (sub ρ f)).
  destruct first.
  - apply FibrationCommaFormation.first_beta_substitution. reflexivity.
  - apply SignatureOverCellPartsSubstitution.comma_cone_beta_substitution. reflexivity.
Qed.

Local Lemma base_arrow_at W t z m k r :
  (right_base_arrow variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T) (wk 6 u')
    (var 5) (var 4) (var 3) (var 1))[! [r;k;m;z;t;W]] =
  right_base_arrow variance side E X p T u' W t z k.
Proof.
  pose proof (ChiRightBaseCoordinate.body_at variance side E X p T u' W t z m k r) as shape.
  unfold ChiRightBaseCoordinate.body, right_base_cone in shape.
  exact (f_equal (fun j => match j with lft _ (c :: _) _ => c | _ => var 0 end) shape).
Qed.

Local Lemma beta_at W t z m k r :
  body_beta[! [r;k;m;z;t;W]] = beta W t z k.
Proof.
  unfold body_beta, beta, endpoint. rewrite left_beta_substitution.
  rewrite base_arrow_at, !subst_thenm.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition right_base_endpoint_naturality W t z m k r :=
  natural_last_map_equation R [r;k;m;z;t;W] B C pi F G body_beta
    (gens R) (lifts R [r;k;m;z;t;W] 6).

Definition right_base_endpoint_naturality_type W t z m k r :=
  relative_map_equation_naturality_type W (gen R 0) B C (lft R [r;k;m;z;t;W] 0) pi
    (at_base W t z k) (right_base_projection variance side E X p T u u' a)
    (at_coordinate W t z) (at_coordinate (gen R 0) (gen R 1) (gen R 2))
    (beta W t z k) (beta (gen R 0) (gen R 1) (gen R 2) (gen R 4))
    (right_base_cone_naturality variance side E X p T u u' a W t z m k r)
    (natural_last_map R [r;k;m;z;t;W] (gens R) (lifts R [r;k;m;z;t;W] 6) C G).

Local Lemma base_pair_typed Σ Γ W t z k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_tm Γ (at_base W t z k) (mapT W B)) ->
  derivable Σ (j_tm Γ (at_coordinate W t z) (mapT W C)) /\
  derivable Σ (j_tm Γ (beta W t z k)
    (eqm W C (thenm W B C (at_base W t z k) pi) (at_coordinate W t z))).
Proof.
  intros checked Et Xt Tt pt u't lift.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt u't pt) as chosen.
  destruct (left_lift_coordinate_pair_typed variance side X T endpoint Σ Γ W t (thenm W E X z p)
    (right_base_arrow variance side E X p T u' W t z k) checked Tt Xt chosen lift)
    as [primary secondary].
  assert (comparison : derivable Σ (j_tm Γ (beta W t z k)
    (eqm W C (thenm W B C (at_base W t z k) pi) (at_coordinate W t z)))).
  { unfold beta, C, pi, at_base, at_coordinate. destruct first; assumption. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked comparison)) as formed.
  apply typed_cell_endpoints in formed as [_ coordinate].
  exact (conj coordinate comparison).
Qed.

Local Lemma relative_base_pair_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) F (mapT (var 5) (wk 6 B))) /\
  derivable Σ (j_tm (frame ++ Γ) G (mapT (var 5) (wk 6 C))) /\
  derivable Σ (j_tm (frame ++ Γ) body_beta
    (eqm (var 5) (wk 6 C) (thenm (var 5) (wk 6 B) (wk 6 C) F (wk 6 pi)) G)).
Proof.
  intros checked Et Xt Tt pt u't context.
  pose proof (ChiRightBaseCoordinate.relative_body_typed variance side E X p T u u' a
    Σ Γ checked Et Xt Tt pt u't context) as fixed.
  pose proof (fun z A typed => weaken_typed_term_aligned Σ Γ frame z A checked context typed) as weaken.
  assert (width : length frame = 6)
    by (unfold frame; rewrite right_cone_shape, ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width in weaken.
  pose proof (weaken _ _ Et) as E6.
  pose proof (weaken _ _ Xt) as X6.
  pose proof (weaken _ _ Tt) as T6.
  pose proof (weaken _ _ pt) as p6.
  pose proof (weaken _ _ u't) as u6.
  change (derivable Σ (j_tm (frame ++ Γ) (wk 6 p) (mapT (wk 6 E) (wk 6 X)))) in p6.
  change (derivable Σ (j_tm (frame ++ Γ) (wk 6 u') (mapT (wk 6 T) (wk 6 E)))) in u6.
  assert (L_wk : wk_sg 6 L =
    Lsg variance side (wk 6 T) (wk 6 X)
      (thenm (wk 6 T) (wk 6 E) (wk 6 X) (wk 6 u') (wk 6 p))).
  { unfold endpoint. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  split; [exact fixed|].
  change (derivable Σ (j_tm (frame ++ Γ) F (mapT (var 5) (gen (wk_sg 6 L) 0)))) in fixed. rewrite L_wk in fixed.
  pose proof (thenm_typed _ _ _ _ _ _ _ T6 E6 X6 u6 p6) as chosen.
  destruct (left_lift_coordinate_pair_typed variance side (wk 6 X) (wk 6 T) _
    Σ (frame ++ Γ) (var 5) (var 4) (thenm (var 5) (wk 6 E) (wk 6 X) (var 3) (wk 6 p))
    (right_base_arrow variance side (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 T) (wk 6 u')
      (var 5) (var 4) (var 3) (var 1)) checked T6 X6 chosen fixed) as [primary secondary].
  assert (comparison : derivable Σ (j_tm (frame ++ Γ) body_beta
    (eqm (var 5) (wk 6 C) (thenm (var 5) (wk 6 B) (wk 6 C) F (wk 6 pi)) G))).
  { change (wk 6 B) with (gen (wk_sg 6 L) 0).
    unfold body_beta, C, pi, G. destruct first.
    - change (wk 6 (gen L 1)) with (gen (wk_sg 6 L) 1). now rewrite L_wk.
    - change (wk 6 (gen L 2)) with (gen (wk_sg 6 L) 2). now rewrite L_wk. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked comparison)) as formed.
  apply typed_cell_endpoints in formed as [_ coordinate].
  exact (conj coordinate comparison).
Qed.

Local Opaque thenm postc pre glue reverse_map_equality natural_last_map natural_last_map_equation.
Theorem right_base_endpoint_naturality_typed Σ Γ W t z m k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u' (mapT T E)) ->
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [r;k;m;z;t;W] frame) ->
  derivable Σ (j_tm Γ (right_base_endpoint_naturality W t z m k r)
    (right_base_endpoint_naturality_type W t z m k r)).
Proof.
  intros checked Et Xt Tt pt u't signed supplied.
  pose proof (thenm_typed _ _ _ _ _ _ _ Tt Et Xt u't pt) as aT.
  destruct (lax_comma_generators_typed Σ Γ variance side T X endpoint checked Tt Xt aT)
    as (Bt & p1 & p2 & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (pit : derivable Σ (j_tm Γ pi (mapT B C))) by (unfold pi, C; destruct first; assumption).
  pose proof (ChiRightBaseCoordinate.base_point_typed variance side E X p T u u' a Σ Γ W t z m k r
    checked Et Xt Tt pt u't supplied) as point.
  destruct (base_pair_typed Σ Γ W t z k checked Et Xt Tt pt u't point) as [point_coord _].
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries R)) signed) as declaration.
  pose proof (Forall_inv (Forall_inv_tail declaration)) as context.
  destruct (relative_base_pair_typed Σ Γ checked Et Xt Tt pt u't context) as (body_t & body_coord & body_eq).
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as [shape _].
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as [width mor_width].
  set (args := [r;k;m;z;t;W]).
  pose proof (last_relative_map_equation_naturality_typed (firstn 5 (entries R)) Σ Γ args B C pi F G body_beta checked)
    as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  assert (point_F : derivable Σ (j_tm Γ (F[! args]) (mapT W B))).
  { unfold args, F. rewrite ChiRightBaseCoordinate.body_at. exact point. }
  assert (point_G : derivable Σ (j_tm Γ (G[! args]) (mapT W C))).
  { unfold args. now rewrite G_at. }
  specialize (natural (right_cone_operations variance side E X p T u u' a) signed supplied Bt Ct pit point_F point_G
    body_t body_coord body_eq).
  unfold args, F in natural.
  rewrite ChiRightBaseCoordinate.right_generators_shape in natural.
  rewrite !ChiRightBaseCoordinate.body_at, !G_at, !beta_at in natural.
  unfold right_base_endpoint_naturality_type, at_base, right_base_projection, right_base_cone_naturality.
  cbv zeta. rewrite ChiRightBaseCoordinate.right_generators_shape.
  exact natural.
Qed.


Local Definition projected_coordinate :=
  if first then gen R 1 else thenm (gen R 0) E X (gen R 2) p.

Definition right_base_readback_coordinate W t z m k r :=
  if first then right_coordinate_beta variance side E X p T u u' a W t z m k r
  else post_chi_coordinate W (gen R 0) E X (lft R [r;k;m;z;t;W] 0) (gen R 2) p z
    (right_total_beta variance side E X p T u u' a W t z m k r).

End Coordinate.

Section Normalized.
Context (variance : sign) (side : side) (E X p T u u' a : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition endpoint_map := thenm T E X u' p.
Local Abbreviation L := (Lsg variance side T X endpoint_map).
Local Abbreviation B := (gen L 0).
Local Definition frame_shape := sg_ctx (entries R).
Local Definition total_naturality W t z m k r :=
  natural_last_map R [r;k;m;z;t;W] (gens R) (lifts R [r;k;m;z;t;W] 6) X
    (thenm (var 5) (wk 6 E) (wk 6 X) (var 3) (wk 6 p)).

Definition normalized_right_base_endpoint_naturality (first : bool) W t z m k r :=
  if first then right_base_endpoint_naturality variance side E X p T u u' a true W t z m k r
  else relative_coordinate_change W (gen R 0) B X (lft R [r;k;m;z;t;W] 0) (gen L 2)
    (right_base_cone variance side E X p T u' W t z k)
    (right_base_projection variance side E X p T u u' a)
    (thenm W E X z p) (thenm (gen R 0) E X (gen R 2) p)
    (beta variance side E X p T u' false W t z k)
    (beta variance side E X p T u' false (gen R 0) (gen R 1) (gen R 2) (gen R 4))
    (right_base_cone_naturality variance side E X p T u u' a W t z m k r)
    (total_naturality W t z m k r)
    (right_base_readback_coordinate variance side E X p T u u' a false W t z m k r)
    (right_base_endpoint_naturality variance side E X p T u u' a false W t z m k r)
    (chi_right_projection_postcomposition variance side E X p T u u' a W X p t z m k r false).

Definition normalized_right_base_endpoint_naturality_type (first : bool) W t z m k r :=
  relative_map_equation_naturality_type W (gen R 0) B (if first then T else X)
    (lft R [r;k;m;z;t;W] 0) (gen L (if first then 1 else 2))
    (right_base_cone variance side E X p T u' W t z k)
    (right_base_projection variance side E X p T u u' a)
    (if first then t else thenm W E X z p)
    (projected_coordinate variance side E X p T u u' a first)
    (beta variance side E X p T u' first W t z k)
    (beta variance side E X p T u' first (gen R 0) (gen R 1) (gen R 2) (gen R 4))
    (right_base_cone_naturality variance side E X p T u u' a W t z m k r)
    (right_base_readback_coordinate variance side E X p T u u' a first W t z m k r).

Theorem normalized_right_base_endpoint_naturality_typed (first : bool) Σ Γ W t z m k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u' (mapT T E)) ->
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [r;k;m;z;t;W] frame_shape) ->
  derivable Σ (j_tm Γ (normalized_right_base_endpoint_naturality first W t z m k r)
    (normalized_right_base_endpoint_naturality_type first W t z m k r)).
Proof.
  intros checked Et Xt Tt pt u't signed supplied.
  pose proof (right_base_endpoint_naturality_typed variance side E X p T u u' a first Σ Γ W t z m k r
    checked Et Xt Tt pt u't signed supplied) as relative.
  destruct first; [exact relative|].
  pose proof (chi_right_projection_postcomposition_typed variance side E X p T u u' a W X p t z m k r false
    Σ Γ checked signed Et Xt pt supplied) as computed.
  destruct (read_right_cone Σ Γ variance side E X p T u u' a W t z m k r supplied) as [left_fields _].
  destruct (read_left_cone Σ Γ variance side E T u W t z m left_fields) as [Wt _].
  exact (relative_coordinate_change_typed W (gen R 0) B X (lft R [r;k;m;z;t;W] 0) (gen L 2)
    (right_base_cone variance side E X p T u' W t z k) (right_base_projection variance side E X p T u u' a)
    (thenm W E X z p) (thenm (gen R 0) E X (gen R 2) p)
    (beta variance side E X p T u' false W t z k)
    (beta variance side E X p T u' false (gen R 0) (gen R 1) (gen R 2) (gen R 4))
    (right_base_cone_naturality variance side E X p T u u' a W t z m k r) (total_naturality W t z m k r)
    (right_base_readback_coordinate variance side E X p T u u' a false W t z m k r)
    (right_base_endpoint_naturality variance side E X p T u u' a false W t z m k r)
    (chi_right_projection_postcomposition variance side E X p T u u' a W X p t z m k r false)
    Σ Γ checked Wt Xt relative computed).
Qed.

End Normalized.
