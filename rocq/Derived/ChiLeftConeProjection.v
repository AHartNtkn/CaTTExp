(* Naturality of the left pullback cone projection on displayed values. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution JudgmentPresentations
  MorphismTelescopeFormation NamedTermSubstitution PasteSubstitution ProductProjectionTyping PullbackLiftTotalArrow Presupposition PullbackChiPrefixProjection
  RecordedSignatureSyntax RenamingSubstitution RenamingSound ResidualFormation ResultTypeFormation RuleWidths SelfPullDataSubstitution
  SourceSubstitution Substitution TermFormation FibrationUnaryWhiskering UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiIdentityMaps ChiLeftInverse ChiRestrictionTermSubstitution
  ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.

Section Cone.
Context (v : sign) (s : side) (U E V f g e comparison W u y m : tm).
Local Definition projected_y := thenm W U E y e.
Local Definition aU := thenm W V U u f.
Local Definition aE := thenm W U E aU e.
Local Definition restricted := thenm W V E u g.
Local Definition source_change := pullback_chi_source_change W V U E u f g e comparison.

Definition pullback_chi_left_rebase_arrow posted :=
  PullbackLiftTotalArrow.move_lift_leg v s W E aE projected_y restricted projected_y source_change
    (reflT (mapT W E) projected_y) posted.

Definition pullback_chi_left_cone_arrow :=
  pullback_chi_left_rebase_arrow (post_lift_cell v s W U E aU y m e).
Definition pullback_chi_left_cone_image :=
  lft (Lsg v s V E g) [pullback_chi_left_cone_arrow; projected_y; u; W] 0.

Lemma pullback_chi_left_cone_image_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ f (mapT V U)) -> derivable Σ (j_tm Γ g (mapT V E)) ->
  derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ comparison (eqm V E (thenm V U E f e) g)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ u (mapT W V)) ->
  derivable Σ (j_tm Γ y (mapT W U)) -> derivable Σ (j_tm Γ m (arrv v s W U aU y)) ->
  derivable Σ (j_tm Γ pullback_chi_left_cone_image (mapT W (gen (Lsg v s V E g) 0))).
Proof.
  intros checked Ut Et Vt ft gt et comparison_type Wt ut yt mt.
  pose proof (thenm_typed Σ Γ W U E y e Wt Ut Et yt et) as yEt.
  pose proof (thenm_typed Σ Γ W V U u f Wt Vt Ut ut ft) as aUt.
  pose proof (thenm_typed Σ Γ W U E aU e Wt Ut Et aUt et) as aEt.
  pose proof (thenm_typed Σ Γ W V E u g Wt Vt Et ut gt) as restrictedt.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E u f g e comparison
    checked Wt Vt Ut Et ut ft gt et comparison_type) as moved_source.
  pose proof (post_lift_cell_typed Σ Γ v s W U E aU y m e checked Wt Ut Et aUt yt mt et) as posted.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E aE projected_y restricted projected_y source_change (reflT (mapT W E) projected_y) _
    Wt Et aEt yEt restrictedt yEt moved_source
    (unary_map_refl_typed Σ Γ W E projected_y Wt Et yEt) posted) as moved.
  exact (chi_into_left_typed Σ Γ v s E V g W u projected_y pullback_chi_left_cone_arrow
    checked Et Vt gt Wt ut yEt moved).
Qed.
End Cone.

Section Naturality.
Context (v : sign) (s : side) (U E V f g e compare : tm).
Local Definition L := Lsg v s V U f.
Local Definition M := Lsg v s V E g.
Local Definition body :=
  pullback_chi_left_cone_image v s (wk 4 U) (wk 4 E) (wk 4 V) (wk 4 f) (wk 4 g) (wk 4 e) (wk 4 compare)
    (var 3) (var 2) (var 1) (var 0).

Local Lemma image_substitution σ v0 s0 U0 E0 V0 f0 g0 e0 cmp W u y m :
  sub σ (pullback_chi_left_cone_image v0 s0 U0 E0 V0 f0 g0 e0 cmp W u y m) =
  pullback_chi_left_cone_image v0 s0 (sub σ U0) (sub σ E0) (sub σ V0) (sub σ f0) (sub σ g0) (sub σ e0)
    (sub σ cmp) (sub σ W) (sub σ u) (sub σ y) (sub σ m).
Proof.
  unfold pullback_chi_left_cone_image.
  cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite lsg_substitution.
  unfold pullback_chi_left_cone_arrow, pullback_chi_left_rebase_arrow.
  rewrite move_arrow_substitution, UnaryWhiskeringEquations.post_lift_cell_substitution.
  unfold restricted, aE, aU,
    projected_y, source_change, pullback_chi_source_change, unary_map_span.
  cbn [sub tr_tm map]. fold sub.
  rewrite reverse_map_equality_substitution, subst_reflT, subst_wh, subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Local Lemma body_at W u y m :
  body[! [m;y;u;W]] = pullback_chi_left_cone_image v s U E V f g e compare W u y m.
Proof.
  unfold body. rewrite image_substitution.
  change 4 with (length [m;y;u;W]) at 1 2 3 4 5 6 7.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma body_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ f (mapT V U)) -> derivable Σ (j_tm Γ g (mapT V E)) ->
  derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ compare (eqm V E (thenm V U E f e) g)) ->
  let frame := sg_ctx (entries L) in
  derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) body (mapT (var 3) (wk 4 (gen M 0)))).
Proof.
  intros registry Ut Et Vt ft gt et cmp frame ctx.
  assert (width : length frame = 4)
    by (unfold frame, L; rewrite ChiSourceChange.left_chi_shape, sg_ctx_length; reflexivity).
  pose proof (weaken_typed_term_aligned Σ Γ frame U star registry ctx Ut) as Ut'.
  pose proof (weaken_typed_term_aligned Σ Γ frame E star registry ctx Et) as Et'.
  pose proof (weaken_typed_term_aligned Σ Γ frame V star registry ctx Vt) as Vt'.
  pose proof (weaken_typed_term_aligned Σ Γ frame f (mapT V U) registry ctx ft) as ft'.
  pose proof (weaken_typed_term_aligned Σ Γ frame g (mapT V E) registry ctx gt) as gt'.
  pose proof (weaken_typed_term_aligned Σ Γ frame e (mapT U E) registry ctx et) as et'.
  pose proof (weaken_typed_term_aligned Σ Γ frame compare _ registry ctx cmp) as cmp'.
  rewrite width in Ut', Et', Vt', ft', gt', et', cmp'.
  assert (cmp_shape : wk_ty 4 (eqm V E (thenm V U E f e) g) =
    eqm (wk 4 V) (wk 4 E) (thenm (wk 4 V) (wk 4 U) (wk 4 E) (wk 4 f) (wk 4 e)) (wk 4 g)).
  { unfold wk_ty; rewrite ren_ty_as_sub.
    now rewrite subst_eqm, subst_thenm, !SourceSubstitution.wk_as_sub. }
  rewrite cmp_shape in cmp'.
  pose proof (variables_of_weakened_telescope Σ Γ frame [] ctx) as values.
  change (derivable Σ (j_args (frame ++ Γ) (vs 0 (length frame))
    (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite width in values.
  change (vs 0 4) with [var 0; var 1; var 2; var 3] in values.
  assert (L_shape : Sg Last (entries L) = L) by (unfold L; now rewrite ChiSourceChange.left_chi_shape).
  unfold frame in values.
  rewrite <- (weakened_operation_signature_context Last 4 (entries L)) in values
    by (unfold L; apply identity_chi_left_operations).
  rewrite L_shape in values.
  assert (L_wk : wk_sg 4 L = Lsg v s (wk 4 V) (wk 4 U) (wk 4 f)).
  { unfold L. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, !SourceSubstitution.wk_as_sub. reflexivity. }
  rewrite L_wk in values.
  destruct (read_left_cone Σ (frame ++ Γ) v s (wk 4 U) (wk 4 V) (wk 4 f)
    (var 3) (var 2) (var 1) (var 0) values) as (Wt & ut & yt & mt).
  pose proof (pullback_chi_left_cone_image_typed v s (wk 4 U) (wk 4 E) (wk 4 V) (wk 4 f) (wk 4 g)
    (wk 4 e) (wk 4 compare) (var 3) (var 2) (var 1) (var 0)
    Σ (frame ++ Γ) registry Ut' Et' Vt' ft' gt' et' cmp' Wt ut yt mt) as image.
  assert (M_wk : wk_sg 4 M = Lsg v s (wk 4 V) (wk 4 E) (wk 4 g)).
  { unfold M. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, !SourceSubstitution.wk_as_sub. reflexivity. }
  change (wk 4 (gen M 0)) with (gen (wk_sg 4 M) 0). now rewrite M_wk.
Qed.

Definition pullback_chi_left_projection_naturality W u y m :=
  let args := [m;y;u;W] in natural_last_map L args (gens L) (lifts L args 4) (gen M 0) body.

Theorem pullback_chi_left_projection_naturality_typed Σ Γ W u y m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ f (mapT V U)) -> derivable Σ (j_tm Γ g (mapT V E)) ->
  derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ compare (eqm V E (thenm V U E f e) g)) ->
  let args := [m;y;u;W] in
  derivable Σ (j_args Γ args (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ (pullback_chi_left_projection_naturality W u y m)
    (eqm W (gen M 0) (thenm W (gen L 0) (gen M 0) (lft L args 0)
      (pullback_chi_left_cone_image v s U E V f g e compare (gen L 0) (gen L 1) (gen L 2) (gen L 3)))
      (pullback_chi_left_cone_image v s U E V f g e compare W u y m))).
Proof.
  intros registry Ut Et Vt ft gt et cmp args cone.
  destruct (read_left_cone Σ Γ v s U V f W u y m cone) as (Wt & ut & yt & mt).
  pose proof (pullback_chi_left_cone_image_typed v s U E V f g e compare W u y m
    Σ Γ registry Ut Et Vt ft gt et cmp Wt ut yt mt) as image.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen M 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry image))) as (_ & M_type & _).
  pose proof (lax_comma_signature_formed Σ Γ v s V U f registry Vt Ut ft) as signed.
  change (signature_over Σ Γ Last (entries L)) in signed.
  pose proof ((Logic.proj1 (signature_over_iff _ _ _ _)) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  pose proof (body_typed Σ Γ registry Ut Et Vt ft gt et cmp formed) as relative.
  set (later := ChiLeftInverse.left_fields v s U V f).
  assert (shape : Sg Last (later ++ [carrier]) = L) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_naturality later Σ Γ args (gen M 0) body registry) as natural.
  rewrite shape in natural.
  assert (width_L : sg_size L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (width_mor : sg_mor L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width_L, width_mor in natural.
  pose proof (identity_chi_left_operations v s U V f) as ops. fold L in ops.
  assert (term : derivable Σ (j_tm Γ (pullback_chi_left_projection_naturality W u y m)
    (eqm W (gen M 0) (thenm W (gen L 0) (gen M 0) (lft L args 0) (body[! gens L])) (body[! args])))).
  { unfold pullback_chi_left_projection_naturality. fold args.
    apply natural; try assumption.
    change (derivable Σ (j_tm Γ (body[! [m;y;u;W]]) (mapT W (gen M 0)))).
    now rewrite body_at. }
  assert (known : gens L = [gen L 3;gen L 2;gen L 1;gen L 0]) by (unfold gens; now rewrite width_L).
  rewrite known in term. unfold args in term. rewrite !body_at in term.
  exact term.
Qed.
End Naturality.
