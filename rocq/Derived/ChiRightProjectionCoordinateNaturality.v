(* Canonical coordinate equations of the carrier projection to the total side. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TermFormation ConeSubstitution FibrationSubstitution JudgmentPresentations LastMapNaturalitySyntax
  LastRelativeEquationSyntax LastRelativeMapEquationSyntax LiftCarrierFormation LiftRenaming NamedTermSubstitution
  PasteSubstitution PlacesAmbientSyntax Presupposition PullbackArrowProjectionSubstitution PullbackFormation
  RenamingSound ResidualFormation ResultTypeFormation SourceSubstitution.
From CaTTExp.Derived Require Import ChiCoordinateRouteCongruence ChiRightCoordinatePostcomposition ChiForwardNaturality ChiConeStructures ChiRightConeTopChange ChiRightCoordinate ChiRightProjectionFrame
  ChiRightProjectionNaturality ChiRightRestrictionNaturality ChiRightRestrictionTotalCoordinate
  ChiRightRestrictionPoint ChiSourceChange LastMapNaturalitySubstitution LastRelativeMapNaturality.
Import ListNotations.
Module Projection := ChiRightProjectionNaturality.

Section Coordinate.
Context (v : sign) (s : side) (E S X p t V u a ell uE aE ellE src dst cmp : tm) (first : bool).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition R := Rsg v s U S q V u a ell.
Local Definition H := Rsg v s E X p V uE aE ellE.
Local Definition B := gen H 0.
Local Definition C := if first then V else E.
Local Definition pi := gen H (if first then 1 else 2).
Local Definition frame := sg_ctx (entries R).
Local Definition operation := Projection.body v s E S X p t V u a ell uE aE ellE src dst cmp.
Local Definition coordinate := if first then var 4 else thenm (var 5) (wk 6 U) (wk 6 E) (var 3) (wk 6 e).
Local Definition point := ChiRightProjectionFrame.pullback_chi_project_cone v s E S X p t V u a ell uE aE ellE src dst cmp.
Local Definition at_coordinate W h z := if first then h else thenm W U E z e.
Local Definition projected_natural := projected_right_cone_naturality v s E S X p t V u a ell uE aE ellE src dst cmp.

Local Definition beta_from_lift C lift :=
  match lift with
  | lft Q args _ =>
    natural_last_map Q args (gens Q) (lifts Q args 6) C (var (if first then 4 else 3))
  | _ => var 0
  end.
Local Definition body_beta := beta_from_lift (wk 6 C) operation.
Local Definition beta W h z m k r := beta_from_lift C (point W h z m k r).

Local Lemma coordinate_at W h z m k r :
  coordinate[! [r;k;m;z;h;W]] = at_coordinate W h z.
Proof.
  unfold coordinate, at_coordinate. destruct first; [reflexivity|].
  rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma beta_substitution ρ X' C' Q args :
  sg_size Q = 6 -> length args = 6 ->
  sub ρ (beta_from_lift C' (lft Q args X')) =
  beta_from_lift (sub ρ C') (lft (sub_sg ρ Q) (sub_args ρ args) X').
Proof.
  intros width length_args. unfold beta_from_lift.
  rewrite natural_last_map_substitution by (rewrite ?width, ?length_args; repeat constructor).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution, width.
  change (sub (up_sub 6 ρ) (var (if first then 4 else 3))) with (up_sub 6 ρ (if first then 4 else 3)).
  destruct first; rewrite PlacesAmbientSyntax.up_sub_keeps by repeat constructor; reflexivity.
Qed.

Local Lemma beta_at W h z m k r :
  body_beta[! [r;k;m;z;h;W]] = beta W h z m k r.
Proof.
  unfold body_beta.
  assert (shape : exists rows, length rows = 6 /\ operation = lft (wk_sg 6 H) rows 0).
  { unfold operation, Projection.body, ChiRightProjectionFrame.pullback_chi_project_cone.
    unfold H. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution, <- !SourceSubstitution.wk_as_sub.
    eexists; split; [|reflexivity]; reflexivity. }
  destruct shape as (rows & width & image).
  assert (Hsize : sg_size (wk_sg 6 H) = 6).
  { unfold H. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
    apply (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths _ _ _ _ _ _ _ _ _)). }
  rewrite image, beta_substitution by assumption.
  rewrite SourceSubstitution.subst_args_cancel_wk.
  assert (point_shape : lft (sub_sg (at_ [r;k;m;z;h;W]) (wk_sg 6 H))
    (sub_args (at_ [r;k;m;z;h;W]) rows) 0 = point W h z m k r).
  { unfold point.
    rewrite <- (Projection.body_at v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r).
    change ((lft (wk_sg 6 H) rows 0)[! [r;k;m;z;h;W]] = operation[! [r;k;m;z;h;W]]).
    now rewrite image. }
  now rewrite point_shape.
Qed.

Definition chi_right_projection_coordinate W h z m k r :=
  natural_last_map_equation R [r;k;m;z;h;W] B C pi operation coordinate body_beta
    (gens R) (lifts R [r;k;m;z;h;W] 6).
Definition chi_right_projection_coordinate_type W h z m k r :=
  relative_map_equation_naturality_type W (gen R 0) B C (lft R [r;k;m;z;h;W] 0) pi
    (point W h z m k r) (point (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (at_coordinate W h z) (at_coordinate (gen R 0) (gen R 1) (gen R 2))
    (beta W h z m k r) (beta (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (projected_natural W h z m k r)
    (natural_last_map R [r;k;m;z;h;W] (gens R) (lifts R [r;k;m;z;h;W] 6) C coordinate).

Local Lemma beta_from_lift_typed Σ Γ E' X' p' V' u' a' ell' W h z m k r :
  let H' := Rsg v s E' X' p' V' u' a' ell' in
  let lift := lft H' [r;k;m;z;h;W] 0 in
  let C' := if first then V' else E' in
  definitions_ok Σ -> derivable Σ (j_tm Γ V' star) -> derivable Σ (j_tm Γ E' star) ->
  derivable Σ (j_tm Γ lift (mapT W (gen H' 0))) ->
  derivable Σ (j_tm Γ (beta_from_lift C' lift)
    (eqm W C' (thenm W (gen H' 0) C' lift (gen H' (if first then 1 else 2))) (if first then h else z))).
Proof.
  intros H' lift C' registry Vt Et lifted.
  apply term_derivation_iff in lifted as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signed & fields).
  unfold C', beta_from_lift, lift, H'. destruct first.
  - exact (right_coordinate_beta_typed v s E' X' p' V' u' a' ell' Σ Γ W h z m k r registry Vt signed fields).
  - exact (right_total_beta_typed v s E' X' p' V' u' a' ell' Σ Γ W h z m k r registry Et signed fields).
Qed.

Local Lemma relative_beta_typed Σ Γ :
  definitions_ok Σ -> Projection.frame_typed v s E S X p t V u a ell uE aE ellE src dst cmp Σ Γ ->
  derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) operation (mapT (var 5) (wk 6 B))) /\
  derivable Σ (j_tm (frame ++ Γ) coordinate (mapT (var 5) (wk 6 C))) /\
  derivable Σ (j_tm (frame ++ Γ) body_beta
    (eqm (var 5) (wk 6 C) (thenm (var 5) (wk 6 B) (wk 6 C) operation (wk 6 pi)) coordinate)).
Proof.
  intros registry typed context.
  pose proof (Projection.body_typed v s E S X p t V u a ell uE aE ellE src dst cmp Σ Γ registry typed context) as fixed.
  destruct typed as (Et & _ & _ & _ & _ & Vt & _).
  assert (width : length frame = 6)
    by (unfold frame, R; rewrite right_cone_shape, ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (fun z A ty => weaken_typed_term_aligned Σ Γ frame z A registry context ty) as weak.
  rewrite width in weak.
  pose proof (weak _ _ Et) as Ew.
  pose proof (weak _ _ Vt) as Vw.
  assert (Hw : wk_sg 6 H = Rsg v s (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 V) (wk 6 uE) (wk 6 aE) (wk 6 ellE)).
  { unfold H. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  split; [exact fixed|].
  assert (comparison : derivable Σ (j_tm (frame ++ Γ) body_beta
    (eqm (var 5) (wk 6 C) (thenm (var 5) (wk 6 B) (wk 6 C) operation (wk 6 pi)) coordinate))).
  { change (wk 6 B) with (gen (wk_sg 6 H) 0).
    change (derivable Σ (j_tm (frame ++ Γ) operation (mapT (var 5) (gen (wk_sg 6 H) 0)))) in fixed.
    unfold body_beta, C, pi, coordinate.
    change (wk 6 (gen H (if first then 1 else 2))) with (gen (wk_sg 6 H) (if first then 1 else 2)).
    rewrite Hw in fixed |- *.
    replace (wk 6 (if first then V else E)) with (if first then wk 6 V else wk 6 E) by (destruct first; reflexivity).
    replace (if first then var 4 else thenm (var 5) (wk 6 U) (wk 6 E) (var 3) (wk 6 e))
      with (if first then var 4 else
        thenm (var 5) (gen (pull_sg (wk 6 E) (wk 6 S) (wk 6 X) (wk 6 p) (wk 6 t)) 0) (wk 6 E) (var 3)
          (gen (pull_sg (wk 6 E) (wk 6 S) (wk 6 X) (wk 6 p) (wk 6 t)) 1))
      by (unfold U, e, P; rewrite !SourceSubstitution.wk_as_sub, !generator_substitution;
          now rewrite <- !SourceSubstitution.wk_as_sub).
    exact (beta_from_lift_typed Σ (frame ++ Γ) (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 V) (wk 6 uE) (wk 6 aE)
      (wk 6 ellE) (var 5) (var 4) _ _ _ _ registry Vw Ew fixed). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as formed.
  apply typed_cell_endpoints in formed as [_ coordinate_t].
  exact (conj coordinate_t comparison).
Qed.

Local Opaque thenm glue postc natural_last_map natural_last_map_equation.
Theorem chi_right_projection_coordinate_typed Σ Γ W h z m k r :
  definitions_ok Σ -> Projection.frame_typed v s E S X p t V u a ell uE aE ellE src dst cmp Σ Γ ->
  derivable Σ (j_args Γ [r;k;m;z;h;W] frame) ->
  derivable Σ (j_tm Γ (chi_right_projection_coordinate W h z m k r) (chi_right_projection_coordinate_type W h z m k r)).
Proof.
  intros registry typed supplied.
  pose proof (projected_right_cone_naturality_typed v s E S X p t V u a ell uE aE ellE src dst cmp
    Σ Γ W h z m k r registry typed supplied) as nat.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry nat)) as nat_type.
  apply typed_cell_endpoints in nat_type as [_ lifted].
  destruct typed as (Et & St & Xt & pt & tt & Vt & ut & atype & ellt & uEt & aEt & ellEt & srct & dstt & cmpt).
  pose proof (pull_typed Σ Γ E S X p t registry Et St Xt pt tt) as Ut.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt _].
  destruct (chi_right_structure Σ Γ v s U S q V u a ell registry Ut St qt Vt ut atype ellt) as [signed _].
  destruct (chi_right_structure Σ Γ v s E X p V uE aE ellE registry Et Xt pt Vt uEt aEt ellEt) as [target_signed _].
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as context.
  destruct (relative_beta_typed Σ Γ registry ltac:(repeat split; assumption) context) as (F_t & G_t & beta_t).
  pose proof (beta_from_lift_typed Σ Γ E X p V uE aE ellE W h (thenm W U E z e) _ _ _
    registry Vt Et lifted) as at_beta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry at_beta)) as beta_type.
  apply typed_cell_endpoints in beta_type as [_ point_coordinate].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry lifted))) as (_ & Bt & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (pit : derivable Σ (j_tm Γ pi (mapT B C))).
  { unfold pi, C. destruct first.
    - exact (right_coordinate_typed v s E X p V uE aE ellE Σ Γ target_signed).
    - pose proof (generated_structure_typed Σ Γ Last (entries H) target_signed) as generated.
      assert (H_anatomy : Sg Last (entries H) = H) by (unfold H; rewrite right_cone_shape; reflexivity).
      rewrite H_anatomy in generated.
      assert (H_rows : gens H = [gen H 5;gen H 4;gen H 3;gen H 2;gen H 1;gen H 0]).
      { unfold gens, H. rewrite (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths _ _ _ _ _ _ _ _ _)).
        reflexivity. }
      rewrite H_rows in generated.
      destruct (read_right_cone Σ Γ v s E X p V uE aE ellE B (gen H 1) (gen H 2) (gen H 3)
        (gen H 4) (gen H 5) generated) as [left _].
      exact (Logic.proj1 (Logic.proj2 (Logic.proj2
        (read_left_cone Σ Γ v s E V uE B (gen H 1) (gen H 2) (gen H 3) left)))). }
  destruct (right_cone_carrier_shape v s U S q V u a ell) as [shape _].
  destruct (ChiRightRestrictionNaturality.right_cone_widths v s U S q V u a ell) as [width mor].
  set (args := [r;k;m;z;h;W]).
  pose proof (last_relative_map_equation_naturality_typed (firstn 5 (entries R)) Σ Γ args B C pi
    operation coordinate body_beta registry) as natural.
  fold R in shape, width, mor.
  cbv zeta in natural. rewrite shape, width, mor in natural.
  assert (point_F : derivable Σ (j_tm Γ (operation[! args]) (mapT W B))).
  { unfold args, operation. rewrite Projection.body_at. exact lifted. }
  assert (point_G : derivable Σ (j_tm Γ (coordinate[! args]) (mapT W C))).
  { unfold args. rewrite coordinate_at. unfold at_coordinate, C. destruct first; exact point_coordinate. }
  specialize (natural (right_cone_operations v s U S q V u a ell) signed supplied Bt Ct pit point_F point_G F_t G_t beta_t).
  assert (known : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]) by (unfold gens; now rewrite width).
  rewrite known in natural. unfold args, operation in natural.
  rewrite !Projection.body_at, !coordinate_at, !beta_at in natural.
  unfold chi_right_projection_coordinate_type, projected_natural, projected_right_cone_naturality.
  cbv zeta. rewrite known. exact natural.
Qed.

Local Definition original_coordinate W h z m k r :=
  if first then right_coordinate_beta v s U S q V u a ell W h z m k r
  else post_chi_coordinate W (gen R 0) U E (lft R [r;k;m;z;h;W] 0) (gen R 2) e z
    (right_total_beta v s U S q V u a ell W h z m k r).
Local Definition natural_coordinate W h z m k r :=
  natural_last_map R [r;k;m;z;h;W] (gens R) (lifts R [r;k;m;z;h;W] 6) C coordinate.

Definition chi_right_projection_coordinate_normalized W h z m k r :=
  if first then chi_right_projection_coordinate W h z m k r
  else relative_coordinate_change W (gen R 0) B C (lft R [r;k;m;z;h;W] 0) pi
    (point W h z m k r) (point (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (at_coordinate W h z) (at_coordinate (gen R 0) (gen R 1) (gen R 2))
    (beta W h z m k r) (beta (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (projected_natural W h z m k r) (natural_coordinate W h z m k r) (original_coordinate W h z m k r)
    (chi_right_projection_coordinate W h z m k r)
    (chi_right_projection_postcomposition v s U S q V u a ell W E e h z m k r false).

Definition chi_right_projection_coordinate_normalized_type W h z m k r :=
  relative_map_equation_naturality_type W (gen R 0) B C (lft R [r;k;m;z;h;W] 0) pi
    (point W h z m k r) (point (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (at_coordinate W h z) (at_coordinate (gen R 0) (gen R 1) (gen R 2))
    (beta W h z m k r) (beta (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (projected_natural W h z m k r) (original_coordinate W h z m k r).

Theorem chi_right_projection_coordinate_normalized_typed Σ Γ W h z m k r :
  definitions_ok Σ -> Projection.frame_typed v s E S X p t V u a ell uE aE ellE src dst cmp Σ Γ ->
  derivable Σ (j_args Γ [r;k;m;z;h;W] frame) ->
  derivable Σ (j_tm Γ (chi_right_projection_coordinate_normalized W h z m k r)
    (chi_right_projection_coordinate_normalized_type W h z m k r)).
Proof.
  intros registry typed supplied.
  pose proof (chi_right_projection_coordinate_typed Σ Γ W h z m k r registry typed supplied) as natural.
  unfold chi_right_projection_coordinate_normalized, chi_right_projection_coordinate_normalized_type.
  unfold chi_right_projection_coordinate_type in natural.
  unfold original_coordinate, natural_coordinate, C, pi, at_coordinate, coordinate in *.
  destruct first; [exact natural|].
  destruct typed as (Et & St & Xt & pt & tt & Vt & ut & atype & ellt & _).
  pose proof (pull_typed Σ Γ E S X p t registry Et St Xt pt tt) as Ut.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt _].
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry Et St Xt pt tt) as et.
  destruct (chi_right_structure Σ Γ v s U S q V u a ell registry Ut St qt Vt ut atype ellt) as [signed _].
  destruct (read_right_cone Σ Γ v s U S q V u a ell W h z m k r supplied) as [left _].
  destruct (read_left_cone Σ Γ v s U V u W h z m left) as (Wt & _).
  pose proof (chi_right_projection_postcomposition_typed v s U S q V u a ell W E e h z m k r false
    Σ Γ registry signed Ut Et et supplied) as posted.
  exact (relative_coordinate_change_typed W (gen R 0) B E (lft R [r;k;m;z;h;W] 0) (gen H 2)
    (point W h z m k r) (point (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (thenm W U E z e) (thenm (gen R 0) U E (gen R 2) e)
    (beta W h z m k r) (beta (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5))
    (projected_natural W h z m k r) _ _ _ _
    Σ Γ registry Wt Et natural posted).
Qed.
End Coordinate.
