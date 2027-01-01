(* The natural target projection agrees with the supplied comma coordinate (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaCoordinateNaturality ContractionReflexivityTyping EqualityTelescopeFormation FullStarCommaCoordinateUnit
  MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping
  PullbackConeComparison RenamingSound ResultTypeFormation RuleWidths.
From CaTTExp.Derived Require Import ChiForwardNaturality FullStarCommaCoordinateFrame FullStarCommaCoordinateMotive
  FullStarCommaCoordinateSpan FullStarTransportNaturality LastMapNaturality LastMorphismFrameComputation.
Import ListNotations.

Local Lemma four_components (args : list tm) :
  length args = 4 -> args = map (fun i => nth i args (var 0)) [0;1;2;3].
Proof. destruct args as [|a [|b [|c [|d [|e args]]]]]; now inversion 1. Qed.

Theorem full_star_comma_coordinate_naturality_typed Σ Γ v s E X p W e x arrow V f y psi k i j m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in
  let σ := [arrow;x;e;W] in let τ := [psi;y;f;V] in let h := [m;j;i;k] in
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ τ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ h (mor_ctx J σ τ (one_mor Last (entries J) σ))) ->
  let n := natural_last_map J σ τ h X (var 1) in
  let P := part_at J σ 2 in let args := [i;k;f;V] in let yk := thenm W V X k y in
  let c := span (mH W X) (carried_ P args) yk x j (drop_ P args) in
  derivable Σ (j_tm Γ (comma_coordinate_naturality v s E X p σ τ h) (eqq W X yk x n c)).
Proof.
  intros checked E_type X_type p_type J σ τ h source target morphism n P args yk c.
  set (frame := morphism_frame J σ).
  set (center := one_mor Last (entries J) σ).
  set (map_motive := LastMapNaturalitySyntax.natural_map_type J σ X (var 1)).
  set (unit := unit_l W X x).
  set (motive := CommaCoordinateNaturality.coordinate_motive J X σ).
  set (point := CommaCoordinateNaturality.coordinate_point J X σ).
  assert (size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (direction : dir_of J = Last) by (unfold J; destruct v, s; reflexivity).
  assert (size_pos : 0 < sg_size J) by (rewrite size; lia).
  assert (mors_pos : 0 < sg_mor J) by (rewrite mors; lia).
  assert (σ_width : length σ = sg_size J) by (now rewrite size).
  assert (width_center : length center = 4).
  { unfold center. rewrite one_mor_length. exact mors. }
  destruct (full_star_comma_naturality_frame Σ Γ v s E X p σ τ h checked E_type X_type p_type
    source target morphism) as (contract & actual & identity & W_type & frame_V & frame_k & _).
  pose proof (term_context _ _ _ _ frame_V) as frame_type.
  change (derivable Σ (j_ctx (frame ++ Γ))) in frame_type.
  assert (width : length frame = 8) by (unfold frame; now rewrite morphism_frame_width, size, mors).
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ frame t A checked frame_type typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ E_type) as E8.
  pose proof (weaken _ _ X_type) as X8.
  pose proof (weaken _ _ p_type) as p8.
  change (derivable Σ (j_tm (frame ++ Γ) (wk 8 p) (mapT (wk 8 E) (wk 8 X)))) in p8.
  destruct (read_left_cone Σ Γ v s X E p W e x arrow source) as (_ & e_type & x_type & _).
  destruct (comma_morphism_frame_generic_arguments Σ Γ v s E X p σ checked E_type X_type p_type
    source frame_type) as (source8 & target8 & morphism8).
  pose proof (FullStarCommaCoordinateFrame.comma_signature_weaken 8 v s E X p) as frame_signature.
  fold J in frame_signature, source8, target8, morphism8.
  rewrite frame_signature in source8, target8, morphism8.
  destruct (read_left_cone Σ (frame ++ Γ) v s (wk 8 X) (wk 8 E) (wk 8 p)
    (var 7) (var 6) (var 5) (var 4) target8) as (_ & _ & target_y & _).
  pose proof (full_star_comma_coordinate_span_typed Σ (frame ++ Γ) v s (wk 8 E) (wk 8 X) (wk 8 p)
    (wk 8 W) (wk 8 e) (wk 8 x) (wk 8 arrow) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)
    checked E8 X8 p8 source8 target8 morphism8) as span8.
  cbv zeta in span8. rewrite <- frame_signature in span8.
  assert (first_identity : LastMapNaturalitySyntax.first_morphism J (one_mor (dir_of J) (entries J) σ) =
    id_ob (LastMapNaturalitySyntax.first_structure J σ)).
  { unfold LastMapNaturalitySyntax.first_morphism, LastMapNaturalitySyntax.first_structure.
    rewrite size, mors, direction. exact identity. }
  pose proof (LastMapNaturality.natural_last_map_rules_typed Σ Γ J σ X (var 1)
    checked size_pos mors_pos contract σ_width first_identity W_type X_type x_type) as rules.
  cbv zeta in rules. unfold LastMapNaturalitySyntax.natural_width in rules.
  rewrite size, mors in rules.
  destruct (rules frame_V frame_k target_y) as [beta _].
  pose proof (morphism_contraction_in_frame_typed Σ Γ J σ map_motive unit
    checked contract frame_type beta) as natural8.
  pose proof (comma_coordinate_frame_natural v s E X p W e x arrow) as exact_frame.
  cbv zeta in exact_frame. fold J σ map_motive unit in exact_frame.
  rewrite <- exact_frame in natural8.
  assert (formed : derivable Σ (j_ty (frame ++ Γ) motive)).
  { unfold motive, CommaCoordinateNaturality.coordinate_motive. cbv zeta.
    change (nth 3 σ (var 0)) with W. change (nth 1 σ (var 0)) with x.
    apply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked span8)).
    - exact natural8.
    - exact span8. }
  assert (guard : displayed_natural J motive no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies (sg_mor J) ++ entries J))) [wk 8 W]).
      rewrite total_entry_size_app, morphism_dummies_width.
      change (total entry_size (entries J)) with (sg_size J). rewrite mors, size.
      constructor; [now exists W|constructor].
    - change (cov (dummies (sg_mor J) ++ entries J) [] None (wk 8 X)).
      apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width.
      change (total entry_size (entries J)) with (sg_size J). rewrite mors, size. now exists X. }
  assert (center_shape : morphism_point J σ = center ++ σ) by (unfold morphism_point; now rewrite direction).
  assert (point_type : derivable Σ (j_tm Γ point (motive[^ morphism_point J σ]))).
  { set (q0 := nth 0 center (var 0)). set (q1 := nth 1 center (var 0)).
    set (q2 := nth 2 center (var 0)). set (q3 := nth 3 center (var 0)).
    assert (center_components : center = [q0;q1;q2;q3]) by apply (four_components center width_center).
    change (q3 = id_ob W) in identity.
    assert (point_instance : (motive[^ center ++ σ]) =
      eqq W X (thenm W W X (id_ob W) x) x (natural_last_map J σ σ center X (var 1))
        (span (mH W X) (carried_ P (skipn 2 center ++ skipn 2 σ)) (thenm W W X (id_ob W) x) x
          q1 (drop_ P (skipn 2 center ++ skipn 2 σ)))).
    { pose proof (comma_coordinate_motive_instance v s E X p W e x arrow W e x arrow q3 q2 q1 q0) as instance.
      cbv zeta in instance. fold J σ motive P in instance.
      assert (unit_args : [q2;q3;e;W] = skipn 2 center ++ skipn 2 σ).
      { rewrite center_components at 1. reflexivity. }
      rewrite unit_args in instance.
      rewrite <- center_components in instance.
      now rewrite identity in instance. }
    rewrite center_shape, point_instance.
    pose proof (natural_last_map_identity_computation_typed Σ Γ J σ X (var 1)
      checked size_pos mors_pos contract σ_width first_identity W_type X_type x_type) as beta_normal.
    cbv zeta in beta_normal. unfold LastMapNaturalitySyntax.natural_width in beta_normal.
    rewrite size, mors in beta_normal.
    specialize (beta_normal frame_V frame_k target_y).
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked beta_normal))) as (_ & left_type & unit_type & _).
    pose proof (full_star_comma_coordinate_unit_typed Σ Γ v s E X p W e x arrow
      checked E_type X_type W_type e_type x_type) as ordinary_beta.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked ordinary_beta))) as (_ & _ & right_type & _).
    pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type
      (object_identity_typed Σ Γ W W_type) x_type) as id_x_type.
    pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X (thenm W W X (id_ob W) x) x
      _ unit _ _ _ W_type X_type id_x_type x_type left_type unit_type right_type beta_normal ordinary_beta) as pasted.
    unfold point, CommaCoordinateNaturality.coordinate_point.
    unfold natural_last_map_identity in pasted. now rewrite direction in pasted. }
  destruct (ordinary_morphism_contraction_rules Σ Γ J σ motive point contract formed guard point_type)
    as [_ apply_contraction].
  pose proof (apply_contraction (h ++ τ) actual) as instance.
  pose proof (comma_coordinate_motive_instance v s E X p W e x arrow V f y psi k i j m) as shape.
  cbv zeta in shape. fold J σ τ h motive P args yk n c in shape. rewrite shape in instance.
  exact instance.
Qed.
