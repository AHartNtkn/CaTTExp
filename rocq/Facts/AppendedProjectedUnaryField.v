(* Append an ordinary unary field and its prescribed comparison over a projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedOverFormation ConeSubstitution FirstSignatureFieldAppend OrdinaryProjectedCarrier PartSourceArity
  PlacesAmbientSyntax ProjectionSubstitution RelativePlaceLookup RenamingSyntax SourceSubstitution.
Import ListNotations.

Definition append_projected_unary_field es A w :=
  over (wk 1 w) :: field A [Some (length es)] :: es.

Lemma projection_under_unary_field es A R i B p :
  proj_of es i = Some (p, B) ->
  proj_of (field A R :: es) (S i) = Some (wk 1 p, wk 1 B).
Proof.
  intros found.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ found)
    as (before & target & earlier & -> & -> & -> & ->).
  change (field A R :: before ++ proj target :: carrier :: earlier)
    with ((field A R :: before) ++ proj target :: carrier :: earlier).
  rewrite ProjectionSubstitution.projection_at_carrier.
  cbn [total entry_size]. rewrite wk_add.
  replace (1 + total entry_size before + 1 - 1) with (1 + (total entry_size before + 1 - 1)) by lia.
  reflexivity.
Qed.

Lemma projection_targets_carrier es i p B :
  proj_of es i = Some (p,B) -> carrier_at es i.
Proof.
  intros projection.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ projection)
    as (before & target & earlier & -> & -> & _ & _).
  replace (before ++ proj target :: carrier :: earlier) with ((before ++ [proj target]) ++ carrier :: earlier)
    by now rewrite <- app_assoc.
  replace (total entry_size before + 1) with (total entry_size (before ++ [proj target]))
    by (rewrite total_entry_size_app; reflexivity).
  apply carrier_at_prefix.
Qed.

Lemma projected_unary_carrier_covariance es i B p :
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p, B) ->
  cov es [] None (var i) /\ cov es [] None B.
Proof.
  intros placement projection. split.
  - apply cov_carrier, RelativePlaceLookup.carrier_is_place.
    exact (projection_targets_carrier es i p B projection).
  - apply cov_fixed, fixed_over. rewrite app_nil_r.
    inversion placement; subst.
    eapply (BasedOverFormation.declared_projection_target_ambient FirstOnly None es i p B);
      [assumption|exact projection].
Qed.

Local Lemma unary_field_target A W i :
  of_maps A -> base_type A = ([W], var i) -> target_of A = i.
Proof. unfold target_of, output. intros maps shape. now rewrite map_type_base, shape by exact maps. Qed.

Lemma append_projected_unary_field_context es A W i B p w :
  of_maps A -> base_type A = ([W], var i) ->
  proj_of es i = Some (p,B) ->
  let posted := followed A B p in
  sg_ctx (append_projected_unary_field es A w) =
    eqT (ty_of (hom_of posted)) (term posted) (wk 1 w) :: A :: sg_ctx es.
Proof.
  intros maps shape projection posted.
  assert (target : target_of (wk_ty 1 A) = S i).
  { apply (unary_field_target _ (wk 1 W)); unfold wk_ty; rewrite ren_ty_as_sub.
    - now apply of_maps_substitution.
    - rewrite base_type_substitution, shape by exact maps.
      change (([sub (fun j => var (1+j)) W], var (S i)) = ([wk 1 W], var (S i))).
      now rewrite <- wk_as_sub. }
  unfold append_projected_unary_field, posted, followed.
  cbn [sg_ctx part_ty declared entry_size map rev seq app].
  rewrite target, (projection_under_unary_field es A [Some (length es)] i B p projection).
  reflexivity.
Qed.

Theorem append_projected_unary_field_formed Sigma Gamma es A W i B p w :
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  cov es [] None W ->
  of_maps A -> base_type A = ([W], var i) ->
  let F := sg_ctx es ++ Gamma in
  let posted := followed A B p in
  derivable Sigma (j_ty F A) ->
  derivable Sigma (j_ty (A :: F) (eqT (ty_of (hom_of posted)) (term posted) (wk 1 w))) ->
  first_signature_over Sigma Gamma (append_projected_unary_field es A w).
Proof.
  intros formed placed_prefix projection source maps shape F posted A_type over_type.
  pose proof (ordinary_projected_carrier_no_el es i p B placed_prefix projection) as no_el.
  assert (closed_prefix : closed es) by (inversion placed_prefix; subst; assumption).
  assert (target : target_of A = i) by exact (unary_field_target A W i maps shape).
  unfold append_projected_unary_field. apply first_signature_append_field_over; try assumption.
  - apply ok_field; try assumption.
    + rewrite shape. cbn [fst]. apply Forall2_cons; [|constructor].
      split; [apply Nat.le_refl|]. rewrite Nat.sub_diag. eexists. apply wk_zero.
    + rewrite shape. cbn [fst snd]. apply between_first; [reflexivity| |].
      * rewrite app_nil_r. now constructor.
      * exact (projection_targets_carrier es i p B projection).
    + rewrite target. contradiction.
  - apply ok_over; [discriminate|now rewrite target, projection|eexists; reflexivity].
  - cbn [closed]. now rewrite target.
  - change (derivable Sigma (j_ctx (sg_ctx (append_projected_unary_field es A w) ++ Gamma))).
    rewrite (append_projected_unary_field_context es A W i B p w maps shape projection).
    eapply derive; [apply r_ext|constructor; [exact over_type|constructor]].
Qed.
