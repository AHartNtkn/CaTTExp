(* Append an ordinary unary field and its prescribed comparison over a projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedOverFormation ConeSubstitution FirstSignatureFieldAppend OrdinaryProjectedCarrier PartSourceArity
  PlacesAmbientSyntax PostcompositionSubstitution ProjectionSubstitution RelativePlaceLookup RenamingSyntax SourceSubstitution Substitution SubstitutionJudgment.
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

Lemma projection_under_appended_unary_field es A w i B p :
  proj_of es i = Some (p, B) ->
  proj_of (append_projected_unary_field es A w) (2 + i) = Some (wk 2 p, wk 2 B).
Proof.
  intros found.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ found)
    as (before & target & earlier & -> & -> & -> & ->).
  unfold append_projected_unary_field.
  change (over (wk 1 w) :: field A [Some (length (before ++ proj target :: carrier :: earlier))] ::
      before ++ proj target :: carrier :: earlier)
    with ((over (wk 1 w) :: field A [Some (length (before ++ proj target :: carrier :: earlier))] ::
      before) ++ proj target :: carrier :: earlier).
  rewrite ProjectionSubstitution.projection_at_carrier.
  cbn [total entry_size]. rewrite wk_add.
  replace (1 + (1 + total entry_size before) + 1 - 1) with (2 + (total entry_size before + 1 - 1)) by lia.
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

Local Lemma appended_unary_field_placement es A W i B p w :
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  cov es [] None W -> of_maps A -> base_type A = ([W], var i) ->
  entry_ok FirstOnly [] [] None es (field A [Some (length es)]) /\
  entry_ok FirstOnly [] [] None (field A [Some (length es)] :: es) (over (wk 1 w)) /\
  closed (append_projected_unary_field es A w).
Proof.
  intros placed_prefix projection source maps shape.
  pose proof (ordinary_projected_carrier_no_el es i p B placed_prefix projection) as no_el.
  assert (closed_prefix : closed es) by (inversion placed_prefix; subst; assumption).
  assert (target : target_of A = i) by exact (unary_field_target A W i maps shape).
  repeat split.
  - apply ok_field; try assumption.
    + rewrite shape. cbn [fst]. apply Forall2_cons; [|constructor].
      split; [apply Nat.le_refl|]. rewrite Nat.sub_diag. eexists. apply wk_zero.
    + rewrite shape. cbn [fst snd]. apply between_first; [reflexivity| |].
      * rewrite app_nil_r. now constructor.
      * exact (projection_targets_carrier es i p B projection).
    + rewrite target. contradiction.
  - apply ok_over; [discriminate|now rewrite target, projection|eexists; reflexivity].
  - unfold append_projected_unary_field. cbn [closed]. now rewrite target.
Qed.

Lemma append_projected_unary_field_placed es A W i B p w :
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  cov es [] None W -> of_maps A -> base_type A = ([W], var i) ->
  placed FirstOnly [] [] None (Sg First (append_projected_unary_field es A w)).
Proof.
  intros prior projection source maps shape.
  destruct (appended_unary_field_placement es A W i B p w prior projection source maps shape)
    as [field_place [over_place closed_appended]].
  inversion prior; subst.
  apply placed_sg.
  - apply more_entries; [apply more_entries; assumption | exact over_place].
  - constructor; [constructor|]. constructor; [constructor|assumption].
  - exact closed_appended.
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
  destruct (appended_unary_field_placement es A W i B p w placed_prefix projection source maps shape)
    as [field_place [over_place closed_appended]].
  unfold append_projected_unary_field. apply first_signature_append_field_over; try assumption.
  change (derivable Sigma (j_ctx (sg_ctx (append_projected_unary_field es A w) ++ Gamma))).
    rewrite (append_projected_unary_field_context es A W i B p w maps shape projection).
    eapply derive; [apply r_ext|constructor; [exact over_type|constructor]].
Qed.

Theorem append_projected_unary_field_arguments_iff Sigma Gamma es A W i B p w args e r :
  proj_of es i = Some (p,B) ->
  of_maps A -> base_type A = ([W],var i) ->
  let rho := at_ args in
  let A0 := sub_ty rho A in
  let c := postc (Cel (view A0) e) (sub rho B) (sub rho p) in
  derivable Sigma (j_args Gamma (r :: e :: args)
    (sg_ctx (append_projected_unary_field es A w))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e A0) /\
  derivable Sigma (j_tm Gamma r (eqT (ty_of (hom_of c)) (term c) (sub rho w))).
Proof.
  intros projection maps shape rho A0 c.
  rewrite (append_projected_unary_field_context es A W i B p w maps shape projection).
  cbv zeta. rewrite !arguments_ext_iff, subst_eqT, <- ty_of_substitution.
  set (delta := at_ (e :: args)).
  set (posted := followed A B p).
  assert (drop : forall t, sub delta (wk 1 t) = sub rho t).
  { intro t. rewrite wk_as_sub. apply sub_tm_comp. intro j; reflexivity. }
  assert (drop_ty : sub_ty delta (wk_ty 1 A) = A0).
  { unfold wk_ty,A0. rewrite ren_ty_as_sub. apply sub_ty_comp. intro j; reflexivity. }
  assert (based : base_of (view (wk_ty 1 A)) <> None).
  { apply PostcompositionSubstitution.maps_have_base.
    unfold wk_ty. rewrite ren_ty_as_sub. now apply of_maps_substitution. }
  assert (comp : sub_cel delta posted = c).
  { unfold posted,followed,c. rewrite postc_substitution by exact based.
    rewrite <- view_substitution, drop_ty, !drop. reflexivity. }
  change ((derivable Sigma (j_args Gamma args (sg_ctx es)) /\
    derivable Sigma (j_tm Gamma e A0)) /\
    derivable Sigma (j_tm Gamma r (eqT
      (ty_of (hom_of (sub_cel delta posted))) (term (sub_cel delta posted)) (sub delta (wk 1 w)))) <->
    derivable Sigma (j_args Gamma args (sg_ctx es)) /\
    derivable Sigma (j_tm Gamma e A0) /\
    derivable Sigma (j_tm Gamma r (eqT (ty_of (hom_of c)) (term c) (sub rho w)))).
  rewrite comp,drop. tauto.
Qed.
