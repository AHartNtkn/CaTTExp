(* Substitution through postcomposition by a single map. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ConeSubstitution CompositionSubstitution NamedTermSubstitution
  PlacesAmbientSyntax RenamingSyntax SourceSubstitution WhiskSubstitution.

Local Definition unary_post C q := Some (Post [] [] C q).

Local Lemma flat_ins_without_plugs Xs : flat_ins Xs [] = Xs.
Proof. now destruct Xs. Qed.

Local Lemma unary_post_hom_substitution f H C q up up' :
  (forall i t, sub f (up i t) = up' i (sub f t)) ->
  sub_hom f (whisk_hom up [] (unary_post C q) H) =
    whisk_hom up' [] (unary_post (sub f C) (sub f q)) (sub_hom f H).
Proof.
  intro recurse.
  unfold whisk_hom, unary_post.
  cbn [left_ins right_ins new_out length app].
  rewrite !firstn_nil, !flat_ins_without_plugs, !app_nil_r, subst_hom_inputs, subst_hom_dim.
  unfold sub_hom at 1.
  cbn [sub_hom base_of gap_of faces option_map].
  assert (gap : length (firstn (gap_of H) (sub_args f (inputs H))) =
    length (firstn (gap_of H) (inputs H))).
  { unfold sub_args. now rewrite firstn_map, length_map. }
  rewrite gap. f_equal.
  - destruct (faces H) as [|[[k t] u] rest]; reflexivity.
  - rewrite combine_map_right, !map_map. apply map_ext.
    intros [i [[k t] u]]. cbn. now rewrite !recurse.
Qed.

Local Lemma unary_post_fuel_substitution f fuel H t C q :
  base_of H <> None ->
  sub_cel f (whisk_ fuel [] (unary_post C q) (Cel H t)) =
  whisk_ fuel [] (unary_post (sub f C) (sub f q)) (Cel (sub_hom f H) (sub f t)).
Proof.
  revert H t. induction fuel as [|fuel IH]; intros H t based; [reflexivity|].
  cbn [unary_post whisk_ trivial forallb hom_of term].
  assert (mapped_faces : faces (sub_hom f H) =
    map (fun '(k, x, y) => (k, sub f x, sub f y)) (faces H)) by reflexivity.
  rewrite mapped_faces at 1.
  destruct (faces H) as [|[[k x] y] fs] eqn:faces_at_H.
  - change (sub_cel f (whisk_ fuel [Some (inputs H, t)] None (map_cel [output H] C q)) =
      whisk_ fuel [Some (inputs (sub_hom f H), sub f t)] None
        (map_cel [output (sub_hom f H)] (sub f C) (sub f q))).
    unfold map_cel. rewrite whisk_no_post_fuel_substitution by discriminate.
    rewrite subst_hom_inputs, WhiskSubstitution.subst_hom_output by exact based.
    reflexivity.
  - cbn [map plug_obs plug_maps left_ins right_ins new_out post_map length app hom_of term].
    apply (f_equal2 Cel).
    + apply unary_post_hom_substitution.
      intros i u.
      pose proof (f_equal term (IH (upto i H) u based)) as equation.
      change (sub f (term (whisk_ fuel [] (unary_post C q) (Cel (upto i H) u))) =
        term (whisk_ fuel [] (unary_post (sub f C) (sub f q))
          (Cel (sub_hom f (upto i H)) (sub f u)))) in equation.
      now rewrite subst_hom_upto in equation.
    + cbn [sub_cel term unary_post trivial forallb andb plug_ob_args plug_map_args].
      rewrite subst_gencoh, input_length_substitution, subst_hom_inputs, WhiskSubstitution.subst_hom_output by exact based.
      rewrite !ConeSubstitution.generic_substitution.
      rewrite (WhiskSubstitution.indexed_face_kinds_substitution f H
        (fun i k => (k, var (S (S (length (inputs H)) + 0 + 0 + 1) + 2 * i),
                         var (S (S (length (inputs H)) + 0 + 0 + 1) + 2 * i + 1)))).
      rewrite subst_hom_dim, WhiskSubstitution.sub_face_args, !NamedTermSubstitution.subst_args_app.
      rewrite faces_at_H. f_equal.
      cbn [plug_ob_args plug_map_args flat_map app sub_args map]. now rewrite map_app.
Qed.

Theorem postc_substitution f H t C q :
  base_of H <> None ->
  sub_cel f (postc (Cel H t) C q) =
  postc (Cel (sub_hom f H) (sub f t)) (sub f C) (sub f q).
Proof.
  intros based. unfold postc, whisk. cbn [hom_of].
  rewrite subst_hom_dim. now apply unary_post_fuel_substitution.
Qed.

Local Lemma maps_have_base A : of_maps A -> base_of (view A) <> None.
Proof. induction A; [contradiction|intros _ same; discriminate|exact IHA]. Qed.

Lemma followed_ambient_substitution f A C q :
  of_maps A ->
  sub_cel (up_sub 1 f) (followed A C q) = followed (sub_ty f A) (sub f C) (sub f q).
Proof.
  intros maps.
  unfold followed. rewrite postc_substitution.
  - rewrite <- view_substitution, subst_wk_ty, !sub_wk_ambient. reflexivity.
  - apply maps_have_base. unfold wk_ty. rewrite ren_ty_as_sub. now apply of_maps_substitution.
Qed.

Lemma based_substitution f H w q o :
  sub f (based H w q o) = based (sub_hom f H) (sub f w) (sub f q) (sub f o).
Proof.
  unfold based. rewrite subst_gencoh, ConeSubstitution.generic_ctx_substitution,
    ConeSubstitution.generic_substitution, ConeSubstitution.shape_size_substitution,
    input_length_substitution, ConeSubstitution.shape_args_substitution.
  rewrite NamedTermSubstitution.subst_args_app. reflexivity.
Qed.

Lemma right_base_ambient_substitution f A C q' q w :
  of_maps A ->
  right_base A C q' q w ->
  right_base (sub_ty f A) (sub f C) (sub f q') (sub f q) (sub (up_sub 1 f) w).
Proof.
  intros maps right.
  destruct A as [|Xs Z|k g A t u]; [contradiction| |].
  - cbn [right_base] in right. subst w.
    change (sub (up_sub 1 f) (wk 1 q) = wk 1 (sub f q)). apply sub_wk_ambient.
  - destruct right as (w' & o & ->).
    exists (sub (up_sub 1 f) w'), (sub (up_sub 1 f) o).
    rewrite based_substitution, sub_wk_ambient.
    pose proof (f_equal hom_of (followed_ambient_substitution f (cell k g A t u) C q' maps)) as same.
    change (sub_hom (up_sub 1 f) (hom_of (followed (cell k g A t u) C q')) =
      hom_of (followed (sub_ty f (cell k g A t u)) (sub f C) (sub f q'))) in same.
    now rewrite same.
Qed.
