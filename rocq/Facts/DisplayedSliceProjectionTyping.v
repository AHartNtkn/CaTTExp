(* The type of the source projection in a displayed slice comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CarrierProjectionStep GenericTemplateInstantiation NamedScope PartSourceArity ReflexivityTemplate
  PlacesAmbientCarrierWitness PlacesAmbientSyntax ProjectionSubstitution RuleWidths SignatureProjectionTyping SignatureScope
  SourceMap SourceSubstitution StructureSourceWeakening SubstitutionJudgment TypedRenaming WeakeningReflection.
Import ListNotations.

Local Lemma drop_template_arguments Σ Γ tail :
  forall xs i args cont,
    length xs = length tail ->
    derivable Σ (j_args Γ (xs ++ args) (tel_ctx_from i tail cont)) ->
    derivable Σ (j_args Γ args cont).
Proof.
  induction tail as [|T tail IH] using rev_ind; intros xs i args cont length_eq typed.
  - destruct xs; [exact typed|discriminate].
  - destruct xs as [|x xs]; rewrite length_app in length_eq; cbn [length] in length_eq; [lia|].
    rewrite ReflexivityTemplate.tel_ctx_from_app in typed. cbn [tel_ctx_from app] in typed.
    apply arguments_ext_iff in typed as [older _].
    exact (IH xs i args cont ltac:(lia) older).
Qed.

Local Lemma template_argument_from_list Σ Γ prefix A tail args q rest :
  length rest = length tail ->
  derivable Σ (j_args Γ (rev (args ++ q :: rest)) (tel_ctx (prefix ++ A :: tail))) ->
  derivable Σ (j_tm Γ q ((lower_ty (length prefix) A)[^ rev args])).
Proof.
  intros same typed.
  rewrite rev_app_distr in typed. cbn [rev] in typed. rewrite <- app_assoc in typed.
  rewrite tel_ctx_app in typed. cbn [app tel_ctx_from] in typed.
  pose proof (drop_template_arguments Σ Γ tail (rev rest) _ _ _
    ltac:(now rewrite length_rev) typed) as marked.
  exact (Logic.proj2 (Logic.proj1 (arguments_ext_iff _ _ _ _ _ _) marked)).
Qed.

Local Lemma template_argument_type Σ Γ prefix A tail args q rest Result T :
  length rest = length tail ->
  derivable Σ (j_tm Γ (gencoh (prefix ++ A :: tail) Result (args ++ q :: rest)) T) ->
  derivable Σ (j_tm Γ q ((lower_ty (length prefix) A)[^ rev args])).
Proof.
  intros same typed. apply template_argument_from_list with (tail := tail) (rest := rest).
  - exact same.
  - exact (SignatureProjectionTyping.typed_coherence_arguments _ _ _ _ _ _ typed).
Qed.

Local Lemma shape_level_inputs Xs C tail :
  sub_args (template_level_instance (Xs ++ C :: tail)) (vs 0 (length Xs)) = Xs.
Proof.
  unfold sub_args, vs. rewrite map_map.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq.
  - intros i inside. rewrite length_map, length_seq in inside.
    change (nth i
      (map (fun j => template_level_instance (Xs ++ C :: tail) j) (seq 0 (length Xs))) (var 0)
      = nth i Xs (var 0)).
    rewrite (@nth_indep _ _ _ _ (template_level_instance (Xs ++ C :: tail) 0)).
    + rewrite map_nth, seq_nth by exact inside. cbn [Nat.add].
      apply template_level_argument. rewrite nth_error_app1 by exact inside.
      apply nth_error_nth', inside.
    + now rewrite length_map, length_seq.
Qed.

Local Lemma shape_level_output Xs C tail :
  template_level_instance (Xs ++ C :: tail) (length Xs) = C.
Proof.
  pose proof (template_level_extension Xs (C :: tail) 0 C eq_refl) as argument.
  now rewrite Nat.add_0_r in argument.
Qed.

Lemma typed_based_source_projection Σ Γ H w q o B Xs C :
  base_of H = Some (Xs, C) ->
  derivable Σ (j_tm Γ (based H w q o) B) ->
  derivable Σ (j_tm Γ q (maps Xs C)).
Proof.
  intros base typed. unfold based in typed.
  set (G := generic 0 H) in typed.
  set (B0 := base_ty (base_of G)) in typed.
  assert (same_args : shape_args H ++ [w; q; o] = (shape_args H ++ [w]) ++ q :: [o])
    by now rewrite <- app_assoc.
  assert (same_ctx : generic_ctx 0 H ++
      [ty_of G; B0; eqT B0 (var (S (length (inputs H)))) (var (S (shape_size H)))] =
    (generic_ctx 0 H ++ [ty_of G]) ++
      [B0; eqT B0 (var (S (length (inputs H)))) (var (S (shape_size H)))])
    by now rewrite <- app_assoc.
  rewrite same_args, same_ctx in typed.
  pose proof (template_argument_type Σ Γ (generic_ctx 0 H ++ [ty_of G]) B0
    [eqT B0 (var (S (length (inputs H)))) (var (S (shape_size H)))]
    (shape_args H ++ [w]) q [o] (ty_of G) B eq_refl typed) as check_q.
  assert (width : length (generic_ctx 0 H ++ [ty_of G]) = length (shape_args H ++ [w])).
  { rewrite !length_app, generic_ctx_length, (template_shape_args_length H). reflexivity. }
  rewrite width in check_q.
  rewrite template_lower_instance in check_q.
  destruct H as [base_ g fs]. cbn [base_of] in base. subst base_.
  assert (shape : shape_args (Hom (Some (Xs,C)) g fs) ++ [w] =
      Xs ++ C :: (face_args (Hom (Some (Xs,C)) g fs) ++ [w])).
  { unfold shape_args. cbn [base_of]. rewrite <- !app_assoc. reflexivity. }
  rewrite shape in check_q.
  change (derivable Σ (j_tm Γ q (maps
    (sub_args (template_level_instance (Xs ++ C :: (face_args (Hom (Some (Xs,C)) g fs) ++ [w])))
      (vs 0 (length Xs)))
    (template_level_instance (Xs ++ C :: (face_args (Hom (Some (Xs,C)) g fs) ++ [w]))
      (length Xs))))) in check_q.
  rewrite shape_level_inputs, shape_level_output in check_q. exact check_q.
Qed.

Local Lemma postc_base H t Z q Xs Y :
  base_of H = Some (Xs, Y) ->
  base_of (hom_of (postc (Cel H t) Z q)) = Some (Xs, Z).
Proof.
  intro base. rewrite PartSourceArity.postc_same_inputs.
  unfold inputs. now rewrite base.
Qed.

Local Lemma postc_projection_on_map Σ Γ Xs Y Z t q T :
  derivable Σ (j_tm Γ (term (postc (map_cel Xs Y t) Z q)) T) ->
  derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  intro typed.
  set (prefix := [star; star] ++ repeat star (length Xs) ++ [maps (vs 2 (length Xs)) (var 0)]).
  set (args := [Y; Z] ++ Xs ++ [t]).
  assert (visible : exists B, derivable Σ (j_tm Γ
    (gencoh (prefix ++ [maps [var 0] (var 1)]) B (args ++ [q])) T)).
  { unfold prefix, args.
    unfold postc, whisk, map_cel in typed.
    cbn [dim hom_of term faces Nat.add whisk_ trivial forallb andb inputs output left_ins right_ins new_out
         post_map length repeat plug_obs plug_maps base_of fst snd plug_ob_args plug_map_args app
         flat_map seq combine map generic ty_of base_ty fold_left gap_of face_args] in typed.
    lazymatch type of typed with
    | derivable _ (j_tm _ (gencoh ?D ?B ?s) _) =>
        exists B;
        replace (([star; star] ++ repeat star (length Xs) ++ [maps (vs 2 (length Xs)) (var 0)]) ++ [maps [var 0] (var 1)])
          with D by (cbn [app]; rewrite <- !app_assoc; now rewrite ?app_nil_r);
        replace (([Y; Z] ++ Xs ++ [t]) ++ [q]) with s by (cbn [app]; rewrite <- !app_assoc; rewrite ?app_nil_r; reflexivity);
        exact typed
    end. }
  destruct visible as [B exposed].
  pose proof (template_argument_type Σ Γ prefix (maps [var 0] (var 1)) [] args q [] B T eq_refl exposed)
    as typed_q.
  assert (width : length prefix = length args).
  { unfold prefix, args. now rewrite !length_app, repeat_length. }
  rewrite width, template_lower_instance in typed_q.
  assert (source : template_level_instance args 0 = Y)
    by (apply template_level_argument; reflexivity).
  assert (target : template_level_instance args 1 = Z)
    by (apply template_level_argument; reflexivity).
  change (derivable Σ (j_tm Γ q (maps [template_level_instance args 0]
    (template_level_instance args 1)))) in typed_q.
  now rewrite source, target in typed_q.
Qed.

Local Definition coherence_data t : option (list ty * list tm) :=
  match t with coh declarations _ args => Some (declarations, args) | _ => None end.

Local Lemma typed_coherence_data Σ Γ t B D args :
  coherence_data t = Some (D, args) ->
  derivable Σ (j_tm Γ t B) ->
  derivable Σ (j_args Γ args D).
Proof.
  destruct t; cbn [coherence_data]; try discriminate.
  intros [= <- <-] typed.
  exact (SignatureProjectionTyping.typed_coherence_arguments _ _ _ _ _ _ typed).
Qed.

Local Lemma postc_projection_on_higher_cell Σ Γ Xs Y g face other_faces Z t q T :
  let H := Hom (Some (Xs, Y)) g (face :: other_faces) in
  derivable Σ (j_tm Γ (term (postc (Cel H t) Z q)) T) ->
  derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  intros H typed.
  set (n := length Xs).
  set (prefix := repeat star (S n) ++ [star]).
  set (args := Xs ++ [Y; Z]).
  set (qA := maps [var n] (var (S n))).
  set (rest := face_args H ++ [t]).
  assert (joined : forall suffix, prefix ++ suffix = star :: repeat star n ++ star :: suffix).
  { intro suffix. unfold prefix. rewrite <- app_assoc. reflexivity. }
  assert (shown : exists tail, coherence_data (term (postc (Cel H t) Z q)) =
    Some (tel_ctx (prefix ++ qA :: tail), rev (args ++ q :: rest))).
  { subst H. unfold postc, whisk.
    cbn [dim hom_of term faces length Nat.add whisk_ trivial forallb andb inputs output left_ins right_ins
         new_out post_map repeat plug_obs plug_maps base_of fst snd plug_ob_args plug_map_args app
         coherence_data gencoh].
    lazymatch goal with
    | |- exists _, Some (tel_ctx (star :: (?objects ++ star :: ?map_type :: ?tail)), rev ?s) = _ =>
        assert (shape : forall suffix,
          star :: objects ++ star :: map_type :: suffix = prefix ++ qA :: suffix)
          by (intro suffix; rewrite joined; unfold qA, n;
              rewrite ?app_nil_r, ?Nat.add_0_r; reflexivity);
        assert (terms_shape : s = args ++ q :: rest)
          by (unfold args, rest; repeat rewrite <- app_assoc; rewrite ?app_nil_r; reflexivity);
        exists tail; rewrite <- (shape tail), <- terms_shape; reflexivity
    end. }
  destruct shown as [tail shape].
  pose proof (typed_coherence_data _ _ _ _ _ _ shape typed) as exposed.
  assert (width : length prefix = length args)
    by (unfold prefix, args, n; rewrite !length_app, repeat_length; cbn [length]; lia).
  assert (same : length rest = length tail).
  { pose proof (arguments_length _ _ _ _ exposed) as lengths.
    rewrite tel_ctx_length, length_rev, !length_app, width in lengths.
    cbn [length] in lengths. lia. }
  pose proof (template_argument_from_list Σ Γ prefix qA tail args q rest same exposed) as argument.
  rewrite width, template_lower_instance in argument.
  assert (source : template_level_instance args n = Y).
  { unfold args, n. pose proof (template_level_extension Xs [Y; Z] 0 Y eq_refl) as level.
    now rewrite Nat.add_0_r in level. }
  assert (target : template_level_instance args (S n) = Z).
  { unfold args, n. replace (S (length Xs)) with (length Xs + 1) by lia.
    exact (template_level_extension Xs [Y; Z] 1 Z eq_refl). }
  change (derivable Σ (j_tm Γ q (maps [template_level_instance args n]
    (template_level_instance args (S n))))) in argument.
  now rewrite source, target in argument.
Qed.

Lemma typed_postc_target_projection_exact Σ Γ H t Z q T Xs Y :
  base_of H = Some (Xs, Y) ->
  derivable Σ (j_tm Γ (term (postc (Cel H t) Z q)) T) ->
  derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  destruct H as [base g [|f fs]]; cbn [base_of]; intros -> typed.
  - exact (postc_projection_on_map Σ Γ Xs Y Z t q T typed).
  - exact (postc_projection_on_higher_cell Σ Γ Xs Y g f fs Z t q T typed).
Qed.

Local Lemma followed_input_base A Xs Y :
  of_maps A ->
  base_type A = (Xs, Y) ->
  base_of (view (wk_ty 1 A)) = Some (map (wk 1) Xs, wk 1 Y).
Proof.
  intros maps base.
  unfold wk_ty. rewrite MorphismAtomScope.renamed_hom_base, map_type_base by exact maps.
  now rewrite base.
Qed.

Local Lemma typed_right_base_source_exact Σ Γ A C q' q w Xs Y :
  of_maps A ->
  base_type A = (Xs, Y) ->
  right_base A C q' q w ->
  derivable Σ (j_tm Γ w (ty_of (last_gap (view (ty_of (hom_of (followed A C q'))))))) ->
  derivable Σ (j_tm Γ (wk 1 q) (maps (map (wk 1) Xs) (wk 1 C))).
Proof.
  intros has_maps base right typed.
  pose proof (followed_input_base A Xs Y has_maps base) as original.
  pose proof (postc_base (view (wk_ty 1 A)) (var 0) (wk 1 C) (wk 1 q') _ _ original)
    as projection_base.
  destruct A as [|inputs_ output_|k g A u v]; [contradiction| |].
  - cbn [right_base] in right. subst w.
    assert (no_faces : faces (hom_of (followed (maps inputs_ output_) C q')) = []).
    { unfold followed, postc, whisk.
      cbn [wk_ty ren_ty tr_ty view dim hom_of faces Nat.add whisk_ trivial forallb andb
        length repeat left_ins right_ins output new_out post_map app plug_obs plug_maps whisk_hom].
      reflexivity. }
    unfold ty_of in typed. rewrite no_faces in typed. cbn [fold_left] in typed.
    change (base_of (hom_of (followed (maps inputs_ output_) C q')) =
      Some (map (wk 1) Xs, wk 1 C)) in projection_base.
    rewrite projection_base in typed. exact typed.
  - destruct right as (w' & o & ->).
    set (H := hom_of (followed (cell k g A u v) C q')) in *.
    exact (typed_based_source_projection Σ Γ H (wk 1 w') (wk 1 q) (wk 1 o)
      (ty_of (last_gap (view (ty_of H)))) (map (wk 1) Xs) (wk 1 C) projection_base typed).
Qed.

Theorem typed_last_displayed_projections Σ Γ es A r r' Xs Y C q q' w :
  let c := followed A C q' in
  let Δ := sg_ctx es ++ Γ in
  definitions_ok Σ ->
  of_maps A ->
  base_type A = (Xs, Y) ->
  right_base A C q' q w ->
  derivable Σ (j_ctx
    (sg_ctx (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es) ++ Γ)) ->
  derivable Σ (j_tm Δ q (maps Xs C)) /\
  derivable Σ (j_tm Δ q' (maps [Y] C)).
Proof.
  intros c Δ checked has_maps base right formed.
  pose proof (displayed_field_derivation _ _ _ _ _ formed) as comparison.
  destruct (typed_comparison_endpoints _ _ _ _ _ comparison) as [left right_typed].
  split.
  - apply (strengthen_weakened_term Σ [A] Δ q (maps Xs C) checked).
    exact (typed_right_base_source_exact Σ (A :: Δ) A C q' q w Xs Y has_maps base right right_typed).
  - apply (strengthen_weakened_term Σ [A] Δ q' (maps [Y] C) checked).
    exact (typed_postc_target_projection_exact Σ (A :: Δ) (view (wk_ty 1 A)) (var 0)
      (wk 1 C) (wk 1 q') _ _ _ (followed_input_base A Xs Y has_maps base) left).
Qed.

Local Lemma first_carrier_projection_context hid Z vis es i q' A r :
  carrier_at es i ->
  lies_over hid Z (es ++ vis) (var i) q' ->
  proj_of es i <> None ->
  proj_of (field A r :: es ++ vis) (S i) =
    Some (wk 1 q', wk 1 (core_at (es ++ vis) Z)).
Proof.
  intros carrier_bound over has_proj.
  destruct (proj_of es i) as [[p B]|] eqn:at_i; [|contradiction].
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ at_i)
    as (before & K & rs & layout & index & map & output).
  assert (extended_carrier : is_carrier (es ++ vis) i = true).
  { apply SourceMap.is_carrier_iff. now apply CarrierProjectionStep.carrier_at_app. }
  destruct (PlacesAmbientCarrierWitness.carrier_projection_lookup _ _ _ _ _ extended_carrier over)
    as (j & D & index' & chosen & lookup & type).
  assert (companion : j = total entry_size before) by lia.
  subst j q'.
  assert (second_type : D = maps [var 0] K).
  { rewrite layout, <- app_assoc in lookup.
    rewrite <- (Nat.add_0_r (total entry_size before)) in lookup.
    change (nth_error (sg_ctx (before ++ proj K :: carrier :: (rs ++ vis)))
      (total entry_size before + 0) = Some D) in lookup.
    rewrite CarrierProjectionStep.signature_lookup_after_prefix in lookup.
    now injection lookup as <-. }
  subst D.
  assert (target : wk i K = core_at (es ++ vis) Z).
  { rewrite <- index' in type. now injection type. }
  pose proof (ProjectionSubstitution.projection_at_carrier
    (field A r :: before) (rs ++ vis) K) as at_extended.
  change (proj_of ((field A r :: before) ++ proj K :: carrier :: (rs ++ vis))
    (S (total entry_size before + 1)) =
      Some (var (S (total entry_size before + 1) - 1), wk (S (total entry_size before + 1)) K))
    in at_extended.
  replace (S (total entry_size before + 1) - 1) with (total entry_size before + 1)
    in at_extended by lia.
  assert (frame : (field A r :: es ++ vis) =
    ((field A r :: before) ++ proj K :: carrier :: (rs ++ vis))).
  { rewrite layout. cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite frame, index, at_extended.
  change (Some (var (total entry_size before + 1), wk (S (total entry_size before + 1)) K) =
    Some (var (S (total entry_size before)), wk 1 (core_at (es ++ vis) Z))).
  rewrite <- target, wk_add, index.
  replace (total entry_size before + 1) with (S (total entry_size before)) by lia.
  reflexivity.
Qed.

Theorem typed_first_displayed_projections Σ Γ hid Z vis es A r Xs i q q' w m :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  definitions_ok Σ ->
  of_maps A ->
  base_type A = (Xs, var i) ->
  carrier_at es i ->
  lies_over hid Z (es ++ vis) (var i) q' ->
  right_base A B q' q w ->
  entry_ok m vis hid (Some Z) (field A r :: es) (over w) ->
  derivable Σ (j_ctx (sg_ctx (over w :: field A r :: es ++ vis) ++ Γ)) ->
  derivable Σ (j_tm Δ q (maps Xs B)) /\ derivable Σ (j_tm Δ q' (maps [var i] B)).
Proof.
  intros B Δ checked has_maps base carrier target_over right placed formed.
  assert (target : target_of A = i).
  { unfold target_of, output. now rewrite map_type_base, base by exact has_maps. }
  assert (projected : proj_of es i <> None) by (rewrite <- target; now inversion placed).
  pose proof (first_carrier_projection_context hid Z vis es i q' A r carrier target_over projected) as companion.
  assert (positive : i <> 0).
  { intros zero. rewrite zero, SignatureScope.projection_zero in projected. contradiction. }
  destruct i as [|i]; [contradiction|clear positive].
  pose proof (SignatureScope.target_shift A i target) as after_field.
  change (derivable Σ (j_ctx (part_ty (field A r :: es ++ vis) (over w) 0 :: A :: Δ))) in formed.
  pose proof (TypedRenaming.context_head Σ (A :: Δ) (part_ty (field A r :: es ++ vis) (over w) 0)
    formed) as comparison.
  cbn [part_ty declared] in comparison. rewrite after_field, companion in comparison.
  change (derivable Σ (j_ty (A :: Δ)
    (eqT (ty_of (hom_of (followed A B q'))) (term (followed A B q')) w))) in comparison.
  destruct (typed_comparison_endpoints _ _ _ _ _ comparison) as [left right_typed].
  split.
  - apply (strengthen_weakened_term Σ [A] Δ q (maps Xs B) checked).
    exact (typed_right_base_source_exact Σ (A :: Δ) A B q' q w Xs (var (S i))
      has_maps base right right_typed).
  - apply (strengthen_weakened_term Σ [A] Δ q' (maps [var (S i)] B) checked).
    exact (typed_postc_target_projection_exact Σ (A :: Δ) (view (wk_ty 1 A)) (var 0)
      (wk 1 B) (wk 1 q') _ _ _ (followed_input_base A Xs (var (S i)) has_maps base) left).
Qed.

(* The three placement tests in [lies_fixed] remove the hidden and
   visible frames from the map type read from the displayed entry. *)
Theorem strengthen_fixed_core_projection Σ Γ hid vis Z S q :
  definitions_ok Σ ->
  over_ctx (total entry_size hid) (core Z) ->
  fixed_in vis hid S -> fixed_in vis hid q ->
  derivable Σ (j_tm (sg_ctx (vis ++ hid) ++ Γ) q (maps [S] (core_at vis Z))) ->
  derivable Σ (j_tm Γ (unwk (total entry_size (vis ++ hid)) q)
    (maps [unwk (total entry_size (vis ++ hid)) S]
      (unwk (total entry_size hid) (core Z)))).
Proof.
  intros checked [C0 base] [S0 <-] [q0 <-] typed.
  rewrite <- base, !unwk_wk. unfold core_at in typed.
  rewrite <- base, wk_add, <- total_entry_size_app in typed.
  apply (strengthen_weakened_term Σ (sg_ctx (vis ++ hid)) Γ q0 (maps [S0] C0) checked).
  now rewrite sg_ctx_length.
Qed.

(* A displayed projection over the ambient context retains its exact map type
   after both protected frames are removed. *)
Theorem strengthen_ambient_core_projection Σ Γ hid vis Z S q :
  definitions_ok Σ ->
  over_ctx (total entry_size hid) Z ->
  fixed_in vis hid S -> fixed_in vis hid q ->
  derivable Σ (j_tm (sg_ctx (vis ++ hid) ++ Γ) q (maps [S] (core_at vis Z))) ->
  derivable Σ (j_tm Γ (unwk (total entry_size (vis ++ hid)) q)
    (maps [unwk (total entry_size (vis ++ hid)) S]
      (core (unwk (total entry_size hid) Z)))).
Proof.
  intros checked [Z0 <-] source projection typed.
  assert (core : over_ctx (total entry_size hid) (core (wk (total entry_size hid) Z0))).
  { exists (core Z0). apply StructureSourceWeakening.core_weakening. }
  pose proof (strengthen_fixed_core_projection Σ Γ hid vis _ S q checked core source projection typed) as result.
  rewrite <- StructureSourceWeakening.core_weakening, unwk_wk in result.
  now rewrite unwk_wk.
Qed.
