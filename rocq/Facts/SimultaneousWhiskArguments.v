(* Formation and instantiation of the multimap template for input whiskering. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FiniteSubstitution GenericTemplateInstantiation
  NamedScope Presupposition ReflexivityTemplate ResidualFormation SimultaneousWhiskTemplate
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Inductive typed_input_plugs Σ Γ : list tm -> plugs -> Prop :=
| typed_plugs_done Xs : typed_input_plugs Σ Γ Xs []
| typed_plugs_skip X Xs ps :
    typed_input_plugs Σ Γ Xs ps -> typed_input_plugs Σ Γ (X :: Xs) (None :: ps)
| typed_plugs_insert X Xs Ws f ps :
    Forall (fun W => derivable Σ (j_tm Γ W star)) Ws ->
    derivable Σ (j_tm Γ f (maps Ws X)) -> typed_input_plugs Σ Γ Xs ps ->
    typed_input_plugs Σ Γ (X :: Xs) (Some (Ws, f) :: ps).

Lemma typed_plugs_fit Σ Γ Xs ps :
  typed_input_plugs Σ Γ Xs ps -> length ps <= length Xs.
Proof. induction 1; cbn [length]; lia. Qed.

Local Lemma star_level Σ D j :
  derivable Σ (j_ctx (tel_ctx D)) -> nth_error D j = Some star ->
  derivable Σ (j_tm (tel_ctx D) (var (level_name (length D) j)) star).
Proof.
  intros formed found. apply nth_error_split in found as (P & Q & -> & <-).
  unfold level_name.
  assert (width : length (P ++ star :: Q) - 1 - length P = length Q)
    by (rewrite length_app; cbn [length]; lia).
  rewrite width. clear width. rewrite !tel_ctx_app in formed |- *. cbn [tel_ctx_from] in formed |- *.
  assert (lookup : forall n E acc j,
    nth_error (tel_ctx_from n E acc) (length E + j) = nth_error acc j).
  { intros n E. revert n. induction E as [|B E IH]; intros n acc j.
    - reflexivity.
    - cbn [length tel_ctx_from]. replace (S (length E) + j) with (length E + S j) by lia.
      now rewrite IH. }
  assert (look : forall n E acc, nth_error (tel_ctx_from n E (star :: acc)) (length E) = Some star).
  { intros n E acc. pose proof (lookup n E (star :: acc) 0) as found. now rewrite Nat.add_0_r in found. }
  exact (variable_derivable Σ _ _ star formed (look _ _ _)).
Qed.

Local Lemma lower_variable_map n Xs Z :
  lower_ty n (maps (map var Xs) (var Z)) =
  maps (map var (map (level_name n) Xs)) (var (level_name n Z)).
Proof.
  change (maps (map (lower n) (map var Xs)) (var (level_name n Z)) =
    maps (map var (map (level_name n) Xs)) (var (level_name n Z))).
  now rewrite !map_map.
Qed.

Local Lemma map_at_levels_formed Σ D Xs Z :
  derivable Σ (j_ctx (tel_ctx D)) ->
  Forall (fun j => nth_error D j = Some star) Xs -> nth_error D Z = Some star ->
  derivable Σ (j_ty (tel_ctx D) (lower_ty (length D) (maps (map var Xs) (var Z)))).
Proof.
  intros formed sources target. rewrite lower_variable_map. apply maps_formation_iff.
  split; [exact formed|]. split; [exact (star_level Σ D Z formed target)|].
  rewrite !Forall_map. eapply Forall_impl; [|exact sources].
  intros j found. exact (star_level Σ D j formed found).

Qed.

Local Lemma stars_context_formed Σ n : derivable Σ (j_ctx (tel_ctx (repeat star n))).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - replace (repeat star (S n)) with (repeat star n ++ [star]).
    2: { change [star] with (repeat star 1). rewrite <- repeat_app. now replace (n+1) with (S n) by lia. }
    rewrite tel_ctx_app. apply reflexivity_context_extend.
    eapply derive; [apply r_star|now constructor; [exact IH|constructor]].
Qed.

Local Lemma star_prefix_lookup n D j : j < n -> nth_error (repeat star n ++ D) j = Some star.
Proof. intros bound. rewrite nth_error_app1 by now rewrite repeat_length. now apply nth_error_repeat. Qed.

Local Lemma plug_levels_formed Σ k ps P :
  length ps <= k ->
  Forall (fun A => In A (plug_declarations (S k) 0 ps)) P ->
  derivable Σ (j_ctx (tel_ctx (repeat star (S k + plug_object_count ps) ++ P))).
Proof.
  intros width. induction P as [|A P IH] using rev_ind.
  - intros _. rewrite app_nil_r. apply stars_context_formed.
  - rewrite Forall_app, Forall_cons_iff, app_assoc. intros [before [belongs _]].
    rewrite tel_ctx_app. apply reflexivity_context_extend.
    pose proof (plug_declarations_shape (S k) 0 ps A belongs)
      as (start & count & slot & -> & _ & objects & indexed).
    unfold vs. apply map_at_levels_formed; [now apply IH| |].
    + apply Forall_forall. intros j member. apply in_seq in member.
      apply star_prefix_lookup. lia.
    + apply star_prefix_lookup. lia.
Qed.

Lemma whisk_map_context_formed Σ k ps : length ps <= k ->
  derivable Σ (j_ctx (whisk_map_context k ps)).
Proof.
  intro width. unfold whisk_map_context, whisk_map_levels. rewrite tel_ctx_app.
  apply reflexivity_context_extend. unfold whisk_map_prefix, vs. apply map_at_levels_formed.
  - apply plug_levels_formed; [exact width|apply Forall_forall; auto].
  - apply Forall_forall. intros j member. apply in_seq in member. apply star_prefix_lookup. lia.
  - apply star_prefix_lookup. lia.
Qed.

Local Lemma flat_numbered_objects o m i k ps t :
  In t (flat_ins (vs i k) (numbered_plugs o m ps)) ->
  exists j, t = var j /\ ((i <= j < i+k) \/ (o <= j < o+plug_object_count ps)).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] member;
    cbn [vs seq map numbered_plugs flat_ins] in member; try contradiction.
  - change (In t (map var (seq i (S k)))) in member.
    apply in_map_iff in member as (j & <- & inside). apply in_seq in inside.
    exists j. split; [reflexivity|now left].
  - fold (vs (S i) k) in member. apply in_app_or in member as [head|tail].
    + unfold vs in head. apply in_map_iff in head as (j & <- & inside). apply in_seq in inside.
      exists j. cbn [plug_object_count]. split; [reflexivity|right; lia].
    + destruct (IH (o + length Ws) (S m) (S i) k tail) as (j & -> & range).
      exists j. cbn [plug_object_count]. split; [reflexivity|]. destruct range; [left|right]; lia.
  - fold (vs (S i) k) in member. destruct member as [<-|member].
    + exists i. split; [reflexivity|left; lia].
    + destruct (IH o m (S i) k member) as (j & -> & range).
      exists j. cbn [plug_object_count]. split; [reflexivity|]. destruct range; [left|right]; lia.
Qed.

Lemma whisk_map_result_formed Σ k ps : length ps <= k ->
  derivable Σ (j_ty (whisk_map_context k ps) (whisk_map_result k ps)).
Proof.
  intros width. apply maps_formation_iff. split; [now apply whisk_map_context_formed|].
  unfold whisk_map_result, whisk_map_context.
  set (D := whisk_map_levels k ps). split.
  - change (derivable Σ (j_tm (tel_ctx D) (var (level_name (length D) k)) star)).
    apply star_level; [now apply whisk_map_context_formed|].
    unfold D, whisk_map_levels, whisk_map_prefix. rewrite <- app_assoc.
    apply star_prefix_lookup. lia.
  - change (Forall (fun t => derivable Σ (j_tm (tel_ctx D) t star))
      (map (lower (length D)) (flat_ins (vs 0 k) (numbered_plugs (S k) (S k + plug_object_count ps) ps)))).
    apply Forall_map, Forall_forall. intros t member.
    destruct (flat_numbered_objects _ _ _ _ _ _ member) as (j & -> & range).
    apply star_level; [now apply whisk_map_context_formed|].
    unfold D, whisk_map_levels, whisk_map_prefix. rewrite <- app_assoc.
    apply star_prefix_lookup. destruct range; lia.
Qed.

Local Lemma named_arguments Σ Γ D s :
  derivable Σ (j_ctx Γ) -> levels_scope 0 D -> length s = length D ->
  (forall j A t, nth_error D j = Some A -> nth_error s j = Some t ->
    derivable Σ (j_tm Γ t (sub_ty (template_level_instance s) A))) ->
  derivable Σ (j_args Γ (rev s) (tel_ctx D)).
Proof.
  intros formed. revert s. induction D as [|A D IH] using rev_ind; intros s scope width typed.
  - apply length_zero_iff_nil in width as ->. now apply arguments_empty_iff.
  - destruct s as [|t s _] using rev_ind.
    { cbn [length] in width. rewrite length_app in width. cbn [length] in width. lia. }
    rewrite !length_app in width. cbn [length] in width.
    assert (size : length s = length D) by lia.
    assert (instance_same : agree_below (length D) (template_level_instance s) (template_level_instance (s ++ [t]))).
    { intros j inside. destruct (nth_error s j) as [u|] eqn:found.
      - rewrite (template_level_argument _ _ _ found).
        symmetry. apply template_level_argument. now rewrite nth_error_app1 by lia.
      - apply nth_error_None in found. lia. }
    rewrite rev_app_distr, tel_ctx_app. cbn [rev app tel_ctx_from].
    apply arguments_ext_iff. split.
    + apply IH; [|exact size|].
      * intros j B declared. apply scope. rewrite nth_error_app1; [exact declared|apply nth_error_Some; congruence].
      * intros j B u declaration argument.
        assert (inside : j < length D) by (apply nth_error_Some; congruence).
        rewrite (sub_ty_agree B (length D) (template_level_instance s) (template_level_instance (s ++ [t]))).
        -- eapply (typed j); now rewrite nth_error_app1 by lia.
        -- eapply scoped_ty_weaken_depth; [|exact (scope j B ltac:(now rewrite nth_error_app1))].
           lia.
        -- exact instance_same.
    + rewrite <- size, template_lower_instance.
      assert (scoped : scoped_ty (length D) A).
      { pose proof (scope (length D) A ltac:(now rewrite nth_error_app2, Nat.sub_diag by lia)) as scoped.
        exact scoped. }
      rewrite (sub_ty_agree _ _ _ _ scoped instance_same).
      apply (typed (length D)); now rewrite nth_error_app2, ?size, Nat.sub_diag by lia.
Qed.

Local Lemma level_instance_sequence s o xs :
  (forall j t, nth_error xs j = Some t -> nth_error s (o+j) = Some t) ->
  map (sub (template_level_instance s)) (vs o (length xs)) = xs.
Proof.
  revert o. induction xs as [|t xs IH]; intros o found; [reflexivity|].
  cbn [vs length seq map]. f_equal.
  - apply template_level_argument. pose proof (found 0 t eq_refl) as head. now rewrite Nat.add_0_r in head.
  - apply IH. intros j u at_j. replace (S o + j) with (o + S j) by lia.
    now apply found.
Qed.

Local Lemma split_object_arguments f o Ws ps :
  map (sub f) (vs o (length Ws + plug_object_count ps)) = Ws ++ plug_ob_args ps ->
  map (sub f) (vs o (length Ws)) = Ws /\
  map (sub f) (vs (o + length Ws) (plug_object_count ps)) = plug_ob_args ps.
Proof.
  unfold vs. rewrite seq_app, !map_app. intro image.
  assert (width : length (map (sub f) (map var (seq o (length Ws)))) = length Ws)
    by now rewrite !length_map, length_seq.
  apply app_eq_app in image as (middle & [[head tail]|[head tail]]).
  all: assert (empty : middle = []) by
    (apply length_zero_iff_nil; apply (f_equal (@length tm)) in head; rewrite length_app, width in head; lia).
  all: subst middle; cbn [app] in *; rewrite app_nil_r in head.
  - now split.
  - split; [symmetry; exact head|exact tail].

Qed.

Local Lemma numbered_plugs_instance Σ Γ Xs ps :
  typed_input_plugs Σ Γ Xs ps ->
  forall f o m i,
    map (sub f) (vs i (length Xs)) = Xs ->
    map (sub f) (vs o (plug_object_count ps)) = plug_ob_args ps ->
    Forall2 (fun t A => derivable Σ (j_tm Γ t (sub_ty f A)))
      (plug_map_args ps) (plug_declarations o i ps) /\
    map (sub f) (flat_ins (vs i (length Xs)) (numbered_plugs o m ps)) = flat_ins Xs ps.
Proof.
  induction 1 as [Xs|X Xs ps plugs IH|X Xs Ws t ps dom typed plugs IH];
    intros f o m i sources objects; cbn [plug_map_args plug_declarations flat_map app].
  - split; [constructor|]. now destruct Xs.
  - change (sub f (var i) :: map (sub f) (vs (S i) (length Xs)) = X :: Xs) in sources.
    injection sources as head rest.
    destruct (IH f o m (S i) rest objects) as [typed flat_types].
    split; [exact typed|].
    cbn [numbered_plugs vs length seq map flat_ins]. fold (vs (S i) (length Xs)).
    now rewrite head, flat_types.
  - change (sub f (var i) :: map (sub f) (vs (S i) (length Xs)) = X :: Xs) in sources.
    injection sources as output rest.
    change (map (sub f) (vs o (length Ws + plug_object_count ps)) = Ws ++ plug_ob_args ps) in objects.
    apply split_object_arguments in objects as [domain more].
    destruct (IH f (o + length Ws) (S m) (S i) rest more) as [typed_tail flat_types].
    split.
    + constructor; [|exact typed_tail].
      change (derivable Σ (j_tm Γ t (maps (map (sub f) (vs o (length Ws))) (sub f (var i))))).
      now rewrite domain, output.
    + cbn [numbered_plugs vs length seq map flat_ins]. fold (vs (S i) (length Xs)).
      now rewrite map_app, domain, flat_types.
Qed.

Definition whisk_map_arguments Xs Z ps t := Xs ++ [Z] ++ plug_ob_args ps ++ plug_map_args ps ++ [t].

Local Lemma repeated_star_arguments Σ Γ f s :
  Forall (fun t => derivable Σ (j_tm Γ t star)) s ->
  Forall2 (fun t A => derivable Σ (j_tm Γ t (sub_ty f A))) s (repeat star (length s)).
Proof. induction 1; cbn [length repeat]; now constructor. Qed.

Local Lemma plug_objects_typed Σ Γ Xs ps :
  typed_input_plugs Σ Γ Xs ps ->
  Forall (fun t => derivable Σ (j_tm Γ t star)) (plug_ob_args ps).
Proof.
  induction 1; cbn [plug_ob_args flat_map]; try assumption; [constructor|].
  now apply Forall_app.
Qed.

Local Lemma related_arguments_lookup {A B} (R : A -> B -> Prop) s D :
  Forall2 R s D -> forall j a b, nth_error s j = Some a -> nth_error D j = Some b -> R a b.
Proof.
  induction 1; intros [|j] a b arg decl; try discriminate.
  - now injection arg as <-; injection decl as <-.
  - eauto.
Qed.

Lemma whisk_map_instantiation Σ Γ Xs Z ps t :
  derivable Σ (j_ty Γ (maps Xs Z)) ->
  derivable Σ (j_tm Γ t (maps Xs Z)) ->
  typed_input_plugs Σ Γ Xs ps ->
  let s := whisk_map_arguments Xs Z ps t in
  derivable Σ (j_sub Γ (rev s) (whisk_map_context (length Xs) ps)) /\
  (whisk_map_result (length Xs) ps)[^ rev s] = maps (flat_ins Xs ps) Z.
Proof.
  intros formed typed plugs s.
  pose proof (typed_plugs_fit _ _ _ _ plugs) as width.
  apply maps_formation_iff in formed as (context & target & inputs).
  set (f := template_level_instance s).
  assert (old_sources : map (sub f) (vs 0 (length Xs)) = Xs).
  { apply level_instance_sequence. intros j u found.
    unfold s, whisk_map_arguments. now rewrite Nat.add_0_l, nth_error_app1 by (apply nth_error_Some; congruence). }
  assert (old_target : sub f (var (length Xs)) = Z).
  { apply template_level_argument. unfold s, whisk_map_arguments. now rewrite nth_error_app2, Nat.sub_diag by lia. }
  assert (new_sources : map (sub f) (vs (S (length Xs)) (plug_object_count ps)) = plug_ob_args ps).
  { rewrite <- plug_object_args_length. apply level_instance_sequence. intros j u found.
    unfold s, whisk_map_arguments. rewrite nth_error_app2 by lia.
    replace (S (length Xs) + j - length Xs) with (S j) by lia.
    cbn [app nth_error]. now rewrite nth_error_app1 by (apply nth_error_Some; congruence). }
  destruct (numbered_plugs_instance _ _ _ _ plugs f (S (length Xs))
    (S (length Xs) + plug_object_count ps) 0 old_sources new_sources) as [plug_types in_types].
  assert (levels_width : length s = length (whisk_map_levels (length Xs) ps)).
  { unfold s, whisk_map_arguments. rewrite whisk_map_levels_length, !length_app,
      plug_object_args_length, plug_map_args_length. cbn [length]. lia. }
  split.
  - apply substitution_iff. split; [now apply whisk_map_context_formed|].
    unfold whisk_map_context. apply named_arguments; [exact context|now apply whisk_map_levels_scope|exact levels_width|].
    intros j A u declaration argument.
    unshelve eapply (related_arguments_lookup (fun t A => derivable Σ (j_tm Γ t (sub_ty f A)))
      s (whisk_map_levels (length Xs) ps) _ j u A argument declaration).
    unfold s, whisk_map_arguments, whisk_map_levels, whisk_map_prefix. rewrite <- app_assoc.
    replace (Xs ++ [Z] ++ plug_ob_args ps ++ plug_map_args ps ++ [t])
      with ((Xs ++ [Z] ++ plug_ob_args ps) ++ (plug_map_args ps ++ [t])) by now rewrite <- !app_assoc.
    replace (S (length Xs) + plug_object_count ps) with (length (Xs ++ [Z] ++ plug_ob_args ps))
      by (rewrite !length_app, plug_object_args_length; cbn [length]; lia).
    apply Forall2_app.
    + apply repeated_star_arguments. apply Forall_app. split; [exact inputs|].
      constructor; [exact target|exact (plug_objects_typed _ _ _ _ plugs)].
    + apply Forall2_app; [exact plug_types|].
      constructor; [|constructor].
      change (derivable Σ (j_tm Γ t (maps (map (sub f) (vs 0 (length Xs))) (sub f (var (length Xs)))))).
      now rewrite old_sources, old_target.
  - unfold whisk_map_result. rewrite <- levels_width, template_lower_instance. fold f.
    change (maps (map (sub f) (flat_ins (vs 0 (length Xs))
        (numbered_plugs (S (length Xs)) (S (length Xs) + plug_object_count ps) ps))) (sub f (var (length Xs)))
      = maps (flat_ins Xs ps) Z).
    now rewrite in_types, old_target.
Qed.
