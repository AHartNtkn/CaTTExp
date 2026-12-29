(* Instantiating the result of a generic simultaneous whisk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FiniteSubstitution GenericTemplateInstantiation NamedScope NamedTermSubstitution
  ReflexivityTemplate SimultaneousWhiskArguments SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax
  SimultaneousWhiskDiskTyping SimultaneousWhiskTemplate SubstitutionJudgment WhiskSubstitution.
Import ListNotations.

Local Lemma instantiate_numbered_plugs f o m ps :
  sub_args f (vs o (plug_object_count ps)) = plug_ob_args ps ->
  sub_args f (vs m (plug_vertex_count ps)) = plug_map_args ps ->
  sub_plugs f (numbered_plugs o m ps) = ps.
Proof.
  revert o m. induction ps as [|[[Ws x]|] ps IH]; intros o m objects arrows.
  - reflexivity.
  - change (sub_args f (vs o (length Ws + plug_object_count ps)) = Ws ++ plug_ob_args ps) in objects.
    apply SimultaneousWhiskArguments.split_object_arguments in objects as [head tail].
    change (sub f (var m) :: sub_args f (vs (S m) (plug_vertex_count ps)) = x :: plug_map_args ps) in arrows.
    injection arrows as selected more.
    change (Some (sub_args f (vs o (length Ws)), sub f (var m)) ::
      sub_plugs f (numbered_plugs (o + length Ws) (S m) ps) = Some (Ws, x) :: ps).
    unfold sub_args at 1. now rewrite head, selected, IH.
  - change (None :: sub_plugs f (numbered_plugs o m ps) = None :: ps).
    now rewrite IH.
Qed.

Local Lemma instance_block before block after :
  sub_args (template_level_instance (before ++ block ++ after)) (vs (length before) (length block)) = block.
Proof.
  apply SimultaneousWhiskArguments.level_instance_sequence. intros j x found.
  rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia.
  now rewrite nth_error_app1 by (apply nth_error_Some; congruence).
Qed.

Lemma whisk_disk_result_instance Σ Γ Xs Z g fs ps t :
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  typed_input_plugs Σ Γ Xs ps ->
  (whisk_disk_result ps H)[^ t :: whisk_disk_arguments ps H] = ty_of (whisk_result_hom ps H).
Proof.
  intros H formed typed plugs.
  destruct (whisk_disk_arguments_typed Σ Γ Xs Z g fs ps t formed typed plugs) as [args disk_instance].
  set (a := Xs ++ [Z] ++ plug_ob_args ps ++ plug_map_args ps ++ face_args H).
  set (f := template_level_instance (a ++ [t])).
  set (G := whisk_disk_hom ps H).
  assert (width : length a = length (whisk_disk_levels ps H)).
  { apply arguments_length in args. unfold whisk_disk_arguments, whisk_disk_argument_context in args.
    change (length (rev a) = length (tel_ctx (whisk_disk_levels ps H))) in args.
    now rewrite length_rev, tel_ctx_length in args. }
  assert (arguments : t :: whisk_disk_arguments ps H = rev (a ++ [t])).
  { now rewrite rev_app_distr. }
  assert (renamed_hom : sub_hom f G = H).
  { assert (same : ty_of (sub_hom f G) = ty_of H).
    { change ((lower_ty (length (whisk_disk_levels ps H)) (ty_of G))[^ rev a] = ty_of H) in disk_instance.
      unfold f. rewrite ty_of_substitution, <- template_lower_instance.
      rewrite length_app. cbn [length]. rewrite width.
      rewrite reflexivity_lower_ambient by (apply whisk_disk_type_scope).
      rewrite rev_app_distr.
      change ((wk_ty (length [t]) (lower_ty (length (whisk_disk_levels ps H)) (ty_of G)))[^ [t] ++ rev a] = ty_of H).
      now rewrite reflexivity_substitute_outer. }
    pose proof (template_view_hom (sub_hom f G)) as target.
    change (gap_of (sub_hom f G)) with (gap_of H) in target.
    now rewrite same, template_view_hom in target.
  }
  assert (renamed_plugs : sub_plugs f (whisk_disk_generic_plugs ps H) = ps).
  { unfold whisk_disk_generic_plugs. change (length (inputs H)) with (length Xs).
    apply instantiate_numbered_plugs.
    - unfold f, a. rewrite <- !app_assoc. rewrite <- plug_object_args_length.
      pose proof (instance_block (Xs ++ [Z]) (plug_ob_args ps) (plug_map_args ps ++ face_args H ++ [t])) as block.
      rewrite <- app_assoc in block. rewrite length_app in block. cbn [length] in block.
      now rewrite Nat.add_1_r in block.
    - unfold f, a. rewrite <- !app_assoc. rewrite <- plug_map_args_length.
      pose proof (instance_block (Xs ++ [Z] ++ plug_ob_args ps) (plug_map_args ps) (face_args H ++ [t])) as block.
      rewrite <- !app_assoc in block. rewrite !length_app, plug_object_args_length in block.
      cbn [length] in block.
      replace (length Xs + (1 + plug_object_count ps)) with (S (length Xs) + plug_object_count ps) in block by lia.
      exact block. }
  unfold whisk_disk_result.
  rewrite arguments.
  replace (length (whisk_disk_context ps H)) with (length (a ++ [t])).
  2: { unfold whisk_disk_context, whisk_disk_argument_context.
       rewrite length_app, width. cbn [length]. rewrite tel_ctx_length. lia. }
  rewrite template_lower_instance. fold f G.
  rewrite <- ty_of_substitution; rewrite whisk_result_hom_substitution by discriminate.
  now rewrite renamed_hom, renamed_plugs.
Qed.

Theorem whisk_disk_application_inputs Σ Γ Xs Z g fs ps t :
  let H := Hom (Some (Xs,Z)) g fs in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  typed_input_plugs Σ Γ Xs ps ->
  trivial ps None = false ->
  let R := whisk ps None (Cel H t) in
  let args := t :: whisk_disk_arguments ps H in
  term R = coh (whisk_disk_context ps H) (whisk_disk_result ps H) args /\
  derivable Σ (j_sub Γ args (whisk_disk_context ps H)) /\
  (whisk_disk_result ps H)[^ args] = ty_of (hom_of R).
Proof.
  intros H checked formed typed plugs active R args.
  unfold R, H. rewrite (whisk_disk_exact Xs Z g fs ps t active).
  cbn [hom_of term]. split; [reflexivity|]. split.
  - exact (whisk_disk_substitution Σ Γ Xs Z g fs ps t checked formed typed plugs).
  - exact (whisk_disk_result_instance Σ Γ Xs Z g fs ps t formed typed plugs).
Qed.
