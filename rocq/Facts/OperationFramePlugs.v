(* The kernel's generic operation plugs in a formed morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ConeSubstitution MorphismContextSubstitution MorphismSourceWeakening
  MorphismTelescopeFormation OrdinaryMorphismFormation PartSourceArity PlacesAmbientSyntax
  RecordedOperationFormation RecordedSignatureActions
  RecordedSignatureSyntax RecordedSourceActions
  RenamingSound RenamingSyntax RuleWidths SimultaneousWhiskArguments
  SignaturePlacedContextSubstitution SignatureProjectionTyping SourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma weaken_signature_twice k n P : wk_sg k (wk_sg n P) = wk_sg (n+k) P.
Proof.
  rewrite !ConeSubstitution.wk_sg_as_sub.
  pose proof (sub_tm_comp (gen P 0) (shift_variables n) (shift_variables k)
    (shift_variables (n+k)) ltac:(intro i; unfold shift_variables; cbn [sub tr_tm]; f_equal; lia))
    as action.
  now injection action.
Qed.

Local Lemma weaken_variables k n : map (wk k) (vs 0 n) = vs k n.
Proof.
  unfold vs. rewrite map_map.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite !length_map, !length_seq.
  - rewrite length_map, length_seq. intros i bound.
    rewrite (@nth_indep tm _ i (var 0) (wk k (var 0))) by now rewrite length_map, length_seq.
    rewrite !map_nth with (d := 0).
    now rewrite !seq_nth by exact bound.
Qed.

Local Lemma weaken_structure_twice k n s :
  map (wk k) (map (wk n) s) = map (wk (n+k)) s.
Proof.
  rewrite map_map. apply map_ext. intro X. rewrite wk_add.
  now rewrite Nat.add_comm.
Qed.

Lemma frame_generic_arguments_at_placement Σ Γ d es σ mode bz :
  definitions_ok Σ -> all_entries mode [] [] bz es ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P σ in
  let n := sg_size P in let m := sg_mor P in let K := n+m in
  let W := wk_sg K P in
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sg_ctx (entries W) ++ F ++ Γ)) /\
  derivable Σ (j_args (F ++ Γ) (map (wk K) σ) (sg_ctx (entries W))) /\
  derivable Σ (j_args (F ++ Γ) (vs m n) (sg_ctx (entries W))) /\
  derivable Σ (j_args (F ++ Γ) (vs 0 m)
    (mor_ctx W (map (wk K) σ) (vs m n) (one_mor d (entries W) (map (wk K) σ)))).
Proof.
  intros checked placed scope ctx source P F n m K W frame.
  pose proof (morphism_frame_context Σ Γ P σ frame) as display.
  pose proof (arguments_length _ _ _ _ source) as widthσ.
  rewrite sg_ctx_length in widthσ. fold n in widthσ.
  assert (widthF : length F = K) by apply morphism_frame_width.
  set (G := sg_ctx es ++ Γ).
  set (Q := wk_sg n P).
  set (H := mor_ctx Q (map (wk n) σ) (vs 0 n) (map (wk n) (one_mor d es σ))).
  assert (frame_shape : F = H ++ sg_ctx es) by reflexivity.
  assert (frame_H : derivable Σ (j_ctx (H ++ G))).
  { unfold G. now rewrite app_assoc, <- frame_shape. }
  assert (widthH : length H = m).
  { unfold H. rewrite mor_ctx_length. apply RuleWidths.wk_signature_mor_length. }
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables K) (sg_ctx es)).
  {
    unfold W, P. rewrite ConeSubstitution.wk_sg_as_sub.
    exact (placed_signature_context_action (shift_variables K) d mode [] [] bz es placed [] es eq_refl).
  }
  assert (argW : derivable Σ (j_args (F ++ Γ) (vs m n) (sg_ctx (entries W)))).
  { pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx es) H frame_H) as args.
    rewrite widthH, sg_ctx_length, Nat.add_comm in args. fold n K in args.
    rewrite app_assoc, <- frame_shape in args. now rewrite displayW. }
  split.
  { rewrite displayW, <- widthF. now apply weaken_relative_context. }
  split.
  { rewrite displayW, <- widthF. now apply weaken_relative_arguments. }
  split; [exact argW|].
  assert (widthQ : total entry_size (entries Q) = n).
  { exact (MorphismSourceWeakening.weakened_signature_size d es n). }
  destruct (morphism_signature_weakening (length Γ) n d es mode placed scope ctx)
    as (placedQ & scopeQ & scope_ctxQ).
  cbv zeta in placedQ, scopeQ, scope_ctxQ. fold P Q in placedQ, scopeQ, scope_ctxQ.
  assert (sizeG : length G = n + length Γ) by (unfold G; now rewrite length_app, sg_ctx_length).
  rewrite <- sizeG in scopeQ, scope_ctxQ.
  assert (H_identity : map (wk n) (one_mor d es σ) =
    one_mor d (entries Q) (map (wk n) σ)).
  {
    symmetry.
    exact (weakened_morphism_identity_at_placement (length Γ) d es n σ placed scope ctx widthσ).
  }
  pose proof (variables_of_weakened_telescope Σ G H [] frame_H) as variables.
  cbn [app length Nat.add] in variables. rewrite widthH in variables.
  change (derivable Σ (j_args (H ++ G) (vs 0 m)
    (sub_ctx (shift_variables m)
      (mor_ctx Q (map (wk n) σ) (vs 0 n) (map (wk n) (one_mor d es σ)))))) in variables.
  rewrite H_identity in variables.
  pose proof (weakened_morphism_context_at_placement (length G) d (entries Q) m
    (map (wk n) σ) (vs 0 n) placedQ scopeQ scope_ctxQ
    ltac:(now rewrite length_map, widthQ) ltac:(now rewrite telescope_variables_length, widthQ))
    as weakened_H.
  change (sub_ctx (shift_variables m)
    (mor_ctx Q (map (wk n) σ) (vs 0 n) (one_mor d (entries Q) (map (wk n) σ))) =
    mor_ctx (wk_sg m Q) (map (wk m) (map (wk n) σ)) (map (wk m) (vs 0 n))
      (one_mor d (entries (wk_sg m Q)) (map (wk m) (map (wk n) σ)))) in weakened_H.
  unfold Q in weakened_H. rewrite weaken_signature_twice, weaken_variables, !weaken_structure_twice in weakened_H.
  fold K W in weakened_H. unfold Q in variables. rewrite weakened_H in variables.
  unfold G in variables. now rewrite app_assoc, <- frame_shape in variables.
Qed.

Lemma operation_frame_generic_arguments Σ Γ d es σ :
  definitions_ok Σ -> operation_entries es -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P σ in
  let n := sg_size P in let m := sg_mor P in let K := n+m in
  let W := wk_sg K P in
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sg_ctx (entries W) ++ F ++ Γ)) /\
  derivable Σ (j_args (F ++ Γ) (map (wk K) σ) (sg_ctx (entries W))) /\
  derivable Σ (j_args (F ++ Γ) (vs m n) (sg_ctx (entries W))) /\
  derivable Σ (j_args (F ++ Γ) (vs 0 m)
    (mor_ctx W (map (wk K) σ) (vs m n) (one_mor d (entries W) (map (wk K) σ)))).
Proof.
  intros checked fragment source P F n m K W frame.
  pose proof (morphism_frame_context Σ Γ P σ frame) as display.
  destruct (operation_signature_scopes Σ Γ d es checked fragment display) as (placed & scope & ctx).
  exact (frame_generic_arguments_at_placement Σ Γ d es σ AnySignature None
    checked placed scope ctx source frame).
Qed.

Local Lemma weaken_operation_sources k d es Xs R :
  Forall2 (operation_source es) Xs R ->
  Forall2 (operation_source (entries (wk_sg k (Sg d es))))
    (map (ren (wk_in (total entry_size es) k)) Xs) R.
Proof.
  induction 1 as [|X r xs rs record _ IH]; [constructor|].
  cbn [map]. constructor; [|exact IH].
  rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
  unfold wk_in. rewrite ren_tm_as_sub.
  rewrite <- (SourceSubstitution.sub_agree X _ _
    (up_sub_ren_as_sub (total entry_size es) (Nat.add k))).
  now apply operation_source_substitution.
Qed.

Lemma operation_frame_generic_plugs Σ Γ d es σ Xs R :
  definitions_ok Σ -> operation_entries es -> Forall2 (operation_source es) Xs R ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  let P := Sg d es in let F := morphism_frame P σ in
  let n := sg_size P in let m := sg_mor P in let K := n+m in
  let W := wk_sg K P in
  prefix_frames_formed Σ (entries W) -> derivable Σ (j_ctx (F ++ Γ)) ->
  let Xs' := map (ren (wk_in n K)) Xs in
  typed_input_plugs Σ (F ++ Γ) (map (sub (at_ (vs m n))) Xs')
    (map (source_map self_pull d (entries W) (map (wk K) σ) (vs m n) (vs 0 m)
      (map (wk K) (one_mor d es σ))) (with_records Xs' R)).
Proof.
  intros checked fragment records source objects P F n m K W framesW frame Xs'.
  destruct (operation_frame_generic_arguments Σ Γ d es σ checked fragment source frame)
    as (display & sourceW & targetW & morphismW). fold P F n m K W in display, sourceW, targetW, morphismW.
  assert (fragmentW : operation_entries (entries W)) by now apply operation_entries_weaken.
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables K) (sg_ctx es))
    by now apply weakened_operation_signature_context.
  assert (widthF : length F = K) by apply morphism_frame_width.
  assert (declared : Forall (fun X => derivable Σ (j_tm (sg_ctx (entries W) ++ F ++ Γ) X star)) Xs').
  { unfold Xs'. apply Forall_map. eapply Forall_impl; [|exact objects].
    intros X typed.
    pose proof (derivable_renaming_aligned Σ checked _ typed Γ (F ++ Γ) (sg_ctx es)
      (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Γ F frame)) as image.
    change (derivable Σ (j_tm
      (sub_ctx (shift_variables (length F)) (sg_ctx es) ++ F ++ Γ)
      (ren (wk_in (length (sg_ctx es)) (length F)) X) star)) in image.
    rewrite sg_ctx_length, widthF in image. fold n in image.
    now rewrite displayW. }
  assert (initial : Forall (fun X => derivable Σ (j_tm (F ++ Γ) X star))
    (map (sub (at_ (map (wk K) σ))) Xs')).
  { apply Forall_map. eapply Forall_impl; [|exact declared].
    intros X typed. exact (substitute_relative_term Σ (F ++ Γ) _ _ _ star checked sourceW typed). }
  assert (recordsW : Forall2 (operation_source (entries W)) Xs' R)
    by exact (weaken_operation_sources K d es Xs R records).
  exact (typed_recorded_operation_plugs Σ (F ++ Γ) d (entries W)
    (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) (one_mor d es σ)) Xs' R
    checked fragmentW recordsW declared initial sourceW targetW morphismW framesW).
Qed.

Local Lemma map_field_inputs A : of_maps A -> inputs (view A) = fst (base_type A).
Proof.
  intro based. unfold inputs. now rewrite map_type_base by assumption.
Qed.

Local Lemma weaken_atom_recorded_sources n k A Xs R :
  sources (wk_atom n k (Atom A (with_records Xs R))) =
    with_records (map (ren (wk_in n k)) Xs) R.
Proof.
  revert R. induction Xs as [|X Xs IH]; intros [|r R]; try reflexivity.
  cbn [wk_atom sources with_records combine map]. f_equal. exact (IH R).
Qed.

Lemma operation_frame_generic_field_plugs Σ Γ d es σ A R :
  definitions_ok Σ -> operation_entries es -> of_maps A ->
  Forall2 (operation_source es) (fst (base_type A)) R ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ)) ->
  let P := Sg d es in let F := morphism_frame P σ in
  let n := sg_size P in let m := sg_mor P in let K := n+m in
  let W := entries (wk_sg K P) in
  let a := Atom A (part_sources es (field A R) 0) in
  prefix_frames_formed Σ W -> derivable Σ (j_ctx (F ++ Γ)) ->
  typed_input_plugs Σ (F ++ Γ) (inputs (view (wk_ty m A)))
    (map (source_map self_pull d W (map (wk K) σ) (vs m n) (vs 0 m)
      (map (wk K) (one_mor d es σ))) (sources (wk_atom n K a))).
Proof.
  intros checked fragment based records source formed P F n m K W a framesW frame.
  pose proof (displayed_field_objects_typed Σ Γ es A R based formed) as endpoints.
  pose proof (operation_frame_generic_plugs Σ Γ d es σ (fst (base_type A)) R
    checked fragment records source (Forall_inv_tail endpoints) framesW frame) as plugs.
  cbv zeta in plugs. fold P F n m K W in plugs.
  assert (domain : inputs (view (wk_ty m A)) =
    map (sub (at_ (vs m n))) (map (ren (wk_in n K)) (fst (base_type A)))).
  { rewrite map_map. simpl. rewrite (map_ext _ (wk m)) by apply RecordedOperationFormation.operation_generic_target.
    unfold wk_ty. rewrite ren_ty_as_sub.
    rewrite map_field_inputs, base_type_substitution by (assumption || now apply of_maps_substitution).
    unfold sub_args. cbn [fst]. apply map_ext. intro X. symmetry. apply wk_as_sub. }
  rewrite domain. unfold a. cbn [part_sources].
  rewrite map_field_inputs by exact based.
  now rewrite weaken_atom_recorded_sources.
Qed.
