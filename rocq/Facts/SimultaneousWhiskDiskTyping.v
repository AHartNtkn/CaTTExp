(* Formation and instantiation of the disk context used by input whiskering. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ReflexivityTemplate RenamingInduction
  RenamingSound RenamingSyntax SimultaneousWhiskArguments SimultaneousWhiskDisk SimultaneousWhiskTemplate
  SubstitutionJudgment TypedRenaming UniqueTypes WhiskScope.
Import ListNotations.

Local Lemma whisk_disk_type_base Xs Z g ps :
  whisk_disk_type ps (Hom (Some (Xs,Z)) g []) =
  lower_ty (length (whisk_map_prefix (length Xs) ps)) (maps (vs 0 (length Xs)) (var (length Xs))).
Proof.
  unfold whisk_disk_type, whisk_disk_levels.
  cbn [inputs base_of numbered_types dim faces length seq flat_map].
  now rewrite app_nil_r.
Qed.

Local Lemma whisk_disk_directed Xs Z g fs ps :
  directed (whisk_disk_type ps (Hom (Some (Xs,Z)) g fs)) <->
  directed (ty_of (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite whisk_disk_type_base. split; exact (fun _ => I).
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite whisk_disk_type_snoc, reflexivity_type_add_face. cbn [directed].
    now rewrite ContractionReflexivityTyping.reflexivity_directed_weaken, IH.
Qed.

Local Lemma whisk_disk_gap Xs Z g fs ps k h :
  side_holds (s_gap k h (ty_of (Hom (Some (Xs,Z)) g fs))) ->
  side_holds (s_gap k h (whisk_disk_type ps (Hom (Some (Xs,Z)) g fs))).
Proof.
  intros [dir gap]. split.
  - intro directed_k. apply whisk_disk_directed. now apply dir.
  - destruct fs as [|[[r a] b] fs] using rev_ind.
    + rewrite whisk_disk_type_base.
      cbn [lower_ty ren_ty tr_ty]. now rewrite length_map, vs_length.
    + change (Hom (Some (Xs,Z)) g (fs ++ [(r,a,b)])) with
        (with_face (Hom (Some (Xs,Z)) g fs) r a b) in *.
      rewrite whisk_disk_type_snoc. rewrite reflexivity_type_add_face in gap. exact gap.
Qed.

Local Lemma weaken_type_checked Σ Γ P A :
  definitions_ok Σ -> derivable Σ (j_ctx (P ++ Γ)) -> derivable Σ (j_ty Γ A) ->
  derivable Σ (j_ty (P ++ Γ) (wk_ty (length P) A)).
Proof.
  intros checked formed typed.
  pose proof (derivable_renaming_aligned Σ checked _ typed Γ (P ++ Γ) [] (Nat.add (length P))
    eq_refl (typed_renaming_weaken Σ Γ P formed)) as image.
  change (derivable Σ (j_ty (P ++ Γ) (ren_ty (up_ren 0 (Nat.add (length P))) A))) in image.
  now rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add (length P)))) in image.
Qed.

Lemma whisk_disk_type_formed Σ Γ Xs Z g fs ps : definitions_ok Σ ->
  length ps <= length Xs ->
  derivable Σ (j_ty Γ (ty_of (Hom (Some (Xs,Z)) g fs))) ->
  derivable Σ (j_ty (whisk_disk_argument_context ps (Hom (Some (Xs,Z)) g fs))
    (whisk_disk_type ps (Hom (Some (Xs,Z)) g fs))).
Proof.
  intros checked width. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros _. apply TypedRenaming.context_head.
    change (derivable Σ (j_ctx (whisk_disk_context ps (Hom (Some (Xs,Z)) g [])))).
    rewrite whisk_disk_context_base. now apply whisk_map_context_formed.
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite whisk_disk_argument_context_snoc, whisk_disk_type_snoc, reflexivity_type_add_face.
    intros actual.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ actual) as (base & _ & _ & gap).
    specialize (IH base).
    set (H := Hom (Some (Xs,Z)) g fs) in *.
    set (A := whisk_disk_type ps H) in *.
    set (D := whisk_disk_argument_context ps H) in *.
    change (derivable Σ (j_ty ([wk_ty 1 A; A] ++ D) (cell k g (wk_ty 2 A) (var 1) (var 0)))).
    assert (one : derivable Σ (j_ctx ([A] ++ D))) by now apply reflexivity_context_extend.
    assert (two : derivable Σ (j_ctx ([wk_ty 1 A; A] ++ D))).
    { apply reflexivity_context_extend. exact (weaken_type_checked Σ D [A] A checked one IH). }
    apply reflexivity_cell_formation.
    + exact (weaken_type_checked Σ D [wk_ty 1 A; A] A checked two IH).
    + exact (variable_derivable Σ _ 1 A two eq_refl).
    + change (derivable Σ (j_tm ([wk_ty 1 A; A] ++ D) (var 0) (wk_ty (1+1) A))).
      rewrite <- wk_ty_plus. exact (variable_derivable Σ _ 0 (wk_ty 1 A) two eq_refl).
    + apply rename_gap, whisk_disk_gap. exact gap.
Qed.

Definition whisk_disk_arguments ps H := rev (inputs H ++ [output H] ++ plug_ob_args ps ++ plug_map_args ps ++ face_args H).

Local Lemma whisk_disk_arguments_snoc ps H k t u :
  whisk_disk_arguments ps (with_face H k t u) = u :: t :: whisk_disk_arguments ps H.
Proof.
  unfold whisk_disk_arguments, face_args, with_face, inputs, output. cbn [base_of faces].
  rewrite flat_map_app, !app_assoc, rev_app_distr. reflexivity.
Qed.

Lemma whisk_disk_arguments_typed Σ Γ Xs Z g fs ps t :
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  typed_input_plugs Σ Γ Xs ps ->
  derivable Σ (j_args Γ (whisk_disk_arguments ps H) (whisk_disk_argument_context ps H)) /\
  (whisk_disk_type ps H)[^ whisk_disk_arguments ps H] = ty_of H.
Proof.
  revert t. induction fs as [|[[k l] r] fs IH] using rev_ind; intros t.
  - cbn zeta. intros formed typed plugs.
    destruct (whisk_map_instantiation Σ Γ Xs Z ps t formed typed plugs) as (args & _).
    apply substitution_iff in args as [_ args].
    rewrite <- (whisk_disk_context_base Xs Z ps g) in args.
    set (H := Hom (Some (Xs,Z)) g []) in *.
    assert (args_eq : rev (whisk_map_arguments Xs Z ps t) = t :: whisk_disk_arguments ps H).
    { unfold whisk_map_arguments, whisk_disk_arguments, H, face_args.
      cbn [inputs output base_of faces flat_map].
      now rewrite !app_assoc, !app_nil_r, rev_app_distr. }
    unfold whisk_disk_context in args. rewrite args_eq in args.
    apply arguments_ext_iff in args as [args head]. split; [exact args|].
    eapply unique_types; eassumption.
  - cbn zeta. change (Hom (Some (Xs,Z)) g (fs ++ [(k,l,r)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k l r).
    rewrite whisk_disk_arguments_snoc, whisk_disk_argument_context_snoc, whisk_disk_type_snoc, reflexivity_type_add_face.
    intros actual _ plugs.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ actual) as (base & left & right & _).
    destruct (IH l base left plugs) as [args instance].
    set (H := Hom (Some (Xs,Z)) g fs) in *.
    set (s := whisk_disk_arguments ps H) in *.
    set (A := whisk_disk_type ps H) in *.
    split.
    + unfold whisk_disk_context. apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split; [exact args|].
        change (derivable Σ (j_tm Γ l (A[^s]))). now rewrite instance.
      * change (derivable Σ (j_tm Γ r ((wk_ty (length [l]) A)[^ [l] ++ s]))).
        now rewrite reflexivity_substitute_outer, instance.
    + change (cell k g ((wk_ty (length [r;l]) A)[^ [r;l] ++ s]) l r = cell k g (ty_of H) l r).
      now rewrite reflexivity_substitute_outer, instance.
Qed.

Lemma whisk_disk_substitution Σ Γ Xs Z g fs ps t :
  let H := Hom (Some (Xs,Z)) g fs in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  typed_input_plugs Σ Γ Xs ps ->
  derivable Σ (j_sub Γ (t :: whisk_disk_arguments ps H) (whisk_disk_context ps H)).
Proof.
  intros H checked formed typed plugs.
  destruct (whisk_disk_arguments_typed Σ Γ Xs Z g fs ps t formed typed plugs) as [args instance].
  pose proof (typed_plugs_fit _ _ _ _ plugs) as width.
  apply substitution_iff. split.
  - apply reflexivity_context_extend. exact (whisk_disk_type_formed Σ Γ Xs Z g fs ps checked width formed).
  - unfold whisk_disk_context. apply arguments_ext_iff. split; [exact args|].
    fold H in instance. now rewrite instance.
Qed.
