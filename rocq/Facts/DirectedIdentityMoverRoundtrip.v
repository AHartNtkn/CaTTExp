(* Typed specialization and the exact dewhisking roundtrip. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping
  DirectedIdentityMover DirectedIdentityMoverFree DirectedMoverCoherence DirectedMoverDisk
  DirectedMoverDiskValue DirectedMoverSyntax DirectedUniqueValueComparison Presupposition
  ProductProjectionTyping ReflexivityEquality ReflexivityTemplate ResidualFormation ResultTypeFormation
  SimultaneousWhiskArguments SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax
  SimultaneousWhiskDiskTyping
  SimultaneousWhiskTyping SubstitutionJudgment TypedRenaming.
Import ListNotations.
Local Abbreviation disk := DirectedMoverDisk.mover_disk.
Local Abbreviation canonical := DirectedIdentityMover.unit_mover_hom.
Local Abbreviation image := DirectedIdentityMover.unit_mover_image.
Local Abbreviation native_type := DirectedIdentityMover.unit_mover_image_type.
Local Abbreviation roundtrip_type := DirectedIdentityMover.unit_mover_annotation.

Definition identity_mover_arguments_are_typed g depth :=
  forall Sigma Gamma W X fs,
  definitions_ok Sigma ->
  length fs = depth ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_sub Gamma (identity_mover_arguments g depth H) (mover_context (directed_mover g depth))).

Local Lemma identity_mover_base_formed Sigma Gamma W X g fs :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) g fs))) ->
  derivable Sigma (j_ty Gamma (maps [W] X)).
Proof.
  induction fs as [|[[k a] b] fs IH] using rev_ind; [tauto|].
  change (derivable Sigma (j_ty Gamma (ty_of (with_face (Hom (Some ([W],X)) g fs) k a b))) ->
    derivable Sigma (j_ty Gamma (maps [W] X))).
  rewrite reflexivity_type_add_face. intro formed.
  apply IH. apply (reflexivity_cell_premises _ _ _ _ _ _ _ formed).
Qed.

Theorem identity_mover_native_image_typed Sigma Gamma W X g fs t :
  definitions_ok Sigma -> g <= 1 ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  derivable Sigma (j_tm Gamma (image H t) (native_type H)).
Proof.
  intros checked gap H formed typed.
  pose proof (identity_mover_base_formed Sigma Gamma W X g fs formed) as base.
  apply maps_formation_iff in base as [_ [_ sources]].
  pose proof (Forall_inv sources) as Wt.
  assert (plugs : typed_input_plugs Sigma Gamma [W] [Some ([W],id_ob W)]).
  { constructor; [now constructor|now apply object_identity_typed|constructor]. }
  set (ps := [Some ([W],id_ob W)]).
  assert (active : trivial ps None = false) by reflexivity.
  destruct (simultaneous_whisk_typed Sigma Gamma [W] X g fs ps t
    checked gap plugs formed typed) as [_ result].
  cbv zeta in result. fold H in result.
  assert (native : ty_of (hom_of (whisk ps None (Cel H t))) = native_type H).
  { unfold H. now rewrite whisk_disk_exact by exact active. }
  rewrite native in result. exact result.
Qed.

Theorem identity_mover_apply_typed Sigma Gamma W X g fs t :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let depth := length fs in let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_sub Gamma (identity_mover_arguments g depth H) (mover_context (directed_mover g depth))) ->
  derivable Sigma (j_tm Gamma t (native_type H)) ->
  derivable Sigma (j_tm Gamma (identity_mover g depth H t) (ty_of H)).
Proof.
  intros checked gap kinds d H args typed.
  pose proof (identity_mover_argument_types W X g fs gap kinds) as [source target].
  cbv zeta in source,target. fold d H in source,target.
  destruct (directed_mover_formed Sigma g d checked gap) as [source_formed target_formed].
  rewrite <- target. unfold identity_mover,DirectedIdentityMover.mover_apply.
  apply directed_move_instance_typed; try eassumption.
  - now apply directed_mover_coherent.
  - now rewrite source.
Qed.

Local Lemma identity_mover_canonical_type Sigma g depth :
  derivable Sigma (j_ty (disk g depth) (tyat (disk g depth) 0)) ->
  ty_of (canonical g depth) = tyat (disk g depth) 0.
Proof.
  intro formed. unfold DirectedIdentityMover.unit_mover_hom.
  destruct depth as [|depth]; [reflexivity|].
  assert (same_gap : set_gap g (view (tyat (disk g (S depth)) 0)) = view (tyat (disk g (S depth)) 0)).
  { rewrite (Logic.proj1 (Logic.proj2 (DirectedMoverDiskValue.mover_disk_head_step g depth))).
    reflexivity. }
  rewrite same_gap. now apply (SimultaneousWhiskTyping.formed_type_view Sigma (disk g (S depth))).
Qed.

Local Lemma identity_mover_raw_side g depth :
  g <= 1 -> side_holds (s_gap Eq g (tyat (disk g depth) 0)).
Proof.
  intro gap. destruct depth as [|depth].
  - change (side_holds (s_gap Eq g (maps [var 2] (var 1)))).
    cbn [side_holds length]. split; [discriminate|exact gap].
  - rewrite (Logic.proj1 (Logic.proj2 (DirectedMoverDiskValue.mover_disk_head_step g depth))).
    cbn [side_holds]. split; [discriminate|reflexivity].
Qed.

Local Lemma identity_mover_disk_contract g depth :
  g <= 1 -> let C := disk g depth in
  ct C (State var (seq 0 (length C))).
Proof.
  intros gap C. unfold C,DirectedMoverDisk.mover_disk,DirectedMoverDisk.mover_disk_hom.
  assert (kinds : Forall (fun f : kind * tm * tm => fst (fst f) = To)
    (repeat (To,var 0,var 0) depth)).
  { induction depth; cbn [repeat]; now constructor. }
  exact (SimultaneousWhiskDiskEndpointValue.directed_whisk_disk_contraction
    [var 0] (var 1) g (repeat (To,var 0,var 0) depth) [] (Nat.le_0_l _) gap kinds).
Qed.

Theorem identity_mover_roundtrip_template Sigma g depth :
  definitions_ok Sigma -> g <= 1 -> identity_mover_arguments_are_typed g depth ->
  let C := disk g depth in
  let A := roundtrip_type g depth (identity_mover_arguments g depth) in
  derivable Sigma (j_ctx C) -> derivable Sigma (j_ty C A) /\
    coherent C A.
Proof.
  intros checked gap predecessor C A ctx.
  set (H := canonical g depth).
  set (R := tyat C 0).
  set (moved := identity_mover g depth H (image H (var 0))).
  change (derivable Sigma (j_ty C (cell Eq g R moved (var 0))) /\
    coherent C (cell Eq g R moved (var 0))).
  pose proof (variable_derivable Sigma C 0 (DirectedMoverDisk.mover_disk_top g depth) ctx eq_refl) as raw.
  change (derivable Sigma (j_tm C (var 0) R)) in raw.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked raw)) as raw_type.
  pose proof (identity_mover_canonical_type Sigma g depth raw_type) as raw_shape.
  fold C R H in raw_shape.
  assert (source : derivable Sigma (j_ty C (ty_of H))) by now rewrite raw_shape.
  assert (value : derivable Sigma (j_tm C (var 0) (ty_of H))) by now rewrite raw_shape.
  destruct (DirectedIdentityMover.unit_mover_hom_profile g depth) as (fs & profile & width & kinds & _).
  cbv zeta in profile. fold C H in profile.
  assert (moved_t : derivable Sigma (j_tm C moved R)).
  { unfold moved. rewrite <- raw_shape,profile. rewrite profile in source,value.
    rewrite <- width.
    apply identity_mover_apply_typed; try assumption.
    - rewrite width. exact (predecessor Sigma C _ _ fs checked width kinds source).
    - now apply identity_mover_native_image_typed. }
  split.
  - apply reflexivity_cell_formation; try assumption. exact (identity_mover_raw_side g depth gap).
  - pose proof (identity_mover_roundtrip_expression_free g depth) as moved_free.
    cbv zeta in moved_free. fold H moved in moved_free.
    pose proof (DirectedIdentityMoverFree.identity_raw_disk_free g depth) as free_ctx.
    fold C in free_ctx.
    pose proof (identity_mover_disk_contract g depth gap) as contracted.
    cbv zeta in contracted. fold C in contracted.
    pose proof (DirectedMoverDisk.mover_disk_pasting g depth gap) as pasted.
    fold C in pasted.
    assert (sc : SC (tyat C) (seq 0 (length C)) R).
    { exists [GN 0 [GE (length C-1)]]. exact (directed_mover_disk_unique_source g depth gap). }
    destruct depth as [|depth].
    + change (coherent C (cell Eq g (maps (map var [2]) (var 1)) moved (var 0))).
      apply (map_unique_value_comparison Sigma); try assumption; constructor.
    + pose proof (Logic.proj1 (Logic.proj2 (DirectedMoverDiskValue.mover_disk_head_step g depth))) as hs.
      fold C R in hs. rewrite hs in raw,moved_t,sc |- *.
      apply (directed_unique_value_comparison Sigma); try assumption; [|constructor].
      pose proof (DirectedIdentityMoverFree.identity_raw_disk_top_free g (S depth)) as head_free.
      fold C R in head_free. now rewrite hs in head_free.
Qed.

Theorem identity_mover_roundtrip_typed_given_arguments Sigma Gamma W X g fs t :
  definitions_ok Sigma -> g <= 1 -> identity_mover_arguments_are_typed g (length fs) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let depth := length fs in let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  derivable Sigma (j_tm Gamma (identity_mover_roundtrip g depth H t)
    (cell Eq g (ty_of H) (identity_mover g depth H (image H t)) t)).
Proof.
  intros checked gap ready kinds d H formed typed.
  pose proof (whisk_disk_substitution Sigma Gamma [W] X g fs [] t checked formed typed
    (typed_plugs_done Sigma Gamma [W])) as args.
  cbv zeta in args.
  rewrite (DirectedIdentityMover.identity_mover_disk_shape W X g fs kinds) in args.
  fold H d in args.
  pose proof (Logic.proj1 (Logic.proj1 (substitution_iff _ _ _ _) args)) as ctx.
  destruct (identity_mover_roundtrip_template Sigma g d checked gap ready ctx) as [annotation coherent_annotation].
  pose proof (DirectedIdentityMover.identity_mover_roundtrip_instance Sigma Gamma W X g fs t formed typed kinds) as instance.
  cbv zeta in instance. fold d H in instance.
  rewrite <- instance.
  unfold identity_mover_roundtrip,DirectedIdentityMover.unit_mover_comparison_at.
  exact (reflexivity_apply_coherence Sigma Gamma _ _ _ annotation coherent_annotation args).
Qed.

Theorem identity_mover_arguments_typed g depth :
  g <= 1 -> identity_mover_arguments_are_typed g depth.
Proof.
  intro gap. induction depth as [|depth IH]; intros Sigma Gamma W X fs checked width kinds H formed.
  - destruct fs as [|face fs]; [|discriminate].
    change (derivable Sigma (j_ty Gamma (maps [W] X))) in formed.
    apply maps_formation_iff in formed as [gamma [Xt sources]].
    pose proof (Forall_inv sources) as Wt.
    destruct (directed_mover_formed Sigma g 0 checked gap) as [base _].
    apply substitution_iff. split.
    + exact (type_context _ _ _ base).
    + cbn [identity_mover_arguments output inputs base_of hd directed_mover directed_mover_base mover_context].
      apply arguments_ext_iff. split; [|exact Xt].
      apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact Wt].
  - destruct fs as [|[[k a] b] fs _] using rev_ind; [discriminate|].
    apply Forall_app in kinds as [lower last].
    pose proof (Forall_inv last) as kind. cbn in kind. subst k.
    rewrite length_app in width. cbn [length] in width.
    assert (short : length fs = depth) by lia.
    set (below := Hom (Some ([W],X)) g fs).
    change (derivable Sigma (j_ty Gamma (ty_of (with_face below To a b)))) in formed.
    rewrite reflexivity_type_add_face in formed.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as [A [atype [bt _]]].
    change (derivable Sigma (j_sub Gamma
      (identity_mover_arguments g (S depth) (with_face below To a b))
      (mover_context (directed_mover g (S depth))))).
    rewrite <- short.
    apply identity_mover_extend_arguments; try assumption.
    + pose proof (IH Sigma Gamma W X fs checked short lower A) as prior. now rewrite <- short in prior.
    + now apply identity_mover_native_image_typed.
    + now apply identity_mover_native_image_typed.
    + apply identity_mover_roundtrip_typed_given_arguments; try assumption. now rewrite short.
    + apply identity_mover_roundtrip_typed_given_arguments; try assumption. now rewrite short.
Qed.

Theorem identity_mover_roundtrip_typed Sigma Gamma W X g fs t :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let d := length fs in let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  derivable Sigma (j_tm Gamma (identity_mover_roundtrip g d H t)
    (cell Eq g (ty_of H) (identity_mover g d H (image H t)) t)).
Proof.
  intros checked gap kinds d H formed typed.
  exact (identity_mover_roundtrip_typed_given_arguments Sigma Gamma W X g fs t checked gap
    (identity_mover_arguments_typed g d gap) kinds formed typed).
Qed.
