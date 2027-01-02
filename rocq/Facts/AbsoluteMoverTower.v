(* The directed mover of a parallel prefix, over its generic carrier morphism. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteMoverFaces AbsolutePositiveDelta DirectedMoverCoherence Presupposition AbsoluteMoverTowerPorts AbsoluteNativeMoverTypes AbsoluteParallelSyntax
  AbsoluteParallelTyping AbsolutePositiveDiagonalComparison AbsoluteTerminalIdentity
  DirectedIdentityMover DirectedMoverIdentityPath DirectedMoverSyntax EqualitySubstitutionPath
  OrdinaryMorphismFormation OrdinaryMoverTower RecordedSignatureFormation RenamingSound
  RuleWidths SimultaneousWhiskDiskSyntax SourceSubstitution SubstitutionInduction SubstitutionJudgment.
Import ListNotations.

Fixpoint absolute_native_mover_tower g k i C s :=
  let P := absolute_mover_outer g k C in let N := absolute_mover_outer_width k in
  let W := last s (var 0) in
  match i with
  | 0 => OrdinaryMoverTower [wk N C;wk N W] [C;W] []
  | S i =>
      ordinary_mover_tower_extend P s g i (absolute_mover_raw_type g i C (absolute_mover_prefix k i s))
        (absolute_native_mover_tower g k i C s)
        (absolute_mover_native_port g k i C s true) (absolute_mover_native_port g k i C s false)
  end.

Local Lemma absolute_mover_zero_prefix k s :
  length s = absolute_mover_width k ->
  absolute_mover_prefix k 0 s = [last s (var 0)].
Proof.
  intro width. pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_width k 0 s ltac:(lia) width) as lo.
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_last k 0 s ltac:(lia) width) as apex.
  destruct (absolute_mover_prefix k 0 s) as [|a [|b tail]]; try discriminate.
  cbn [last] in apex. now rewrite apex.
Qed.

Local Lemma absolute_mover_native_base_carrier Sigma Gamma g k C s :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (absolute_mover_outer g k C)))) ->
  derivable Sigma (j_tm Gamma (last s (var 0)) star).
Proof.
  intros checked gap Ct model.
  pose proof (AbsoluteParallelTyping.absolute_parallel_signature_formed Sigma Gamma g k C checked gap Ct)
    as formed.
  inversion formed as [es place ps]; subst es. pose proof (Forall_inv ps) as ctx.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C) as ops.
  destruct (operation_morphism_context_and_identity Sigma checked _ ops) as [_ identity].
  pose proof (identity Gamma Last s ctx model) as idt.
  destruct (AbsoluteMoverTowerPorts.absolute_mover_prefix_models Sigma Gamma g k 0 C s s
    (one_mor Last (entries (absolute_mover_outer g k C)) s) ltac:(lia) model model idt) as [base _].
  cbv zeta in base. pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  rewrite absolute_mover_zero_prefix in base by exact width.
  apply arguments_ext_iff in base as [_ out]. exact out.
Qed.

Local Lemma absolute_mover_base_args Sigma Gamma g C W :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_sub Gamma [C;W] (mover_context (directed_mover g 0))).
Proof.
  intros checked gap Ct Wt. apply substitution_iff. split.
  - destruct (DirectedMoverCoherence.directed_mover_formed Sigma g 0 checked gap) as [source _].
    exact (Presupposition.type_context _ _ _ source).
  - change (derivable Sigma (j_args Gamma [C;W] [star;star])).
    apply arguments_ext_iff. split; [|exact Ct].
    apply arguments_ext_iff. split; [|exact Wt].
    apply arguments_empty_iff. exact (Presupposition.term_context _ _ _ _ Ct).
Qed.

Local Lemma absolute_native_mover_tower_base_typed Sigma Gamma g k C s :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := absolute_mover_outer g k C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  ordinary_mover_tower_typed Sigma Gamma P s g 0 (absolute_native_mover_tower g k 0 C s)
    (absolute_mover_native_open_type g k 0 C s) (absolute_mover_native_center_type g k 0 C s)
    (absolute_mover_raw_type g 0 C (absolute_mover_prefix k 0 s)) /\
  tower_center (absolute_native_mover_tower g k 0 C s) =
    identity_mover_arguments g 0 (absolute_mover_raw_hom g 0 C (absolute_mover_prefix k 0 s)).
Proof.
  intros checked gap Ct P model.
  pose proof (absolute_mover_native_base_carrier Sigma Gamma g k C s checked gap Ct model) as Wt.
  set (W := last s (var 0)). fold W in Wt.
  set (F := morphism_frame P s).
  set (N := absolute_mover_outer_width k).
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_generic_open Sigma Gamma g k C s checked gap Ct model)
    as [frame _]. cbv zeta in frame. fold P F in frame.
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_frame_width g k C s) as klen. fold P F N in klen.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Ct) as weak_C.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Wt) as weak_W.
  rewrite klen in weak_C,weak_W.
  pose proof (arguments_length _ _ _ _ model) as len. rewrite sg_ctx_length in len.
  change (length s = sg_size (parallel_sg g k C)) in len. rewrite AbsoluteParallelTyping.parallel_size in len.
  change (length s = absolute_mover_width k) in len.
  assert (target_width : length (absolute_mover_open_target k) = absolute_mover_width k)
    by (unfold absolute_mover_open_target,vs; now rewrite length_map,length_seq).
  rewrite absolute_mover_zero_prefix by exact len.
  rewrite AbsoluteNativeMoverTypes.absolute_mover_raw_hom_base.
  assert (raw_shape : absolute_mover_raw_type g 0 C [W] = maps [W] C).
  { unfold absolute_mover_raw_type. now rewrite AbsolutePositiveDelta.parallel_first_instance by reflexivity. }
  fold W. rewrite raw_shape. split; [|reflexivity].
  assert (A_shape : absolute_mover_native_open_type g k 0 C s = maps [wk N W] (wk N C)).
  { unfold absolute_mover_native_open_type. rewrite absolute_mover_zero_prefix by exact target_width.
    apply AbsoluteNativeMoverTypes.absolute_mover_image_base. }
  assert (A0_shape : absolute_mover_native_center_type g k 0 C s = maps [W] C).
  { unfold absolute_mover_native_center_type. rewrite absolute_mover_zero_prefix by exact len.
    apply AbsoluteNativeMoverTypes.absolute_mover_image_base. }
  rewrite A_shape,A0_shape.
  assert (center : ordinary_mover_center_args P s (absolute_native_mover_tower g k 0 C s) = [C;W]).
  { change ([mover_at_identity P s (wk N C);mover_at_identity P s (wk N W)] = [C;W]).
    pose proof (AbsoluteMoverTowerPorts.absolute_mover_outer_point_width g k C s len) as size. fold P N in size.
    unfold mover_at_identity. now rewrite <- size, !SourceSubstitution.subst_args_cancel_wk. }
  constructor.
  - apply absolute_mover_base_args; assumption.
  - reflexivity.
  - change (maps [wk N W] (wk N C) = wk_ty (length F) (maps [W] C)).
    now rewrite klen.
  - rewrite center. pose proof (absolute_mover_base_args Sigma Gamma g C W checked gap Ct Wt) as args.
    change (mover_identity_path_typed Sigma Gamma g 0 (maps [W] C) (maps [W] C) [C;W] [] [C;W]).
    constructor; try assumption; try reflexivity; try constructor.
    + exact (complete_substitution_action _ _ _ _ args).
    + reflexivity.
Qed.

Local Lemma absolute_native_mover_type_step g k i C s :
  g<=1 -> i<k -> length s = absolute_mover_width k ->
  let P := absolute_mover_outer g k C in
  let a := absolute_mover_native_port g k i C s true in
  let b := absolute_mover_native_port g k i C s false in
  absolute_mover_native_open_type g k (S i) C s =
    cell To g (absolute_mover_native_open_type g k i C s) (port_pre a) (port_pre b) /\
  absolute_mover_native_center_type g k (S i) C s =
    cell To g (absolute_mover_native_center_type g k i C s)
      (mover_at_identity P s (port_pre a)) (mover_at_identity P s (port_pre b)) /\
  absolute_mover_raw_type g (S i) C (absolute_mover_prefix k (S i) s) =
    cell To g (absolute_mover_raw_type g i C (absolute_mover_prefix k i s)) (port_raw a) (port_raw b).
Proof.
  intros gap bound width P a b.
  set (t := absolute_mover_open_target k).
  assert (tw : length t = absolute_mover_width k)
    by (unfold t,absolute_mover_open_target,vs; now rewrite length_map,length_seq).
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_width k i t ltac:(lia) tw) as twi.
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_width k i s ltac:(lia) width) as swi.
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_port_prefix_shape k i s bound width) as sf.
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_port_prefix_shape k i t bound tw) as tf.
  split.
  - unfold absolute_mover_native_open_type at 1. fold t. rewrite tf.
    exact (AbsoluteNativeMoverTypes.absolute_mover_image_succ _ _ _ _ _ _ _ _ gap twi).
  - split.
    + unfold absolute_mover_native_center_type at 1. rewrite sf.
      rewrite AbsoluteNativeMoverTypes.absolute_mover_image_succ by assumption.
      unfold a,b. rewrite !(AbsoluteMoverTowerPorts.absolute_mover_center_pre g k i C s) by assumption.
      unfold absolute_mover_native_center_type,absolute_mover_image,DirectedIdentityMover.unit_mover_image,inputs.
      rewrite AbsoluteNativeMoverTypes.absolute_mover_raw_hom_base_data by assumption.
      rewrite AbsoluteMoverTowerPorts.absolute_mover_prefix_last by (assumption || lia).
      reflexivity.
    + rewrite sf. unfold absolute_mover_raw_type at 1. rewrite terminal_pair_type by exact swi. reflexivity.
Qed.

Local Lemma absolute_native_mover_slot_gaps g k i C s :
  g <= 1 -> i<=k -> length s = absolute_mover_width k ->
  let A := absolute_mover_native_open_type g k i C s in
  let A0 := absolute_mover_native_center_type g k i C s in
  let B := absolute_mover_raw_type g i C (absolute_mover_prefix k i s) in
  let j := absolute_mover_observation_gap g i in
  side_holds (s_gap Eq j A) /\ side_holds (s_gap Eq j A0) /\ side_holds (s_gap Eq g B) /\ of_maps B.
Proof.
  intros gap bound width A A0 B j.
  assert (based : of_maps B).
  { unfold B.
    set (u := absolute_mover_prefix k i s).
    pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_width k i s bound width) as uw. fold u in uw.
    clearbody u. clear - uw. revert u uw.
    induction i as [|i IH]; intros u len.
    - destruct u as [|W [|a u]]; try discriminate. unfold absolute_mover_raw_type.
      now rewrite AbsolutePositiveDelta.parallel_first_instance by reflexivity.
    - destruct u as [|b [|a u]]; cbn [length] in len; try (unfold absolute_mover_width in len; lia).
      unfold absolute_mover_raw_type at 1. rewrite terminal_pair_type by (unfold absolute_mover_width in len; lia).
      exact (IH u ltac:(unfold absolute_mover_width in len |- *; lia)). }
  split; [|split; [|split; [|exact based]]].
  all: destruct i as [|i].
  all: try (destruct (absolute_native_mover_type_step g k i C s gap ltac:(lia) width) as [s1 [s2 s3]];
    unfold A,A0,B,j; first [rewrite s1|rewrite s2|rewrite s3]; cbn [absolute_mover_observation_gap side_holds];
      split; [discriminate|reflexivity]).
  - unfold A,absolute_mover_native_open_type. rewrite absolute_mover_zero_prefix.
    + rewrite AbsoluteNativeMoverTypes.absolute_mover_image_base. cbn [j absolute_mover_observation_gap side_holds length].
      split; [discriminate|lia].
    + unfold absolute_mover_open_target,vs. now rewrite length_map,length_seq.
  - unfold A0,absolute_mover_native_center_type. rewrite absolute_mover_zero_prefix by assumption.
    rewrite AbsoluteNativeMoverTypes.absolute_mover_image_base. cbn [j absolute_mover_observation_gap side_holds length].
    split; [discriminate|lia].
  - unfold B. rewrite absolute_mover_zero_prefix by assumption.
    unfold absolute_mover_raw_type. rewrite AbsolutePositiveDelta.parallel_first_instance by reflexivity.
    change (side_holds (s_gap Eq g (maps [last s (var 0)] C))).
    cbn [side_holds length]. split; [discriminate|lia].
Qed.

Theorem absolute_native_mover_tower_typed Sigma Gamma g k C s i :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := absolute_mover_outer g k C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) -> i<=k ->
  let t := absolute_native_mover_tower g k i C s in
  let lo := absolute_mover_prefix k i s in
  ordinary_mover_tower_typed Sigma Gamma P s g i t
    (absolute_mover_native_open_type g k i C s) (absolute_mover_native_center_type g k i C s)
    (absolute_mover_raw_type g i C lo) /\
  tower_center t = identity_mover_arguments g i (absolute_mover_raw_hom g i C lo).
Proof.
  intros checked gap Ct P model bound.
  induction i as [|i IH].
  - exact (absolute_native_mover_tower_base_typed Sigma Gamma g k C s checked gap Ct model).
  - destruct (IH ltac:(lia)) as [current canonical].
    cbv zeta in current,canonical. fold P in current.
    set (lo := absolute_mover_prefix k i s).
    set (H := absolute_mover_raw_hom g i C lo).
    set (t := absolute_native_mover_tower g k i C s).
    set (A := absolute_mover_native_open_type g k i C s).
    set (A0 := absolute_mover_native_center_type g k i C s).
    set (B := absolute_mover_raw_type g i C lo).
    set (a := absolute_mover_native_port g k i C s true).
    set (b := absolute_mover_native_port g k i C s false).
    fold lo H t in canonical. fold lo t A A0 B in current.
    pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
    change (length s = sg_size (parallel_sg g k C)) in width.
    rewrite AbsoluteParallelTyping.parallel_size in width. change (length s = absolute_mover_width k) in width.
    assert (lt : i < k) by lia.
    pose proof (absolute_mover_native_port_typed Sigma Gamma g k i C s true t checked gap lt Ct model canonical) as atyped.
    pose proof (absolute_mover_native_port_typed Sigma Gamma g k i C s false t checked gap lt Ct model canonical) as btyped.
    cbv zeta in atyped,btyped. fold P A A0 B a b in atyped,btyped.
    destruct (absolute_native_mover_slot_gaps g k i C s gap ltac:(lia) width) as (ag & a0g & bg & based).
    cbv zeta in ag,a0g,bg,based. fold A in ag. fold A0 in a0g. fold B in bg,based.
    pose proof (absolute_parallel_signature_formed Sigma Gamma g k C checked gap Ct) as formed.
    inversion formed as [es place ps]; subst es. pose proof (Forall_inv ps) as ctx.
    pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C) as fragment.
    pose proof (ordinary_mover_tower_extend_typed Sigma Gamma Last (entries P) s g i t A A0 B a b
      checked gap fragment based ctx model current atyped btyped ag ag a0g a0g bg) as next.
    cbv zeta in next. change (Sg Last (entries P)) with P in next.
    destruct (absolute_native_mover_type_step g k i C s gap lt width) as [s1 [s2 s3]].
    cbv zeta in s1,s2,s3. fold P a b in s1,s2,s3. fold A in s1. fold A0 in s2. fold lo B in s3.
    split.
    + cbv zeta. rewrite s1,s2,s3. exact next.
    + cbv zeta.
      pose proof (AbsoluteMoverTowerPorts.absolute_mover_port_prefix_shape k i s lt width) as raw.
      change (absolute_mover_prefix k (S i) s = port_raw b :: port_raw a :: lo) in raw.
      rewrite raw,AbsoluteNativeMoverTypes.absolute_mover_raw_hom_succ
        by (apply AbsoluteMoverTowerPorts.absolute_mover_prefix_width; [lia|exact width]).
      fold H.
      pose proof (AbsoluteMoverTowerPorts.absolute_mover_prefix_width k i s ltac:(lia) width) as lw. fold lo in lw.
      pose proof (AbsoluteMoverTowerPorts.absolute_mover_raw_hom_faces g i C lo lw) as hom. fold H in hom.
      set (fs := AbsoluteMoverFaces.native_source_faces i lo). fold fs in hom.
      assert (flen : length fs = i) by (unfold fs,AbsoluteMoverFaces.native_source_faces; now rewrite length_map,length_seq).
      pose proof (DirectedIdentityMover.identity_mover_arguments_snoc (last lo (var 0)) C g fs (port_raw a) (port_raw b))
        as snoc. cbv zeta in snoc. rewrite flen, <- hom in snoc. rewrite snoc.
      change ([port_canonical b;port_canonical a;port_raw b;port_raw a;mover_at_identity P s (port_pre b);
        mover_at_identity P s (port_pre a)] ++ tower_center t =
        [identity_mover_roundtrip g i H (port_raw b);identity_mover_roundtrip g i H (port_raw a);
          port_raw b;port_raw a;DirectedIdentityMover.unit_mover_image H (port_raw b);
          DirectedIdentityMover.unit_mover_image H (port_raw a)] ++ identity_mover_arguments g i H).
      rewrite canonical.
      pose proof (AbsoluteMoverTowerPorts.absolute_mover_center_pre g k i C s true lt width) as pa.
      pose proof (AbsoluteMoverTowerPorts.absolute_mover_center_pre g k i C s false lt width) as pb.
      cbv zeta in pa,pb. fold P a b lo H in pa,pb. now rewrite pa,pb.
Qed.
