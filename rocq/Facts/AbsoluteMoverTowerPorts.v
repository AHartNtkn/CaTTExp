(* The two native observation ports at each level of the ordinary parallel frame. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteMoverFaces DirectedIdentityMoverRoundtrip ReflexivityEquality ResultTypeFormation RenamingSound EqualitySubstitutionPath CompleteSubstitution RenamingSyntax SignatureContextSubstitution AbsoluteNativeMoverField AbsoluteNativeMoverTypes AbsoluteParallelCarriedPrefix
  AbsoluteParallelConeReadout AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDiagonalComparison
  AbsolutePositiveRepeat AbsolutePositiveSectionComparison CarrierSourceFormation ConeSubstitution DirectedIdentityMover
  DirectedMoverSyntax MorphismPrefixFormation MorphismTelescopeFormation OperationFramePlugs
  OrdinaryMorphismFormation OrdinaryMoverTower RecordedSignatureFormation RecordedSignatureSyntax
  RuleWidths SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition absolute_mover_outer g k C := parallel_sg g k C.
Definition absolute_mover_width k := S (2*k).
Definition absolute_mover_outer_width k := absolute_mover_width k + absolute_mover_width k.
Definition absolute_mover_prefix_drop k i := 2*(k-i).
Definition absolute_mover_prefix k i (s : list tm) := skipn (absolute_mover_prefix_drop k i) s.
Definition absolute_mover_open_target k := vs (absolute_mover_width k) (absolute_mover_width k).
Definition absolute_mover_open_arrow k := vs 0 (absolute_mover_width k).

Local Lemma absolute_mover_frame_width g k C s :
  length (morphism_frame (absolute_mover_outer g k C) s) = absolute_mover_outer_width k.
Proof.
  unfold absolute_mover_outer,absolute_mover_outer_width,absolute_mover_width.
  rewrite morphism_frame_width,AbsoluteParallelTyping.parallel_size,AbsoluteParallelConeReadout.parallel_field_total_mor.
  lia.
Qed.

Local Lemma absolute_mover_wk_outer l g k C :
  wk_sg l (absolute_mover_outer g k C) = absolute_mover_outer g k (wk l C).
Proof.
  unfold absolute_mover_outer. rewrite ConeSubstitution.wk_sg_as_sub,absolute_parallel_substitution.
  unfold shift_variables. now rewrite <- wk_as_sub.
Qed.

Local Lemma absolute_mover_generic_open Sigma Gamma g k C s :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := absolute_mover_outer g k C in let F := morphism_frame P s in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  let W := absolute_mover_outer g k (wk (absolute_mover_outer_width k) C) in
  let u := wks (absolute_mover_outer_width k) s in
  let t := absolute_mover_open_target k in let h := absolute_mover_open_arrow k in
  derivable Sigma (j_ctx (F++Gamma)) /\
  derivable Sigma (j_args (F++Gamma) u (sg_ctx (entries W))) /\
  derivable Sigma (j_args (F++Gamma) t (sg_ctx (entries W))) /\
  derivable Sigma (j_args (F++Gamma) h (mor_ctx W u t (one_mor Last (entries W) u))).
Proof.
  intros checked gap Ct P F model W u t h.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g k C checked gap Ct) as formed.
  inversion formed as [es place ps]; subst es.
  pose proof (Forall_inv ps) as ctx.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C) as fragment.
  destruct (operation_morphism_contraction_formation Sigma Gamma Last (entries P) s
    checked fragment ctx model) as [_ [frame _]].
  change (Sg Last (entries P)) with P in frame. fold F in frame.
  split; [exact frame|].
  pose proof (operation_frame_generic_arguments Sigma Gamma Last (entries P) s
    checked fragment model frame) as generic.
  cbv zeta in generic. change (Sg Last (entries P)) with P in generic. fold F in generic.
  assert (sz : sg_size P = absolute_mover_width k) by apply AbsoluteParallelTyping.parallel_size.
  assert (mz : sg_mor P = absolute_mover_width k).
  { unfold P,absolute_mover_outer. rewrite AbsoluteParallelConeReadout.parallel_field_total_mor.
    unfold absolute_mover_width. lia. }
  rewrite sz,mz in generic.
  fold (absolute_mover_outer_width k) in generic.
  assert (shifted : wk_sg (absolute_mover_outer_width k) P = W) by now apply absolute_mover_wk_outer.
  rewrite shifted in generic. exact (Logic.proj2 generic).
Qed.

Local Lemma absolute_mover_prefix_models Sigma Gamma g k i C s tau h :
  i <= k ->
  let P := absolute_mover_outer g k C in let Q := absolute_mover_outer g i C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  derivable Sigma (j_args Gamma tau (sg_ctx (entries P))) ->
  derivable Sigma (j_args Gamma h (mor_ctx P s tau (one_mor Last (entries P) s))) ->
  let lo := absolute_mover_prefix k i s in let lt := absolute_mover_prefix k i tau in
  let lh := absolute_mover_prefix k i h in
  derivable Sigma (j_args Gamma lo (sg_ctx (entries Q))) /\
  derivable Sigma (j_args Gamma lt (sg_ctx (entries Q))) /\
  derivable Sigma (j_args Gamma lh (mor_ctx Q lo lt (one_mor Last (entries Q) lo))).
Proof.
  intros bound P Q source target morph lo lt lh.
  destruct (AbsoluteParallelConeReadout.parallel_fields_suffix g k i C bound) as (newer & len & shape).
  change (entries P = AbsoluteParallelConeReadout.fields newer ++ entries Q) in shape. rewrite shape in source,target,morph.
  assert (psg : P = Sg Last (AbsoluteParallelConeReadout.fields newer ++ entries Q)).
  { exact (f_equal (Sg Last) shape). }
  assert (morph0 : derivable Sigma (j_args Gamma h (mor_ctx
    (Sg Last (AbsoluteParallelConeReadout.fields newer ++ entries Q)) s tau
    (one_mor Last (AbsoluteParallelConeReadout.fields newer ++ entries Q) s))))
    by (rewrite psg in morph; exact morph).
  pose proof (typed_signature_arguments_at_prefix Sigma Gamma Last _ _ s tau h source target morph0) as prefix.
  cbv zeta in prefix. fold Q in prefix.
  assert (entry_width : total entry_size (AbsoluteParallelConeReadout.fields newer) = length newer).
  { clear - newer; induction newer as [|A rest IH]; [reflexivity|].
    change (S (total entry_size (AbsoluteParallelConeReadout.fields rest)) = S (length rest)). now rewrite IH. }
  assert (mor_width : total mor_size (AbsoluteParallelConeReadout.fields newer) = length newer).
  { clear - newer; induction newer as [|A rest IH]; [reflexivity|].
    change (S (total mor_size (AbsoluteParallelConeReadout.fields rest)) = S (length rest)). now rewrite IH. }
  rewrite entry_width,mor_width,len in prefix. exact prefix.
Qed.

Local Lemma absolute_mover_open_models_instance k h tau :
  length h = absolute_mover_width k -> length tau = absolute_mover_width k ->
  map (sub (at_ (h++tau))) (absolute_mover_open_target k) = tau /\
  map (sub (at_ (h++tau))) (absolute_mover_open_arrow k) = h.
Proof.
  intros hlen tlen. unfold absolute_mover_open_target,absolute_mover_open_arrow.
  split.
  - rewrite <- tlen at 2. rewrite <- hlen at 1. apply nth_ext with (d := var 0) (d' := var 0).
    + unfold vs. now rewrite !length_map,length_seq.
    + intros i bound. unfold vs in bound |- *. rewrite !length_map,length_seq in bound.
      rewrite map_map.
      rewrite (nth_indep _ _ (sub (at_ (h++tau)) (var 0))) by now rewrite length_map,length_seq.
      rewrite map_nth with (d:=0),seq_nth by exact bound. cbn [sub tr_tm].
      unfold at_. rewrite (nth_indep _ _ (var 0)) by (rewrite length_app; lia).
      rewrite app_nth2 by lia. now replace (length h + i - length h) with i by lia.
  - rewrite <- hlen at 1. change (sub_args (at_ (h++tau)) (vs 0 (length h)) = h).
    apply nth_ext with (d := var 0) (d' := var 0).
    + unfold sub_args,vs. now rewrite !length_map,length_seq.
    + intros i bound. unfold sub_args,vs in bound |- *. rewrite !length_map,length_seq in bound.
      rewrite map_map.
      rewrite (nth_indep _ _ (sub (at_ (h++tau)) (var 0))) by now rewrite length_map,length_seq.
      rewrite map_nth with (d:=0),seq_nth by exact bound. cbn [sub tr_tm Nat.add].
      unfold at_. rewrite (nth_indep _ _ (var 0)) by (rewrite length_app; lia).
      now rewrite app_nth1.
Qed.

Local Lemma absolute_mover_outer_identity g k C s :
  length s = absolute_mover_width k ->
  map (mover_at_identity (absolute_mover_outer g k C) s) (absolute_mover_open_target k) = s /\
  map (mover_at_identity (absolute_mover_outer g k C) s) (absolute_mover_open_arrow k) =
    one_mor Last (entries (absolute_mover_outer g k C)) s.
Proof.
  intro width. set (P := absolute_mover_outer g k C).
  set (ids := one_mor Last (entries P) s).
  assert (iw : length ids = absolute_mover_width k).
  { unfold ids,P,absolute_mover_outer. rewrite one_mor_length.
    change (sg_mor (parallel_sg g k C) = absolute_mover_width k).
    rewrite AbsoluteParallelConeReadout.parallel_field_total_mor. unfold absolute_mover_width. lia. }
  unfold absolute_mover_open_target,absolute_mover_open_arrow,mover_at_identity,morphism_point.
  change (map (sub (at_ (ids++s))) (vs (absolute_mover_width k) (absolute_mover_width k)) = s /\
    map (sub (at_ (ids++s))) (vs 0 (absolute_mover_width k)) = ids).
  now apply absolute_mover_open_models_instance.
Qed.

Local Lemma absolute_mover_outer_point_width g k C s :
  length s = absolute_mover_width k ->
  length (morphism_point (absolute_mover_outer g k C) s) = absolute_mover_outer_width k.
Proof.
  intro width. unfold morphism_point. rewrite length_app,one_mor_length,width.
  change (sg_mor (parallel_sg g k C) + absolute_mover_width k = absolute_mover_outer_width k).
  rewrite AbsoluteParallelConeReadout.parallel_field_total_mor.
  unfold absolute_mover_outer_width,absolute_mover_width. lia.
Qed.

Local Lemma absolute_mover_prefix_width k i s :
  i <= k -> length s = absolute_mover_width k ->
  length (absolute_mover_prefix k i s) = absolute_mover_width i.
Proof. intros bound len. unfold absolute_mover_prefix,absolute_mover_prefix_drop,absolute_mover_width in *. rewrite length_skipn,len. lia. Qed.

Local Lemma absolute_mover_prefix_succ k i s :
  i < k -> absolute_mover_prefix k i s = skipn 2 (absolute_mover_prefix k (S i) s).
Proof.
  intro lt. unfold absolute_mover_prefix,absolute_mover_prefix_drop.
  rewrite <- MorphismPrefixFormation.skipn_sum. replace (2*(k-S i)+2) with (2*(k-i)) by lia. reflexivity.
Qed.

Local Lemma absolute_mover_prefix_last k i s :
  i <= k -> length s = absolute_mover_width k ->
  last (absolute_mover_prefix k i s) (var 0) = last s (var 0).
Proof.
  intros bound len. unfold absolute_mover_prefix.
  assert (lt : absolute_mover_prefix_drop k i < length s).
  { unfold absolute_mover_prefix_drop. rewrite len. unfold absolute_mover_width. lia. }
  clear len. revert s lt. induction (absolute_mover_prefix_drop k i) as [|n IH]; intros [|x s] lt; try reflexivity; try (cbn in lt; lia).
  cbn [skipn]. rewrite IH by (cbn in lt; lia).
  destruct s; [cbn in lt; lia|reflexivity].
Qed.

Definition absolute_mover_port_value k i (first : bool) s :=
  at_ (absolute_mover_prefix k (S i) s) (if first then 1 else 0).
Definition absolute_mover_port_prefix k i (first : bool) s :=
  if first then absolute_mover_prefix k i s else tl (absolute_mover_prefix k (S i) s).

Definition absolute_mover_native_port g k i C s first :=
  let C' := wk (absolute_mover_outer_width k) C in let W := last s (var 0) in
  let tau := absolute_mover_open_target k in let h := absolute_mover_open_arrow k in
  let x := absolute_mover_port_value k i first s in
  let u := absolute_mover_image g i C' (absolute_mover_prefix k i tau)
    (wk (absolute_mover_outer_width k) W) (last h (var 0)) (absolute_mover_port_value k i first tau) in
  let v := absolute_mover_carried_field g i C' first
    (wks (absolute_mover_outer_width k) (absolute_mover_port_prefix k i first s))
    (absolute_mover_port_prefix k i first tau) (absolute_mover_port_prefix k i first h)
    (wk (absolute_mover_outer_width k) x) in
  let q := absolute_mover_port_value k i first h in
  let H := absolute_mover_raw_hom g i C (absolute_mover_prefix k i s) in
  MoverObservationPort x u v q (absolute_mover_observation_gap g i) (identity_mover_roundtrip g i H x).

Definition absolute_mover_native_open_type g k i C s :=
  absolute_mover_image_type g i (wk (absolute_mover_outer_width k) C)
    (absolute_mover_prefix k i (absolute_mover_open_target k))
    (wk (absolute_mover_outer_width k) (last s (var 0))) (last (absolute_mover_open_arrow k) (var 0)).

Local Lemma absolute_mover_port_prefix_shape k i s :
  i < k -> length s = absolute_mover_width k ->
  absolute_mover_prefix k (S i) s =
  absolute_mover_port_value k i false s :: absolute_mover_port_value k i true s :: absolute_mover_prefix k i s.
Proof.
  intros bound width. pose proof (absolute_mover_prefix_width k (S i) s ltac:(lia) width) as len.
  pose proof (absolute_mover_prefix_succ k i s bound) as tail.
  unfold absolute_mover_port_value. rewrite tail.
  destruct (absolute_mover_prefix k (S i) s) as [|q [|p rest]]; cbn [length] in len; try (unfold absolute_mover_width in len; lia).
  reflexivity.
Qed.

Local Lemma absolute_mover_mapped_port f k i (first : bool) s :
  i<k -> length s = absolute_mover_width k ->
  absolute_mover_port_value k i first (map f s) = f (absolute_mover_port_value k i first s).
Proof.
  intros bound width. unfold absolute_mover_port_value,absolute_mover_prefix. rewrite skipn_map.
  pose proof (absolute_mover_prefix_width k (S i) s ltac:(lia) width) as len. unfold absolute_mover_prefix in len.
  destruct (skipn (absolute_mover_prefix_drop k (S i)) s) as [|a [|b tail]]; cbn [length] in len;
    try (unfold absolute_mover_width in len; lia). now destruct first.
Qed.

Local Lemma absolute_mover_before_width k i first s :
  i < k -> length s = absolute_mover_width k ->
  length (absolute_mover_port_prefix k i first s) = (if first then absolute_mover_width i else S (absolute_mover_width i)).
Proof.
  intros bound width. unfold absolute_mover_port_prefix. destruct first.
  - now apply absolute_mover_prefix_width; [lia|].
  - rewrite absolute_mover_port_prefix_shape by assumption.
    cbn [tl length]. rewrite absolute_mover_prefix_width by (try assumption; lia). reflexivity.
Qed.

Local Lemma absolute_mover_before_last k i first s :
  i<k -> length s = absolute_mover_width k ->
  last (absolute_mover_port_prefix k i first s) (var 0) = last s (var 0).
Proof.
  intros bound width. unfold absolute_mover_port_prefix. destruct first.
  - now apply absolute_mover_prefix_last; [lia|].
  - rewrite <- (absolute_mover_prefix_last k i s) by (try assumption; lia).
    pose proof (absolute_mover_prefix_width k i s ltac:(lia) width) as len.
    rewrite absolute_mover_port_prefix_shape by assumption.
    destruct (absolute_mover_prefix k i s); [discriminate|reflexivity].
Qed.

Local Lemma absolute_mover_port_native_prefix k i first s :
  i<k -> length s = absolute_mover_width k ->
  absolute_mover_pair_prefix first (absolute_mover_port_prefix k i first s) = absolute_mover_prefix k i s.
Proof.
  intros bound width. unfold absolute_mover_port_prefix,absolute_mover_pair_prefix.
  destruct first; [reflexivity|]. now rewrite absolute_mover_port_prefix_shape by assumption.
Qed.

Local Lemma absolute_mover_before_map f k i first s :
  absolute_mover_port_prefix k i first (map f s) = map f (absolute_mover_port_prefix k i first s).
Proof. unfold absolute_mover_port_prefix,absolute_mover_prefix. destruct first; rewrite skipn_map; [reflexivity|]. now destruct (skipn _ s). Qed.

Local Lemma absolute_mover_port_field_models Sigma Gamma g k i C first s tau h :
  i<k ->
  let R := absolute_mover_outer g k C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries R))) ->
  derivable Sigma (j_args Gamma tau (sg_ctx (entries R))) ->
  derivable Sigma (j_args Gamma h (mor_ctx R s tau (one_mor Last (entries R) s))) ->
  let P := absolute_mover_field_prefix g i C first in let A := absolute_mover_field_annotation g i C first in
  let lo := absolute_mover_port_prefix k i first s in
  let lt := absolute_mover_port_prefix k i first tau in
  let lh := absolute_mover_port_prefix k i first h in
  let x := absolute_mover_port_value k i first s in
  let y := absolute_mover_port_value k i first tau in
  let c := absolute_mover_port_value k i first h in
  let Q := Sg Last (field A [Some 1]::entries P) in
  derivable Sigma (j_args Gamma (x::lo) (sg_ctx (entries Q))) /\
  derivable Sigma (j_args Gamma (y::lt) (sg_ctx (entries Q))) /\
  derivable Sigma (j_args Gamma (c::lh) (mor_ctx Q (x::lo) (y::lt) (one_mor Last (entries Q) (x::lo)))) /\
  derivable Sigma (j_args Gamma lh (mor_ctx P lo lt (one_mor Last (entries P) lo))).
Proof.
  intros bound R source target morph P A lo lt lh x y c Q.
  pose proof (arguments_length _ _ _ _ source) as sw. rewrite sg_ctx_length in sw.
  pose proof (arguments_length _ _ _ _ target) as tw. rewrite sg_ctx_length in tw.
  change (length s = sg_size (parallel_sg g k C)) in sw.
  change (length tau = sg_size (parallel_sg g k C)) in tw.
  rewrite AbsoluteParallelTyping.parallel_size in sw,tw.
  pose proof (arguments_length _ _ _ _ morph) as hw. rewrite mor_ctx_length in hw.
  change (length h = sg_mor (parallel_sg g k C)) in hw.
  rewrite AbsoluteParallelConeReadout.parallel_field_total_mor in hw.
  assert (hw0 : length h = absolute_mover_width k) by (unfold absolute_mover_width; lia).
  destruct (absolute_mover_prefix_models Sigma Gamma g k (S i) C s tau h ltac:(lia)
    source target morph) as (whole_s & whole_t & whole_h).
  cbv zeta in whole_s,whole_t,whole_h.
  set (J := absolute_mover_outer g (S i) C).
  fold J in whole_s,whole_t,whole_h.
  assert (entries_J : entries J = field (absolute_parallel_second_ty g i C) [Some 1] :: entries (cell_sg g i C)).
  { unfold J,absolute_mover_outer. now rewrite absolute_parallel_entries_step,absolute_cell_entries. }
  assert (Js : J = Sg Last (entries J)) by reflexivity.
  change (Sg Last (entries J)) with J in whole_h.
  rewrite (absolute_mover_port_prefix_shape k i s bound sw) in whole_s,whole_h.
  rewrite (absolute_mover_port_prefix_shape k i tau bound tw) in whole_t,whole_h.
  rewrite (absolute_mover_port_prefix_shape k i h bound hw0) in whole_h.
  assert (typed_head : derivable Sigma (j_args Gamma (x::lo) (sg_ctx (entries Q))) /\
    derivable Sigma (j_args Gamma (y::lt) (sg_ctx (entries Q))) /\
    derivable Sigma (j_args Gamma (c::lh) (mor_ctx Q (x::lo) (y::lt) (one_mor Last (entries Q) (x::lo))))).
  { unfold Q,A,P,lo,lt,lh,x,y,c,absolute_mover_field_annotation,absolute_mover_field_prefix,absolute_mover_port_prefix.
    destruct first.
    - rewrite Js,entries_J in whole_h. rewrite entries_J in whole_s,whole_t.
      set (tail := entries (cell_sg g i C)).
      set (top := field (absolute_parallel_second_ty g i C) [Some 1]).
      change (top::tail) with ([top]++tail) in whole_s,whole_t,whole_h.
      destruct (typed_signature_arguments_at_prefix Sigma (Gamma) Last [top] tail _ _ _
        whole_s whole_t whole_h) as (sub_s & sub_t & sub_h).
      cbv zeta in sub_s,sub_t,sub_h. unfold top,tail in *.
      cbn [total entry_size mor_size skipn] in sub_s,sub_t,sub_h.
      rewrite absolute_cell_entries in sub_s,sub_t,sub_h.
      exact (conj sub_s (conj sub_t sub_h)).
    - rewrite !absolute_mover_port_prefix_shape by assumption. cbn [tl].
      rewrite Js,entries_J in whole_h. rewrite entries_J in whole_s,whole_t.
      exact (conj whole_s (conj whole_t whole_h)). }
  destruct typed_head as (head_s & head_t & head_h).
  split; [exact head_s|]. split; [exact head_t|]. split; [exact head_h|].
  unfold Q in head_h. cbn [entries] in head_h.
  change (field A [Some 1]::entries P) with ([field A [Some 1]]++entries P) in head_s,head_t,head_h.
  destruct (typed_signature_arguments_at_prefix Sigma Gamma Last [field A [Some 1]] (entries P)
    _ _ _ head_s head_t head_h) as (_ & _ & suffix).
  cbv zeta in suffix. cbn [total entry_size mor_size skipn] in suffix.
  assert (Pshape : Sg Last (entries P) = P) by (destruct first; reflexivity).
  rewrite Pshape in suffix.
  exact suffix.
Qed.

Local Lemma absolute_mover_native_open_instance g k i C s tau h :
  i<=k -> length tau = absolute_mover_width k -> length h = absolute_mover_width k ->
  (absolute_mover_native_open_type g k i C s)[^h++tau] =
  absolute_mover_image_type g i C (absolute_mover_prefix k i tau) (last s (var 0)) (last h (var 0)).
Proof.
  intros bound tw hw.
  destruct (absolute_mover_open_models_instance k h tau hw tw) as [tgt arrow].
  assert (size : length (h++tau) = absolute_mover_outer_width k)
    by (rewrite length_app,hw,tw; reflexivity).
  assert (tw0 : length (absolute_mover_open_target k) = absolute_mover_width k)
    by (unfold absolute_mover_open_target,vs; now rewrite length_map,length_seq).
  assert (hw0 : absolute_mover_open_arrow k <> [])
    by (unfold absolute_mover_open_arrow,vs,absolute_mover_width; discriminate).
  unfold absolute_mover_native_open_type.
  rewrite absolute_mover_image_type_substitution by now apply absolute_mover_prefix_width.
  rewrite <- size at 1 2. rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold absolute_mover_prefix. rewrite <- skipn_map,tgt.
  rewrite <- (ConeSubstitution.map_last_nonempty (sub (at_ (h++tau))) (absolute_mover_open_arrow k) (var 0) (var 0) hw0).
  now rewrite arrow.
Qed.

Local Lemma absolute_mover_native_identity_last g k C s :
  length s = absolute_mover_width k ->
  last (one_mor Last (entries (absolute_mover_outer g k C)) s) (var 0) = id_ob (last s (var 0)).
Proof.
  intro width. exact (AbsoluteNativeMoverField.absolute_mover_field_last g k C true s width I).
Qed.

Local Lemma absolute_mover_center_pre g k i C s first :
  i<k -> length s = absolute_mover_width k ->
  let P := absolute_mover_outer g k C in
  let port := absolute_mover_native_port g k i C s first in
  let H := absolute_mover_raw_hom g i C (absolute_mover_prefix k i s) in
  mover_at_identity P s (port_pre port) = DirectedIdentityMover.unit_mover_image H (port_raw port).
Proof.
  intros bound width P port H.
  destruct (absolute_mover_outer_identity g k C s width) as [tgt arrow].
  pose proof (absolute_mover_outer_point_width g k C s width) as ps. fold P in ps.
  assert (tw : length (absolute_mover_open_target k) = absolute_mover_width k)
    by (unfold absolute_mover_open_target,vs; now rewrite length_map,length_seq).
  assert (hw : absolute_mover_open_arrow k <> [])
    by (unfold absolute_mover_open_arrow,vs,absolute_mover_width; discriminate).
  unfold port,absolute_mover_native_port. cbn [port_pre port_raw].
  unfold mover_at_identity.
  rewrite absolute_mover_image_substitution by (apply absolute_mover_prefix_width; [lia|assumption]).
  rewrite <- ps at 1 2. rewrite !SourceSubstitution.subst_args_cancel_wk.
  assert (tail : map (sub (at_ (morphism_point P s))) (absolute_mover_prefix k i (absolute_mover_open_target k)) =
    absolute_mover_prefix k i s).
  { unfold absolute_mover_prefix. rewrite <- skipn_map. exact (f_equal (skipn (absolute_mover_prefix_drop k i)) tgt). }
  fold P in tgt,arrow. rewrite tail.
  unfold mover_at_identity in tgt,arrow.
  change (map (sub (at_ (morphism_point P s))) (absolute_mover_open_arrow k) =
    one_mor Last (entries P) s) in arrow.
  change (map (sub (at_ (morphism_point P s))) (absolute_mover_open_target k) = s) in tgt.
  rewrite <- (ConeSubstitution.map_last_nonempty (sub (at_ (morphism_point P s))) (absolute_mover_open_arrow k) (var 0) (var 0) hw),arrow.
  pose proof (absolute_mover_native_identity_last g k C s width) as id. fold P in id. rewrite id.
  rewrite <- absolute_mover_mapped_port by assumption. rewrite tgt.
  unfold absolute_mover_image. fold H. unfold DirectedIdentityMover.unit_mover_image,inputs.
  assert (base : base_of H = Some ([last s (var 0)],C)).
  { unfold H. rewrite AbsoluteNativeMoverTypes.absolute_mover_raw_hom_base_data
      by (apply absolute_mover_prefix_width; [lia|assumption]).
    now rewrite absolute_mover_prefix_last by lia || assumption. }
  now rewrite base.
Qed.

Definition absolute_mover_native_center_type g k i C s :=
  absolute_mover_image_type g i C (absolute_mover_prefix k i s) (last s (var 0)) (id_ob (last s (var 0))).

Local Lemma absolute_mover_native_center_type_instance g k i C s :
  i<=k -> length s = absolute_mover_width k ->
  (absolute_mover_native_open_type g k i C s)[^morphism_point (absolute_mover_outer g k C) s] =
    absolute_mover_native_center_type g k i C s.
Proof.
  intros bound width. unfold morphism_point.
  set (a := one_mor Last (entries (absolute_mover_outer g k C)) s).
  assert (aw : length a = absolute_mover_width k).
  { unfold a. rewrite one_mor_length. change (sg_mor (parallel_sg g k C) = absolute_mover_width k).
    rewrite AbsoluteParallelConeReadout.parallel_field_total_mor. unfold absolute_mover_width. lia. }
  change ((absolute_mover_native_open_type g k i C s)[^a++s] = absolute_mover_native_center_type g k i C s).
  rewrite absolute_mover_native_open_instance by assumption.
  unfold a,absolute_mover_native_center_type. now rewrite absolute_mover_native_identity_last by assumption.
Qed.

Local Lemma absolute_mover_raw_hom_faces g i C s :
  length s = absolute_mover_width i ->
  absolute_mover_raw_hom g i C s =
  Hom (Some ([last s (var 0)],C)) g (AbsoluteMoverFaces.native_source_faces i s).
Proof.
  intros width. destruct i as [|i].
  - destruct s as [|W [|a s]]; try discriminate. apply AbsoluteNativeMoverTypes.absolute_mover_raw_hom_base.
  - unfold absolute_mover_raw_hom,absolute_mover_raw_type.
    rewrite AbsoluteMoverFaces.native_source_type by exact width.
    rewrite ReflexivityEquality.positive_view_ty_of.
    + reflexivity.
    + unfold dim,AbsoluteMoverFaces.native_source_faces. cbn [faces]. rewrite length_map,length_seq. lia.
Qed.

Local Lemma relative_substitute_typed Sigma Gamma F ts t A :
  definitions_ok Sigma -> derivable Sigma (j_ctx (F++Gamma)) ->
  derivable Sigma (j_args Gamma ts F) ->
  derivable Sigma (j_tm (F++Gamma) t A) ->
  derivable Sigma (j_tm Gamma (t[!ts]) (A[^ts])).
Proof.
  intros checked frame actual typed.
  pose proof (relative_argument_action Sigma Gamma F ts frame actual) as action.
  pose proof (CompleteSubstitution.derivable_substitution_aligned Sigma checked _ typed (F++Gamma) Gamma
    [] (at_ ts) eq_refl action) as result.
  change (derivable Sigma (j_tm Gamma (sub (up_sub 0 (at_ ts)) t) (sub_ty (up_sub 0 (at_ ts)) A))) in result.
  now rewrite (SourceSubstitution.sub_agree t _ _ (SignatureContextSubstitution.up_sub_zero (at_ ts))),
    (RenamingSyntax.sub_ty_ext A _ _ (SignatureContextSubstitution.up_sub_zero (at_ ts))) in result.
Qed.

Theorem absolute_mover_native_port_typed Sigma Gamma g k i C s first tower :
  definitions_ok Sigma -> g <= 1 -> i<k -> derivable Sigma (j_tm Gamma C star) ->
  let P := absolute_mover_outer g k C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  let lo := absolute_mover_prefix k i s in
  let H := absolute_mover_raw_hom g i C lo in
  tower_center tower = identity_mover_arguments g i H ->
  ordinary_mover_port_typed Sigma Gamma P s g i tower (absolute_mover_native_open_type g k i C s)
    (absolute_mover_native_center_type g k i C s) (absolute_mover_raw_type g i C lo)
    (absolute_mover_native_port g k i C s first).
Proof.
  intros checked gap bound Ct P model lo H canonical.
  set (N := absolute_mover_outer_width k). set (F := morphism_frame P s). set (D := F++Gamma).
  set (Cw := wk N C). set (x := absolute_mover_port_value k i first s).
  set (tau := absolute_mover_open_target k). set (h := absolute_mover_open_arrow k).
  set (ts := morphism_point P s). set (port := absolute_mover_native_port g k i C s first).
  set (A := absolute_mover_native_open_type g k i C s). set (A0 := absolute_mover_native_center_type g k i C s).
  set (B := absolute_mover_raw_type g i C lo).
  pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
  change (length s = sg_size (parallel_sg g k C)) in width. rewrite AbsoluteParallelTyping.parallel_size in width.
  change (length s = absolute_mover_width k) in width.
  pose proof (absolute_mover_generic_open Sigma Gamma g k C s checked gap Ct model) as open_triple.
  cbv zeta in open_triple. fold P F D N Cw tau h in open_triple.
  destruct open_triple as (frame & source & target & morph).
  assert (Cwt : derivable Sigma (j_tm D Cw star)).
  { pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Ct) as w.
    pose proof (absolute_mover_frame_width g k C s) as lenF. fold P F N in lenF.
    now rewrite lenF in w. }
  destruct (absolute_mover_port_field_models Sigma D g k i Cw first (wks N s) tau h
    bound source target morph) as (S1 & T1 & H1 & h0).
  cbv zeta in S1,T1,H1,h0.
  pose proof (absolute_mover_mapped_port (wk N) k i first s bound width) as wx.
  pose proof (absolute_mover_before_map (wk N) k i first s) as us.
  change (absolute_mover_port_value k i first (wks N s) = wk N x) in wx.
  change (absolute_mover_port_prefix k i first (wks N s) =
    wks N (absolute_mover_port_prefix k i first s)) in us.
  rewrite wx,us in S1,H1. rewrite us in h0.
  destruct (absolute_mover_carried_field_typed Sigma D g i Cw first
    (wks N (absolute_mover_port_prefix k i first s)) (absolute_mover_port_prefix k i first tau)
    (absolute_mover_port_prefix k i first h) (wk N x) (absolute_mover_port_value k i first tau)
    checked gap Cwt S1 T1 h0) as (value & image & _ & comparison).
  cbv zeta in value,image,comparison.
  specialize (comparison _ H1).
  assert (sw : absolute_mover_port_prefix k i first s <> []).
  { pose proof (absolute_mover_before_width k i first s bound width) as l.
    destruct (absolute_mover_port_prefix k i first s); [|discriminate].
    destruct first; discriminate. }
  assert (tw : length tau = absolute_mover_width k)
    by (unfold tau,absolute_mover_open_target,vs; now rewrite length_map,length_seq).
  assert (hw : length h = absolute_mover_width k)
    by (unfold h,absolute_mover_open_arrow,vs; now rewrite length_map,length_seq).
  rewrite absolute_mover_port_native_prefix in value,image,comparison by assumption.
  unfold wks in value,image,comparison.
  rewrite (ConeSubstitution.map_last_nonempty (wk N) _ (var 0) (var 0) sw) in value,image,comparison.
  rewrite !absolute_mover_before_last in value,image,comparison by assumption.
  fold A in value,image,comparison.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g k C checked gap Ct) as formed.
  inversion formed as [es place ps]; subst es.
  pose proof (Forall_inv ps) as ctx. fold P in ctx.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C) as fragment.
  fold P in fragment.
  destruct (operation_morphism_contraction_formation Sigma Gamma Last (entries P) s checked fragment ctx model)
    as [_ [_ point]].
  change (derivable Sigma (j_args Gamma ts F)) in point.
  pose proof (relative_substitute_typed Sigma Gamma F ts _ _ checked frame point value) as center_value.
  pose proof (relative_substitute_typed Sigma Gamma F ts _ _ checked frame point image) as center_image.
  pose proof (relative_substitute_typed Sigma Gamma F ts _ _ checked frame point comparison) as center_comparison.
  assert (type_at : A[^ts] = A0) by (apply absolute_mover_native_center_type_instance; [lia|assumption]).
  change (derivable Sigma (j_tm Gamma ((port_carried port)[!ts]) (A[^ts]))) in center_value.
  change (derivable Sigma (j_tm Gamma ((port_pre port)[!ts]) (A[^ts]))) in center_image.
  rewrite type_at in center_value,center_image.
  change (derivable Sigma (j_tm Gamma ((port_comparison port)[!ts])
    (cell Eq (port_gap port) (A[^ts]) ((port_carried port)[!ts]) ((port_pre port)[!ts])))) in center_comparison.
  rewrite type_at in center_comparison.
  destruct (operation_morphism_context_and_identity Sigma checked _ fragment) as [_ idt].
  pose proof (idt Gamma Last s ctx model) as id_morph.
  change (Sg Last (entries P)) with P in id_morph.
  destruct (absolute_mover_port_field_models Sigma Gamma g k i C first s s (one_mor Last (entries P) s)
    bound model model id_morph) as (raw & _).
  cbv zeta in raw.
  apply arguments_ext_iff in raw as [_ raw_x].
  assert (guard : if first then True else absolute_mover_port_prefix k i first s <> []) by now destruct first.
  change (derivable Sigma (j_tm Gamma x ((absolute_mover_field_annotation g i C first)[^
    absolute_mover_port_prefix k i first s]))) in raw_x.
  rewrite AbsoluteNativeMoverField.absolute_mover_pair_annotation in raw_x by exact guard.
  rewrite absolute_mover_port_native_prefix in raw_x by assumption.
  fold x lo B in raw_x.
  assert (lo_width : length lo = absolute_mover_width i) by (apply absolute_mover_prefix_width; [lia|assumption]).
  pose proof (absolute_mover_raw_hom_faces g i C lo lo_width) as hom. fold H in hom.
  assert (raw_eq : ty_of H = B) by exact (AbsoluteNativeMoverTypes.absolute_mover_raw_hom_is_raw g i C lo lo_width).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked raw_x)) as raw_type.
  rewrite <- raw_eq in raw_type,raw_x. rewrite hom in raw_type,raw_x.
  set (fs := AbsoluteMoverFaces.native_source_faces i lo). fold fs in hom,raw_type,raw_x.
  assert (len : length fs = i) by (unfold fs,AbsoluteMoverFaces.native_source_faces; now rewrite length_map,length_seq).
  pose proof (AbsoluteMoverFaces.native_source_face_kinds i lo) as kinds. fold fs in kinds.
  pose proof (identity_mover_roundtrip_typed Sigma Gamma (last lo (var 0)) C g fs x
    checked gap kinds raw_type raw_x) as canon_t.
  cbv zeta in canon_t. rewrite len, <- hom,raw_eq in canon_t.
  change (ordinary_mover_port_typed Sigma Gamma P s g i tower A A0 B port).
  constructor; try assumption.
  - now rewrite <- raw_eq,hom.
  - change (derivable Sigma (j_tm Gamma (identity_mover_roundtrip g i H x)
      (cell Eq g B (DirectedIdentityMover.mover_apply g i (tower_center tower) (mover_at_identity P s (port_pre port))) x))).
    pose proof (absolute_mover_center_pre g k i C s first bound width) as center.
    cbv zeta in center. fold P port lo H x in center.
    rewrite canonical,center. exact canon_t.
Qed.
