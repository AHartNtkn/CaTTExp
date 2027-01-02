(* Pull a prescribed comparison to the apex of a native parallel model. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsoluteParallelConeReadout DependentCellPairContext EqualityPathTransport SimultaneousWhiskDiskSyntax
  ContractionReflexivityTyping Presupposition AbsolutePositiveDelta AbsolutePositiveObservationPrefix AbsolutePositiveSectionCandidate ReflexivityEquality
  ResidualFormation ResultTypeFormation.
Import ListNotations.

Local Definition parallel_observation_faces g m k C :=
  map (fun i => (To,absolute_parallel_left g m C i,absolute_parallel_right g m C i)) (seq 0 k).

Definition absolute_parallel_sample_observation g m k C args q :=
  let P := parallel_sg g m C in let W := last args (var 0) in let U := absolute_parallel_apex g m C in
  prefixed_observation W U C g (parallel_observation_faces g m k C) (lft P args 0)
    (absolute_parallel_left g m C k) (absolute_parallel_right g m C k) q.

Theorem absolute_parallel_sample_observation_typed Sigma Gamma g m k C args q :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> k < m -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g m C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries P))) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g m C k)) ->
  let W := last args (var 0) in let U := absolute_parallel_apex g m C in
  derivable Sigma (j_tm Gamma (absolute_parallel_sample_observation g m k C args q)
    (prefixed_observation_type W U C g (parallel_observation_faces g m k C) (lft P args 0)
      (absolute_parallel_left g m C k) (absolute_parallel_right g m C k))).
Proof.
  intros checked gap positive inside Ct P model qt W U.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & entries_shape & _).
  assert (shape : P = Sg Last (later ++ [carrier])) by exact (f_equal (Sg Last) entries_shape).
  rewrite entries_shape in formed.
  fold P in entries_shape. rewrite entries_shape in model.
  pose proof (carrier_tail_lift_typed Sigma Gamma later args formed model) as ht.
  rewrite <- shape in ht. fold W U in ht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as map_t.
  apply maps_formation_iff in map_t as [_ [_ sources]].
  set (H := Hom (Some ([U],C)) g (parallel_observation_faces g m k C)).
  assert (type_shape : level_ty g k U C
     (fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i)) = ty_of H)
    by apply AbsolutePositiveDelta.directed_level_hom.
  assert (view_shape : view (ty_of H) = H).
  { apply ReflexivityEquality.positive_view_ty_of.
    unfold H,dim,parallel_observation_faces. cbn [faces]. rewrite length_map,length_seq. lia. }
  assert (last_shape : last_gap H = H).
  { unfold last_gap. destruct (faces H) eqn:face_shape; [|reflexivity].
    pose proof (f_equal (@length (kind*tm*tm)) face_shape) as width.
    unfold H,parallel_observation_faces in width. cbn [faces length] in width.
    rewrite length_map,length_seq in width. lia. }
  unfold absolute_parallel_cmp in qt. fold U in qt.
  rewrite type_shape in qt. unfold eqT in qt. rewrite view_shape,last_shape in qt.
  unfold absolute_parallel_sample_observation. fold P W U.
  exact (prefixed_observation_typed _ _ W U C g _ _ _ _ q checked gap (Forall_inv sources) ht qt).
Qed.

Local Lemma parallel_native_observation_view g m k C :
  0 < k ->
  let U := absolute_parallel_apex g m C in
  view (level_ty g k U C
    (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j))) =
    Hom (Some ([U],C)) g (parallel_observation_faces g m k C).
Proof.
  intros positive U.
  set (H := Hom (Some ([U],C)) g (parallel_observation_faces g m k C)).
  assert (shape : level_ty g k U C
    (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j)) = ty_of H)
    by apply AbsolutePositiveDelta.directed_level_hom.
  rewrite shape. apply ReflexivityEquality.positive_view_ty_of.
  unfold H,dim,parallel_observation_faces. cbn [faces]. rewrite length_map,length_seq. lia.
Qed.

Local Lemma parallel_native_observation_hom g m k C args first :
  0 < k ->
  let U := absolute_parallel_apex g m C in
  let W := last args (var 0) in let h := lft (parallel_sg g m C) args 0 in
  let H := Hom (Some ([U],C)) g (parallel_observation_faces g m k C) in
  hom_of (absolute_parallel_precomposed_cell g m k C args first) = whisk_result_hom [Some ([W],h)] H.
Proof.
  intros positive U W h H. unfold absolute_parallel_precomposed_cell. cbv zeta.
  rewrite parallel_native_observation_view by exact positive. fold U W h H.
  change (hom_of (whisk [Some ([W],h)] None (Cel H (gen (parallel_sg g m C)
    (parallel_field_number first k)))) = whisk_result_hom [Some ([W],h)] H).
  unfold H.
  now rewrite (whisk_disk_exact [U] C g (parallel_observation_faces g m k C) [Some ([W],h)]
    (gen (parallel_sg g m C) (parallel_field_number first k)) eq_refl).
Qed.

Local Lemma whisk_result_positive ps H :
  0 < dim H -> 0 < dim (whisk_result_hom ps H).
Proof.
  unfold dim,whisk_result_hom,whisk_hom. cbn [faces].
  rewrite length_map,length_combine,length_seq. unfold dim. now rewrite Nat.min_id.
Qed.

Local Lemma positive_whisk_equality ps H x y :
  0 < dim H ->
  eqT (ty_of (whisk_result_hom ps H)) x y =
    cell Eq (whisk_result_gap ps H) (ty_of (whisk_result_hom ps H)) x y.
Proof.
  intros positive.
  pose proof (whisk_result_positive ps H positive) as result_positive.
  unfold eqT,eq_. rewrite ReflexivityEquality.positive_view_ty_of by exact result_positive.
  assert (same : last_gap (whisk_result_hom ps H) = whisk_result_hom ps H).
  { unfold last_gap. unfold dim in result_positive.
    destruct (faces (whisk_result_hom ps H)); [simpl in result_positive; lia|reflexivity]. }
  rewrite same. f_equal.
  unfold whisk_result_hom,whisk_hom,whisk_result_gap. cbn [gap_of].
  unfold dim in positive. destruct (faces H); [simpl in positive; lia|reflexivity].
Qed.

Local Lemma sample_observation_shape g m k C args :
  0 < k ->
  let P := parallel_sg g m C in
  let W := last args (var 0) in let U := absolute_parallel_apex g m C in
  let h := lft P args 0 in
  let left := absolute_parallel_precomposed_cell g m k C args true in
  let right := absolute_parallel_precomposed_cell g m k C args false in
  prefixed_observation_type W U C g (parallel_observation_faces g m k C) h
    (absolute_parallel_left g m C k) (absolute_parallel_right g m C k) =
    eqT (ty_of (hom_of left)) (term left) (term right).
Proof.
  intros positive P W U h left right.
  unfold left,right,absolute_parallel_precomposed_cell. cbv zeta. fold P W U h.
  pose proof (parallel_native_observation_view g m k C positive) as observed.
  cbv zeta in observed. fold U in observed. rewrite observed.
  replace (parallel_field_number true k) with (2*k+1) by (unfold parallel_field_number; lia).
  replace (parallel_field_number false k) with (2*k+2) by (unfold parallel_field_number; lia).
  fold (absolute_parallel_left g m C k) (absolute_parallel_right g m C k).
  unfold prefixed_observation_type. cbv zeta.
  set (H := Hom (Some ([U],C)) g (parallel_observation_faces g m k C)).
  set (ps := [Some ([W],h)]).
  assert (pre_hom : hom_of (pre W h (Cel H (absolute_parallel_left g m C k))) = whisk_result_hom ps H).
  { pose proof (parallel_native_observation_hom g m k C args true positive) as hh.
    cbv zeta in hh. unfold absolute_parallel_precomposed_cell in hh. cbv zeta in hh.
    rewrite parallel_native_observation_view in hh by exact positive.
    replace (parallel_field_number true k) with (2*k+1) in hh by (unfold parallel_field_number; lia).
    exact hh. }
  unfold absolute_parallel_left in pre_hom. fold P in pre_hom.
  rewrite pre_hom, positive_whisk_equality.
  - reflexivity.
  - unfold H,dim,parallel_observation_faces. cbn [faces]. rewrite length_map,length_seq. lia.
Qed.

Definition absolute_parallel_carried_comparison g m k C args q :=
  let P := parallel_sg g m C in
  let B := ty_of (hom_of (absolute_parallel_precomposed_cell g m k C args true)) in
  let G := gap_of (last_gap (view B)) in
  let c0 := absolute_parallel_carried g m k C args true in
  let c1 := absolute_parallel_carried g m k C args false in
  let l := term (absolute_parallel_precomposed_cell g m k C args true) in
  let r := term (absolute_parallel_precomposed_cell g m k C args false) in
  let step := equality_path_rebase true G B c0 l r (lft P args (parallel_field_number true k))
    (absolute_parallel_sample_observation g m k C args q) in
  equality_path_rebase false G B c0 r c1 step (lft P args (parallel_field_number false k)).

Theorem absolute_parallel_carried_comparison_typed Sigma Gamma g m k C args q :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> k < m -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g m C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries P))) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g m C k)) ->
  let B := ty_of (hom_of (absolute_parallel_precomposed_cell g m k C args true)) in
  derivable Sigma (j_tm Gamma (absolute_parallel_carried_comparison g m k C args q)
    (eqT B (absolute_parallel_carried g m k C args true) (absolute_parallel_carried g m k C args false))).
Proof.
  intros checked gap positive inside Ct P model qt B.
  set (G := gap_of (last_gap (view B))).
  set (c0 := absolute_parallel_carried g m k C args true).
  set (c1 := absolute_parallel_carried g m k C args false).
  set (l := term (absolute_parallel_precomposed_cell g m k C args true)).
  set (r := term (absolute_parallel_precomposed_cell g m k C args false)).
  pose proof (absolute_parallel_lift_component_typed Sigma Gamma g m k C args true checked gap inside Ct model) as left.
  pose proof (absolute_parallel_lift_component_typed Sigma Gamma g m k C args false checked gap inside Ct model) as right.
  pose proof (absolute_parallel_sample_observation_typed Sigma Gamma g m k C args q checked gap positive inside Ct model qt) as obs.
  cbv zeta in obs. rewrite sample_observation_shape in obs by exact positive.
  assert (same : hom_of (absolute_parallel_precomposed_cell g m k C args false) =
    hom_of (absolute_parallel_precomposed_cell g m k C args true)).
  { rewrite !parallel_native_observation_hom by exact positive. reflexivity. }
  cbv zeta in left,right. rewrite same in right.
  fold B c0 c1 l r in left,right,obs.
  assert (h_shape : 0 < dim (hom_of (absolute_parallel_precomposed_cell g m k C args true))).
  { rewrite parallel_native_observation_hom by exact positive. apply whisk_result_positive.
    unfold dim,parallel_observation_faces. cbn [faces]. rewrite length_map,length_seq. lia. }
  assert (d_view : view B = hom_of (absolute_parallel_precomposed_cell g m k C args true)).
  { unfold B. now apply ReflexivityEquality.positive_view_ty_of. }
  assert (d_last : last_gap (view B) = view B).
  { unfold last_gap. rewrite d_view. unfold dim in h_shape.
    destruct (faces (hom_of (absolute_parallel_precomposed_cell g m k C args true))); [simpl in h_shape; lia|reflexivity]. }
  assert (shapes : forall x y, eqT B x y = cell Eq G B x y).
  { intros x y. unfold eqT,eq_. fold G. now rewrite d_last,d_view. }
  rewrite shapes in left,right,obs |- *.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left)) as left_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked right)) as right_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ left_type) as [c0t lt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ right_type) as [c1t rt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as Bt.
  assert (valid : derivable Sigma (j_side (s_gap Eq G B))).
  { destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_type) as [_ [_ [_ side]]].
    eapply derive; [apply r_side|constructor]. exact side. }
  unfold absolute_parallel_carried_comparison. fold P B G c0 c1 l r.
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.
