(* The two prescribed absolute comparisons follow from the raw positive section. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelAppend AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveDiagonalComparison AbsolutePositiveObservationTransport
  AbsoluteTruncationContractibleAppend DirectedIdentityMover DirectedIdentityMoverReflection
  ReflexivityEquality ReflexivityTemplate ResultTypeFormation RecordedSourceActions SimultaneousWhiskDiskSyntax
  SimultaneousWhiskDiskResultShape SubstitutionJudgment.
Import ListNotations.

Local Lemma positive_hom_equality H a b :
  0 < dim H ->
  eqT (ty_of H) a b = cell Eq (gap_of H) (ty_of H) a b.
Proof.
  intro positive. unfold eqT. rewrite positive_view_ty_of by exact positive.
  assert (same_gap : last_gap H = H).
  { destruct H as [B g [|face fs]]; [cbn [dim faces length] in positive; lia|reflexivity]. }
  now rewrite same_gap.
Qed.

Local Lemma native_unit_gap W X g fs :
  g <= 1 -> fs <> [] ->
  gap_of (whisk_result_hom [Some ([W],id_ob W)] (Hom (Some ([W],X)) g fs)) = g.
Proof.
  intros valid nonempty. induction fs as [|[[k a] b] fs _] using rev_ind; [contradiction|].
  change (gap_of (whisk_result_hom [Some ([W],id_ob W)]
    (with_face (Hom (Some ([W],X)) g fs) k a b)) = g).
  rewrite whisk_result_hom_snoc.
  destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Local Lemma positive_unit_observation_instance g j W X endpoints a b :
  g <= 1 -> 0 < j ->
  let fs := map (fun i => (To,fst (endpoints i),snd (endpoints i))) (seq 0 j) in
  let H := Hom (Some ([W],X)) g fs in
  diagonal_comparison_observation g j W X endpoints a b (W,id_ob W) =
    cell Eq g (DirectedIdentityMover.unit_mover_image_type H)
      (DirectedIdentityMover.unit_mover_image H a) (DirectedIdentityMover.unit_mover_image H b).
Proof.
  intros gap positive fs H.
  assert (len : length fs = j) by (unfold fs; now rewrite length_map,length_seq).
  assert (dimension : 0 < dim H) by (unfold H,dim; cbn [faces]; lia).
  unfold diagonal_comparison_observation.
  rewrite AbsolutePositiveDelta.directed_level_hom. fold fs H.
  rewrite positive_view_ty_of by exact dimension.
  set (L := pre W (id_ob W) (Cel H a)).
  set (R := pre W (id_ob W) (Cel H b)).
  change (eqT (ty_of (hom_of L)) (term L) (term R) =
    cell Eq g (DirectedIdentityMover.unit_mover_image_type H)
      (DirectedIdentityMover.unit_mover_image H a) (DirectedIdentityMover.unit_mover_image H b)).
  assert (native : hom_of L = whisk_result_hom [Some ([W],id_ob W)] H).
  { unfold L,pre,H. now rewrite whisk_disk_exact by reflexivity. }
  rewrite native.
  change (eqT (ty_of (whisk_result_hom [Some ([W],id_ob W)] H))
      (DirectedIdentityMover.unit_mover_image H a) (DirectedIdentityMover.unit_mover_image H b) =
    cell Eq g (DirectedIdentityMover.unit_mover_image_type H)
      (DirectedIdentityMover.unit_mover_image H a) (DirectedIdentityMover.unit_mover_image H b)).
  rewrite positive_hom_equality by (now rewrite SimultaneousWhiskDiskResultShape.whisk_result_hom_dimension).
  unfold H at 1. rewrite native_unit_gap by (try exact gap; intros empty; rewrite empty in len; cbn [length] in len; lia).
  reflexivity.
Qed.

Definition absolute_positive_directed_readback g n j C s path :=
  let m := S (S n) in let P := absolute_parallel_apex g m C in
  let endpoints i := (absolute_parallel_left g m C i,absolute_parallel_right g m C i) in
  let H := view (level_ty g j P C endpoints) in
  reflect_native_identity g j H (fst (endpoints j)) (snd (endpoints j))
    (absolute_positive_section_observation g n j C s path).

Theorem absolute_positive_directed_readback_typed Sigma Gamma g n j C s path :
  definitions_ok Sigma -> g <= 1 -> 0 < j -> (j = n \/ j = S n) ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) ->
  derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_positive_directed_readback g n j C s path)
    (absolute_parallel_cmp g (S (S n)) C j)).
Proof.
  intros checked gap jpos selected Ct st pt.
  set (m := S (S n)). set (P := absolute_parallel_apex g m C).
  set (ep := fun i => (absolute_parallel_left g m C i,absolute_parallel_right g m C i)).
  set (A := level_ty g j P C ep).
  set (fs := map (fun i => (To,fst (ep i),snd (ep i))) (seq 0 j)).
  set (H := Hom (Some ([P],C)) g fs).
  assert (len : length fs = j) by (unfold fs; now rewrite length_map,length_seq).
  assert (positive : 0 < dim H) by (unfold H,dim; cbn [faces]; lia).
  assert (kinds : Forall (fun f : kind * tm * tm => fst (fst f) = To) fs).
  { unfold fs. apply Forall_map,Forall_forall. intros. reflexivity. }
  assert (shape : A = ty_of H) by apply AbsolutePositiveDelta.directed_level_hom.
  destruct (absolute_parallel_generators_typed Sigma Gamma g m C checked gap Ct) as [_ fields].
  destruct (fields j ltac:(unfold m; lia)) as [left right].
  fold P ep A in left,right. rewrite shape in left,right.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left)) as At.
  pose proof (absolute_positive_section_observation_typed Sigma Gamma g n j C s path
    checked gap selected Ct st pt) as observed.
  cbv zeta in observed. fold m P ep in observed.
  pose proof (positive_unit_observation_instance g j P C ep (fst (ep j)) (snd (ep j)) gap ltac:(lia)) as instance.
  cbv zeta in instance. fold fs H in instance. rewrite instance in observed.
  unfold absolute_positive_directed_readback,absolute_parallel_cmp. fold m P ep A.
  rewrite shape,positive_view_ty_of by exact positive.
  rewrite positive_hom_equality by exact positive.
  pose proof (reflect_native_identity_typed Sigma Gamma P C g fs
    (fst (ep j)) (snd (ep j)) _ checked gap kinds At left right observed) as actual.
  cbv zeta in actual. fold H in actual. now rewrite len in actual.
Qed.

Theorem absolute_positive_raw_to_fields Sigma Gamma g n C s path :
  definitions_ok Sigma -> g <= 1 -> 0 < n ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) ->
  derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_positive_directed_readback g n n C s path)
    (absolute_parallel_cmp g (S (S n)) C n)) /\
    derivable Sigma (j_tm Gamma (absolute_positive_directed_readback g n (S n) C s path)
    (absolute_parallel_cmp g (S (S n)) C (S n))).
Proof.
  intros checked gap positive Ct st pt. split; apply absolute_positive_directed_readback_typed; auto; lia.
Qed.

Theorem append_absolute_positive_from_raw Sigma Gamma es i g n args :
  definitions_ok Sigma -> g <= 1 -> 0 < n ->
  first_signature_over Sigma Gamma es -> carrier_at es i ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let C := at_ args i in
  forall s path, derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) ->
  derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s)) ->
  derivable Sigma (j_args Gamma
    (absolute_positive_directed_readback g n (S n) C s path ::
     absolute_positive_directed_readback g n n C s path :: args)
    (sg_ctx (append_absolute_parallel_pair es i g n))).
Proof.
  intros checked gap positive formed carrier model C s path st pt.
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i formed carrier) as generic.
  pose proof (substitute_relative_term _ _ _ _ _ _ checked model generic) as Ct.
  change (derivable Sigma (j_tm Gamma C star)) in Ct.
  apply append_absolute_parallel_pair_arguments_iff. split; [exact model|].
  now apply absolute_positive_raw_to_fields.
Qed.
