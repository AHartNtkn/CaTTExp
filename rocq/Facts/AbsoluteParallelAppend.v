(* Place an absolute comparison at the original unbased carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsoluteTruncationContractibleAppend ConeSubstitution EqualityTelescopeFormation
  PartSourceArity PlacesAmbientSyntax RelativePlaceLookup RelativeTruncationProjectedFields RenamingSyntax ResultTypeFormation SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Local Lemma parallel_level_base g k W C variables :
  let A := level_ty g k W C variables in of_maps A /\ base_type A = ([W],C).
Proof. induction k; [now split|exact IHk]. Qed.

Local Lemma absolute_comparison_base g m C k :
  let A := absolute_parallel_cmp g m C k in
  of_maps A /\ base_type A = ([absolute_parallel_apex g m C],C).
Proof.
  unfold absolute_parallel_cmp.
  set (W := absolute_parallel_apex g m C).
  set (T := level_ty g k W C
    (fun j => (absolute_parallel_left g m C j, absolute_parallel_right g m C j))).
  destruct (parallel_level_base g k W C
    (fun j => (absolute_parallel_left g m C j, absolute_parallel_right g m C j))) as [maps base].
  fold T in maps,base.
  assert (based : base_of (last_gap (view T)) = Some ([W],C)).
  { unfold last_gap. destruct (faces (view T)); cbn [set_gap base_of];
      now rewrite map_type_base,base by exact maps. }
  unfold eqT, eq_. destruct (last_gap (view T)) as [source gap fs].
  cbn [base_of] in based. subst source.
  exact (RelativeTruncationProjectedFields.unary_field_base W C gap fs).
Qed.

Definition append_absolute_parallel_field es i g m k :=
  field (absolute_parallel_cmp g m (var i) k) [Some (length es)] :: es.

Theorem append_absolute_parallel_field_formed Sigma Gamma es i g m k :
  definitions_ok Sigma -> g <= 1 -> k < m ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i ->
  proj_of es i = None -> el_of es i = None ->
  first_signature_over Sigma Gamma (append_absolute_parallel_field es i g m k) /\
  placed FirstOnly [] [] None (Sg First (append_absolute_parallel_field es i g m k)).
Proof.
  intros checked gap inside formed placed_prefix carrier no_proj no_el.
  set (F := sg_ctx es ++ Gamma).
  set (A := absolute_parallel_cmp g m (var i) k).
  set (W := absolute_parallel_apex g m (var i)).
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i
    formed carrier) as Ct.
  destruct (absolute_comparison_base g m (var i) k) as [maps base]. fold A W in base, maps.
  assert (target : target_of A = i).
  { unfold target_of, output. now rewrite map_type_base,base by exact maps. }
  assert (source : cov es [] None W).
  { unfold W. apply absolute_parallel_covariant, cov_carrier. now apply carrier_is_place. }
  assert (field_place : entry_ok FirstOnly [] [] None es (field A [Some (length es)])).
  { apply (AbsoluteTruncationContractibleAppend.absolute_unary_field_placement _ _ W i);
      try assumption.
    - inversion placed_prefix; assumption.
    - split; [lia|]. rewrite Nat.sub_diag. exists W. apply wk_zero. }
  unfold append_absolute_parallel_field. fold A.
  assert (closed_after : closed (field A [Some (length es)] :: es)).
  { change (proj_of es (target_of A) = None /\ el_of es (target_of A) = None).
    rewrite target. now split. }
  split.
  - apply AbsoluteTruncationContractibleAppend.append_plain_absolute_field; try assumption.
    destruct (absolute_parallel_generators_typed Sigma F g m (var i) checked gap Ct)
      as [Wt both].
    destruct (both k inside) as [lt rt]. unfold A,absolute_parallel_cmp.
    apply equality_type_formation_at_last_gap; try assumption.
    eapply (Logic.proj2 (term_presupposition _ _ _ _ checked lt)).
  - inversion placed_prefix.
    apply placed_sg; [now apply more_entries|now constructor|exact closed_after].
Qed.

Theorem append_absolute_parallel_field_arguments_iff Sigma Gamma es i g m k args e :
  derivable Sigma (j_args Gamma (e :: args) (sg_ctx (append_absolute_parallel_field es i g m k))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (absolute_parallel_cmp g m (at_ args i) k)).
Proof.
  change (sg_ctx (append_absolute_parallel_field es i g m k)) with
    (absolute_parallel_cmp g m (var i) k :: sg_ctx es).
  now rewrite arguments_ext_iff, absolute_parallel_cmp_substitution.
Qed.

(* The two final directed levels of P_{n+2}(C), for absolute n >= 0. *)
Definition append_absolute_parallel_pair es i g n :=
  append_absolute_parallel_field (append_absolute_parallel_field es i g (S (S n)) n)
    (S i) g (S (S n)) (S n).

Theorem append_absolute_parallel_pair_formed Sigma Gamma es i g n :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i ->
  proj_of es i = None -> el_of es i = None ->
  first_signature_over Sigma Gamma (append_absolute_parallel_pair es i g n).
Proof.
  intros checked gap formed placed_prefix carrier no_proj no_el.
  set (A := absolute_parallel_cmp g (S (S n)) (var i) n).
  destruct (append_absolute_parallel_field_formed Sigma Gamma es i g (S (S n)) n
    checked gap ltac:(lia) formed placed_prefix carrier no_proj no_el) as [first first_place].
  destruct (AbsoluteTruncationContractibleAppend.ordinary_field_keeps_unbased es i A
    [Some (length es)] carrier no_proj no_el) as [projection image].
  assert (carrier' : carrier_at (append_absolute_parallel_field es i g (S (S n)) n) (S i)).
  { exact (Logic.proj2 (carrier_at_suffix [field A [Some (length es)]] es i) carrier). }
  unfold append_absolute_parallel_pair.
  apply (Logic.proj1 (append_absolute_parallel_field_formed Sigma Gamma _ _ g (S (S n)) (S n)
    checked gap ltac:(lia) first first_place carrier' projection image)).
Qed.

Theorem append_absolute_parallel_pair_arguments_iff Sigma Gamma es i g n args e r :
  derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_absolute_parallel_pair es i g n))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (absolute_parallel_cmp g (S (S n)) (at_ args i) n)) /\
  derivable Sigma (j_tm Gamma r (absolute_parallel_cmp g (S (S n)) (at_ args i) (S n))).
Proof.
  unfold append_absolute_parallel_pair.
  rewrite !append_absolute_parallel_field_arguments_iff.
  change (at_ (e :: args) (S i)) with (at_ args i).
  tauto.
Qed.
