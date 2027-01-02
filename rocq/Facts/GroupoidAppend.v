(* Expand the groupoid label at an unbased carrier of a first signature. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelAppend AbsoluteParallelPlacement AbsoluteParallelSyntax
  AbsoluteTruncationContractibleAppend ConeSubstitution EqualityTelescopeFormation GroupoidEvaluation JudgmentPresentations
  PartSourceArity PlacesAmbientSyntax Presupposition RelativePlaceLookup RelativeTruncationProjectedFields RenamingSyntax SourceSubstitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma positive_cell_object_covariant es g k C :
  cov es [] None C -> cov es [] None (cell_object g (S k) C).
Proof.
  intro covariance. cbn [cell_object].
  pose proof (absolute_cell_placed es g (S k) C covariance) as placement.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g (S k) C) as [later [shape [width plain]]].
  apply cov_form with (m := LastOnly) (b := None); try assumption.
  - unfold sg_size. rewrite absolute_cell_entries,shape.
    change (carrier_at ((field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) ++
      [carrier]) (total entry_size ((field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) ++
      [carrier]) - 1 - 0)).
    rewrite total_entry_size_app. cbn [total entry_size].
    replace (1 + total entry_size later + (1 + 0) - 1 - 0)
      with (S (total entry_size later)) by lia.
    exact (carrier_at_prefix (field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) []).
  - unfold sg_size. rewrite absolute_cell_entries. cbn [total entry_size]. lia.
  - reflexivity.
  - now left.
Qed.

Local Lemma universal_groupoid_entry_bases g k C e :
  let W := cell_object g (S k) C in
  let mark := grpd g (S k) C in
  let first := fst mark in let second := snd mark e in
  (of_maps first /\ base_type first = ([W],C)) /\
  (of_maps second /\ base_type second = ([W],C)).
Proof.
  cbv zeta.
  set (W := cell_object g (S k) C).
  set (A := level_ty g k W C (ends g (S k) C)).
  set (x := fst (ends g (S k) C k)).
  set (y := snd (ends g (S k) C k)).
  set (t := term (ev g (S k) C)).
  change ((of_maps (inverse1 g (Cel (view (cell To g A x y)) t)) /\
    base_type (inverse1 g (Cel (view (cell To g A x y)) t)) = ([W],C)) /\
    (of_maps (inverse2 g (Cel (view (cell To g A x y)) t) e) /\
     base_type (inverse2 g (Cel (view (cell To g A x y)) t) e) = ([W],C))).
  destruct (directed_cell_inverse_shape g A x y t) as [first second].
  rewrite first, second.
  assert (base : base_of (view A) = Some ([W],C)).
  { destruct (AbsoluteParallelAppend.parallel_level_base g k W C (ends g (S k) C)) as [maps shape].
    fold A in maps,shape. now rewrite map_type_base,shape by exact maps. }
  destruct (view A) as [origin gap fs]. cbn [base_of] in base. subst origin.
  cbn [eq_ of_maps base_type set_gap with_face base_of gap_of faces].
  exact (conj
    (RelativeTruncationProjectedFields.unary_field_base W C g fs)
    (RelativeTruncationProjectedFields.unary_field_base W C g (fs ++ [(To,x,y)]))).
Qed.

Definition append_groupoid_inverse es i g k :=
  field (fst (grpd g (S k) (var i))) [Some (length es)] :: es.

Definition append_groupoid es i g k :=
  let prior := append_groupoid_inverse es i g k in
  field (snd (grpd g (S k) (var (S i))) (var 0)) [Some (length prior)] :: prior.

Local Lemma append_unbased_groupoid_field_formed Sigma Gamma es i W A :
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i -> proj_of es i = None -> el_of es i = None ->
  cov es [] None W -> of_maps A -> base_type A = ([W],var i) ->
  derivable Sigma (j_ty (sg_ctx es ++ Gamma) A) ->
  let extended := field A [Some (length es)] :: es in
  first_signature_over Sigma Gamma extended /\ placed FirstOnly [] [] None (Sg First extended).
Proof.
  intros prior placement carrier_here projection family covariant maps base typed extended.
  assert (target : target_of A = i).
  { unfold target_of,output. now rewrite map_type_base,base by exact maps. }
  assert (closed_after : closed extended).
  { change (proj_of es (target_of A) = None /\ el_of es (target_of A) = None).
    now rewrite target. }
  assert (field_placement : entry_ok FirstOnly [] [] None es (field A [Some (length es)])).
  { apply (AbsoluteTruncationContractibleAppend.absolute_unary_field_placement es A W i);
      try assumption.
    - inversion placement; assumption.
    - split; [lia|]. rewrite Nat.sub_diag. exists W. apply wk_zero. }
  split.
  - now apply AbsoluteTruncationContractibleAppend.append_plain_absolute_field.
  - inversion placement.
    apply placed_sg; [now apply more_entries|now constructor|exact closed_after].
Qed.

Theorem append_groupoid_formed Sigma Gamma es i g k :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  carrier_at es i -> proj_of es i = None -> el_of es i = None ->
  first_signature_over Sigma Gamma (append_groupoid es i g k) /\
  placed FirstOnly [] [] None (Sg First (append_groupoid es i g k)).
Proof.
  intros checked gap prior placement carrier_here projection family.
  set (A := fst (grpd g (S k) (var i))).
  set (W := cell_object g (S k) (var i)).
  set (prior' := append_groupoid_inverse es i g k).
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i prior carrier_here)
    as Ct.
  assert (source : cov es [] None W).
  { apply positive_cell_object_covariant, cov_carrier. now apply carrier_is_place. }
  destruct (Logic.proj1 (universal_groupoid_entry_bases g k (var i) (var 0))) as [maps base].
  fold A W in maps,base.
  destruct (append_unbased_groupoid_field_formed Sigma Gamma es i W A prior placement carrier_here
    projection family source maps base
    (groupoid_inverse_type_formed _ _ _ _ _ checked gap Ct)) as [first first_place].
  change (first_signature_over Sigma Gamma prior') in first.
  change (placed FirstOnly [] [] None (Sg First prior')) in first_place.
  destruct (AbsoluteTruncationContractibleAppend.ordinary_field_keeps_unbased es i A
    [Some (length es)] carrier_here projection family) as [projection' family'].
  assert (carrier' : carrier_at prior' (S i)).
  { exact (Logic.proj2 (carrier_at_suffix [field A [Some (length es)]] es i) carrier_here). }
  change (proj_of prior' (S i) = None) in projection'.
  change (el_of prior' (S i) = None) in family'.
  pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context
    Sigma Gamma prior' (S i) first carrier') as Ct'.
  assert (source' : cov prior' [] None (cell_object g (S k) (var (S i)))).
  { apply positive_cell_object_covariant, cov_carrier. now apply carrier_is_place. }
  destruct (Logic.proj2 (universal_groupoid_entry_bases g k (var (S i)) (var 0))) as [maps' base'].
  assert (inverse : derivable Sigma (j_tm (sg_ctx prior' ++ Gamma) (var 0)
    (fst (grpd g (S k) (var (S i)))))).
  { assert (same : wk_ty 1 A = fst (grpd g (S k) (var (S i)))).
    { unfold A,wk_ty. now rewrite ren_ty_as_sub,groupoid_inverse_substitution. }
    rewrite <- same.
    apply (variable_derivable Sigma _ 0 A); [|reflexivity].
    exact (term_context _ _ _ _ Ct'). }
  apply (append_unbased_groupoid_field_formed Sigma Gamma prior' (S i)
    (cell_object g (S k) (var (S i)))); try assumption.
  now apply groupoid_comparison_type_formed.
Qed.

Theorem append_groupoid_arguments_iff Sigma Gamma es i g k args e q :
  derivable Sigma (j_args Gamma (q :: e :: args) (sg_ctx (append_groupoid es i g k))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (fst (grpd g (S k) (at_ args i)))) /\
  derivable Sigma (j_tm Gamma q (snd (grpd g (S k) (at_ args i)) e)).
Proof.
  change (sg_ctx (append_groupoid es i g k)) with
    (snd (grpd g (S k) (var (S i))) (var 0) :: fst (grpd g (S k) (var i)) :: sg_ctx es).
  rewrite !arguments_ext_iff, groupoid_inverse_substitution, groupoid_comparison_substitution.
  change (sub (at_ (e :: args)) (var (S i))) with (at_ args i).
  change (sub (at_ (e :: args)) (var 0)) with e.
  change (sub (at_ args) (var i)) with (at_ args i).
  tauto.
Qed.
