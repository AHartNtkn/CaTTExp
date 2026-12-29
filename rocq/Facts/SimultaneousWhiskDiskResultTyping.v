(* Scope and endpoint typing for the annotation of a simultaneous whisk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ConeSubstitution ContractionReflexivityTyping FiniteSubstitution
  MorphismWhiskScope NamedScope Presupposition ReflexivityTemplate RenamingSyntax SimultaneousWhiskDisk
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskTyping
  SimultaneousWhiskTemplate Substitution SubstitutionJudgment TypedRenaming TypingScope UniqueTypes WhiskScope.
Import ListNotations.

Local Lemma numbered_plugs_width o m ps : length (numbered_plugs o m ps) = length ps.
Proof. revert o m. induction ps as [|[[Ws f]|] ps IH]; intros; cbn [numbered_plugs length]; congruence. Qed.

Lemma whisk_disk_result_scope Xs Z g fs ps :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let G := whisk_disk_hom ps H in let qs := whisk_disk_generic_plugs ps H in
  scoped_ty (length (whisk_disk_levels ps H)) (ty_of (whisk_result_hom qs G)).
Proof.
  intros width H G qs. set (n := length (whisk_disk_levels ps H)).
  set (k := length Xs).
  assert (shape : base_of G = Some (vs 0 k, var k)) by apply whisk_disk_numbered_base.
  assert (arity : length (vs 0 k) = k) by apply vs_length.
  assert (width_qs : length qs <= length (vs 0 k)).
  { unfold qs, whisk_disk_generic_plugs. now rewrite numbered_plugs_width, arity. }
  assert (enough : S k + plug_object_count ps + plug_vertex_count ps <= n).
  { unfold n, whisk_disk_levels. rewrite length_app, whisk_map_prefix_length.
    change (length (inputs H)) with k. lia. }
  assert (scoped_qs : scoped_plug_arguments n qs).
  { unfold scoped_plug_arguments, qs, whisk_disk_generic_plugs.
    change (length (inputs H)) with k.
    rewrite numbered_object_arguments, numbered_map_arguments.
    split; apply scoped_variable_list; lia. }
  assert (scoped_G : scoped_hom n G) by (apply ty_of_scope, whisk_disk_type_scope).
  unfold whisk_result_hom. apply ty_of_scope.
  eapply MorphismWhiskScope.whisk_hom_none_scope; [exact shape|exact scoped_G|exact (Logic.proj1 scoped_qs)|].
  intros i s scoped_s scoped_face. unfold whisk.
  cbn [hom_of].
  exact (Logic.proj2 (whisk_no_post_scope (2 + dim (upto i G)) n (upto i G) s
    (vs 0 k) (var k) qs shape width_qs scoped_face scoped_s scoped_qs)).
Qed.

Lemma whisk_disk_domain_weaken Xs Z g fs ps :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  whisk_disk_result_domain ps H = wk_ty 2 (whisk_disk_result ps H).
Proof.
  intros width H. unfold whisk_disk_result_domain, whisk_disk_result, whisk_disk_context, whisk_disk_argument_context.
  cbn [length]. rewrite tel_ctx_length.
  set (n := length (whisk_disk_levels ps H)).
  replace (3+n) with (S n + 2) by lia.
  apply reflexivity_lower_ambient, (scoped_ty_weaken_depth n); [lia|].
  apply whisk_disk_result_scope. exact width.
Qed.

Local Lemma lowered_type_at_endpoint n (last : bool) A :
  scoped_ty n A ->
  (lower_ty (S n) A)[^ var (if last then 1 else 2) :: vs 3 n] = lower_ty (3+n) A.
Proof.
  intro scoped. unfold lower_ty. rewrite !ren_ty_as_sub.
  set (args := var (if last then 1 else 2) :: vs 3 n).
  rewrite (sub_ty_comp A _ (at_ args) (fun i => at_ args (S n - 1 - i))) by reflexivity.
  apply (sub_ty_agree A n); [exact scoped|].
  intros i inside.
  replace (S n - 1 - i) with (S (n-1-i)) by lia.
  unfold args, at_, vs. cbn [nth length].
  rewrite (@nth_indep tm _ (n-1-i) _ (var (nth (n-1-i) (seq 3 n) 0)))
    by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. f_equal. lia.
Qed.

Lemma whisk_disk_result_at_endpoint Xs Z g fs ps (last : bool) :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let n := length (whisk_disk_levels ps H) in
  (whisk_disk_result ps H)[^ var (if last then 1 else 2) :: vs 3 n] = whisk_disk_result_domain ps H.
Proof.
  intros width H n. unfold whisk_disk_result, whisk_disk_result_domain, whisk_disk_context, whisk_disk_argument_context.
  cbn [length]. rewrite tel_ctx_length. fold n.
  apply lowered_type_at_endpoint. now apply whisk_disk_result_scope.
Qed.

Lemma whisk_disk_endpoint_substitution Σ Xs Z g fs ps k x y (last : bool) :
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H k x y in
  let n := length (whisk_disk_levels ps H) in
  definitions_ok Σ ->
  derivable Σ (j_ctx (whisk_disk_context ps K)) ->
  derivable Σ (j_sub (whisk_disk_context ps K)
    (var (if last then 1 else 2) :: vs 3 n) (whisk_disk_context ps H)).
Proof.
  intros H K n checked formed.
  set (C := whisk_disk_context ps H).
  set (D := whisk_disk_argument_context ps H).
  set (B := whisk_disk_type ps H).
  set (A := cell k g (wk_ty 2 B) (var 1) (var 0)).
  assert (next : whisk_disk_context ps K = [A; wk_ty 1 B] ++ C) by exact (whisk_disk_context_snoc Xs Z g fs ps k x y).
  assert (old : derivable Σ (j_ctx C)).
  { apply (context_suffix Σ [A; wk_ty 1 B]). now rewrite <- next. }
  assert (size : length C = S n) by (unfold C, whisk_disk_context, whisk_disk_argument_context;
    cbn [length]; now rewrite tel_ctx_length).
  pose proof (SubstitutionJudgment.substitution_variable_suffix Σ C [A; wk_ty 1 B]
    ltac:(now rewrite <- next) (checked_context_scope Σ checked C old)) as args.
  rewrite <- next, size in args. change (vs 2 (S n)) with (var 2 :: vs 3 n) in args.
  apply substitution_iff. split; [exact old|].
  destruct last; [|exact args].
  unfold C, whisk_disk_context in args |- *.
  apply arguments_ext_iff in args as [tail head]. apply arguments_ext_iff. split; [exact tail|].
  assert (two : derivable Σ (j_tm (whisk_disk_context ps K) (var 2) (wk_ty 3 B))).
  { rewrite next. apply (variable_derivable Σ _ 2 B); [now rewrite <- next|reflexivity]. }
  pose proof (unique_types Σ _ _ _ _ head two) as type_eq.
  change (B[^ vs 3 n] = wk_ty 3 B) in type_eq.
  change (derivable Σ (j_tm (whisk_disk_context ps K) (var 1) (B[^ vs 3 n]))).
  rewrite type_eq, next.
  replace (wk_ty 3 B) with (wk_ty 2 (wk_ty 1 B)) by (now rewrite wk_ty_plus).
  apply (variable_derivable Σ _ 1 (wk_ty 1 B)); [now rewrite <- next|reflexivity].
Qed.

Local Lemma numbered_disk_directed H o :
  directed (ty_of H) -> directed (ty_of (numbered_hom H o)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; exact (fun _ => I).
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite endpoint_numbered_snoc, !reflexivity_type_add_face.
    cbn [directed]. intros [kind lower]. now split; [exact kind|apply IH].
Qed.

Local Lemma whisk_result_directed ps H :
  directed (ty_of H) -> directed (ty_of (whisk_result_hom ps H)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - exact (fun _ => I).
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite whisk_result_type_snoc, reflexivity_type_add_face.
    cbn [directed]. intros [kind lower]. now split; [exact kind|apply IH].
Qed.

Local Lemma lower_preserves_directed n A : directed A -> directed (lower_ty n A).
Proof. induction A; cbn [lower_ty ren_ty tr_ty directed] in *; tauto. Qed.

Local Lemma whisk_result_gap_shape ps H n k :
  base_of H <> None -> (k = To -> directed (ty_of H)) ->
  side_holds (s_gap k (whisk_result_gap ps H) (lower_ty n (ty_of (whisk_result_hom ps H)))).
Proof.
  intros has_base dir. split.
  - intros kind. apply lower_preserves_directed, whisk_result_directed. now apply dir.
  - destruct H as [base g fs]. destruct fs as [|[[r t] u] fs] using rev_ind.
    + unfold whisk_result_hom, whisk_hom, whisk_result_gap.
      destruct base as [[Xs Z]|];
        cbn [base_of faces gap_of dim length seq combine map ty_of fold_left base_ty lower_ty ren_ty tr_ty].
      * rewrite length_map. apply flat_inputs_prefix_length.
      * exfalso. now apply has_base.
    + change (Hom base g (fs ++ [(r,t,u)])) with (with_face (Hom base g fs) r t u).
      rewrite whisk_result_type_snoc. reflexivity.
Qed.

Lemma whisk_disk_result_domain_gap Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  directed (ty_of H) ->
  side_holds (s_gap To
    (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H))
    (whisk_disk_result_domain ps H)).
Proof.
  intros H directed_H. apply whisk_result_gap_shape; [discriminate|]. intros _. now apply numbered_disk_directed.
Qed.

Lemma whisk_disk_result_domain_equality_gap Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  side_holds (s_gap Eq
    (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H))
    (whisk_disk_result_domain ps H)).
Proof. intros H. apply whisk_result_gap_shape; discriminate. Qed.

Lemma whisk_disk_result_step_formed Σ Γ Xs Z g fs ps k x y :
  definitions_ok Σ -> length ps <= length Xs -> trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H k x y in
  derivable Σ (j_ty Γ (ty_of K)) ->
  derivable Σ (j_ty (whisk_disk_context ps H) (whisk_disk_result ps H)) ->
  coherent (whisk_disk_context ps H) (whisk_disk_result ps H) ->
  side_holds (s_gap k (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H))
    (whisk_disk_result_domain ps H)) ->
  derivable Σ (j_ty (whisk_disk_context ps K) (whisk_disk_result ps K)).
Proof.
  intros checked fit active H K formed smaller coherent_lower gap.
  set (C := whisk_disk_context ps H).
  set (C' := whisk_disk_context ps K).
  assert (ctx : derivable Σ (j_ctx C')).
  { apply reflexivity_context_extend.
    exact (whisk_disk_type_formed Σ Γ Xs Z g (fs ++ [(k,x,y)]) ps checked fit formed). }
  pose proof (whisk_disk_result_snoc Xs Z g fs ps k x y active) as step.
  cbn zeta in step. fold H K C in step. rewrite step. fold C'.
  assert (endpoints : forall last : bool,
    derivable Σ (j_tm C'
      (coh C (whisk_disk_result ps H)
        (var (if last then 1 else 2) :: vs 3 (length (whisk_disk_levels ps H))))
      (whisk_disk_result_domain ps H))).
  { intro last.
    pose proof (whisk_disk_result_at_endpoint Xs Z g fs ps last fit) as instance.
    cbn zeta in instance. fold H in instance. rewrite <- instance.
    apply reflexivity_apply_coherence.
    - exact smaller.
    - exact coherent_lower.
    - exact (whisk_disk_endpoint_substitution Σ Xs Z g fs ps k x y last checked ctx). }
  apply reflexivity_cell_formation; [|exact (endpoints false)|exact (endpoints true)|exact gap].
  pose proof (whisk_disk_domain_weaken Xs Z g fs ps fit) as weaken.
  cbn zeta in weaken. fold H in weaken. rewrite weaken.
  set (B := whisk_disk_type ps H).
  set (prefix := [cell k g (wk_ty 2 B) (var 1) (var 0); wk_ty 1 B]).
  assert (shape : C' = prefix ++ C) by exact (whisk_disk_context_snoc Xs Z g fs ps k x y).
  rewrite shape in ctx |- *.
  exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ C prefix _ checked ctx smaller).
Qed.
