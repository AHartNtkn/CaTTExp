(* Formation of the annotation for native unary postcomposition. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Renaming Scope.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FiniteSubstitution
  NamedScope Presupposition ReflexivityTemplate RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation RunSound
  Substitution SubstitutionJudgment TermFormation TypedRenaming TypingScope UniqueTypes
  UnaryPostWhiskCoherence UnaryPostWhiskResult UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Local Lemma unary_post_at_endpoint n (last : bool) A :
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

Local Lemma unary_post_endpoint_substitution Sigma W X g fs k x y (last : bool) :
  let H := Hom (Some ([W],X)) g fs in let K := with_face H k x y in
  let n := length (unary_post_generic_levels H) in
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (unary_post_generic_context K)) ->
  derivable Sigma (j_sub (unary_post_generic_context K)
    (var (if last then 1 else 2) :: vs 3 n) (unary_post_generic_context H)).
Proof.
  intros H K n checked formed.
  set (C := unary_post_generic_context H).
  set (B := unary_post_generic_type H).
  set (A := cell k g (wk_ty 2 B) (var 1) (var 0)).
  assert (next : unary_post_generic_context K = [A; wk_ty 1 B] ++ C)
    by exact (unary_post_generic_context_snoc W X g fs k x y).
  assert (old : derivable Sigma (j_ctx C)).
  { apply (context_suffix Sigma [A; wk_ty 1 B]). now rewrite <- next. }
  assert (left : derivable Sigma (j_sub (unary_post_generic_context K)
    (var 2 :: vs 3 n) C)).
  { pose proof (substitution_identity Sigma C old (checked_context_scope Sigma checked C old)) as identity.
    pose proof (derivable_renaming_aligned Sigma checked _ identity C
      ([A; wk_ty 1 B] ++ C) [] (Nat.add 2) eq_refl
      (typed_renaming_weaken Sigma C [A; wk_ty 1 B] ltac:(now rewrite <- next))) as image.
    change (derivable Sigma (j_sub ([A; wk_ty 1 B] ++ C)
      (ren_args (up_ren 0 (Nat.add 2)) (ids (length C))) C)) in image.
    assert (names : ren_args (up_ren 0 (Nat.add 2)) (ids (length C)) = var 2 :: vs 3 n).
    { assert (width : length C = S n) by apply unary_post_generic_length.
      unfold ren_args, ids. rewrite width, map_map.
      transitivity (map (fun i => var (S (S i))) (seq 0 (S n))).
      - apply map_ext. intro i.
        change (var (up_ren 0 (Nat.add 2) i) = var (S (S i))).
        exact (f_equal var (shift_lookup 0 (Nat.add 2) i)).
      - unfold vs. now rewrite <- (map_map (fun i => S (S i)) var), <- (map_map S S), !seq_shift. }
    rewrite names, <- next in image. exact image. }
  destruct last; [|exact left].
  apply substitution_iff. split; [exact old|].
  apply substitution_iff in left as [_ args].
  assert (shapeC : C = B :: tel_ctx (unary_post_generic_levels H)).
  { unfold C, B, unary_post_generic_context, unary_post_generic_type.
    rewrite tel_ctx_app. reflexivity. }
  rewrite shapeC in args |- *.
  apply arguments_ext_iff in args as [tail head]. apply arguments_ext_iff. split; [exact tail|].
  assert (two : derivable Sigma (j_tm (unary_post_generic_context K) (var 2) (wk_ty 3 B))).
  { rewrite next. apply (variable_derivable Sigma _ 2 B); [now rewrite <- next|].
    unfold C, unary_post_generic_context. rewrite tel_ctx_app. reflexivity. }
  pose proof (unique_types Sigma _ _ _ _ head two) as type_eq.
  change (B[^ vs 3 n] = wk_ty 3 B) in type_eq.
  change (derivable Sigma (j_tm (unary_post_generic_context K) (var 1) (B[^ vs 3 n]))).
  rewrite type_eq, next.
  replace (wk_ty 3 B) with (wk_ty 2 (wk_ty 1 B)) by (now rewrite wk_ty_plus).
  apply (variable_derivable Sigma _ 1 (wk_ty 1 B)); [now rewrite <- next|reflexivity].
Qed.

Local Lemma unary_post_directed_domain W X g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  directed (unary_post_generic_domain (Hom (Some ([W],X)) g fs)).
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind; [exact (fun _ => I)|].
  intros all. apply Forall_app in all as [lower sole].
  pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
  change (Hom (Some ([W],X)) g (fs ++ [(To,x,y)])) with
    (with_face (Hom (Some ([W],X)) g fs) To x y).
  rewrite unary_post_generic_domain_snoc. split; [reflexivity|now apply IH].
Qed.

Lemma unary_post_generic_result_typed_with Sigma flavor W X g fs :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = flavor) fs ->
  (forall F, Forall (fun face : kind * tm * tm => fst (fst face) = flavor) F ->
    derivable Sigma (j_ctx (unary_post_generic_context (Hom (Some ([W],X)) g F)))) ->
  (forall F, Forall (fun face : kind * tm * tm => fst (fst face) = flavor) F -> F <> [] ->
    coherent (unary_post_generic_context (Hom (Some ([W],X)) g F))
      (unary_post_generic_result (Hom (Some ([W],X)) g F))) ->
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty (unary_post_generic_context H) (unary_post_generic_result H)).
Proof.
  intros checked gap.
  induction fs as [|[[k x] y] fs IH] using rev_ind.
  - contradiction.
  - intros all context_form context_coherent nonempty H.
    pose proof all as every. apply Forall_app in all as [inner single].
    pose proof (Forall_inv single) as kind. cbn in kind. subst k.
    assert (cases : fs = [] \/ fs <> []) by (destruct fs; [now left|right; discriminate]).
    destruct cases as [->|has_faces].
    + change (derivable Sigma (j_ty (unary_post_generic_context (Hom (Some ([W],X)) g [(flavor,x,y)]))
        (unary_post_generic_result (Hom (Some ([W],X)) g [(flavor,x,y)])))).
      rewrite unary_post_lower_result_single.
      change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
      assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
      assert (cases : g = 0 \/ g = 1) by lia.
      destruct cases as [zero|one]; subst g; destruct flavor; apply (run_sound [] 30 [] _ empty); vm_compute; reflexivity.
    + set (L := Hom (Some ([W],X)) g fs).
      set (K := with_face L flavor x y).
      set (C := unary_post_generic_context L).
      set (D := unary_post_generic_context K).
      set (R := unary_post_generic_result L).
      set (n := length (unary_post_generic_levels L)).
      set (B := unary_post_generic_domain L).
      change (derivable Sigma (j_ty D (unary_post_generic_result K))).
      assert (formed : derivable Sigma (j_ty C R)) by exact (IH inner context_form context_coherent has_faces).
      assert (ctx : derivable Sigma (j_ctx D))
        by exact (context_form _ every).
      assert (step : unary_post_generic_result K =
        cell flavor (unary_post_gap L) (lower_ty (3+n) B)
          (coh C R (var 2 :: vs 3 n)) (coh C R (var 1 :: vs 3 n)))
        by exact (unary_post_lower_result_snoc W X g fs flavor x y has_faces).
      rewrite step.
      assert (scope : scoped_ty n B)
        by exact (unary_post_generic_domain_scope_with Sigma flavor W X g fs checked gap inner context_form).
      assert (ends : forall last : bool, derivable Sigma
        (j_tm D (coh C R (var (if last then 1 else 2) :: vs 3 n)) (lower_ty (3+n) B))).
      { intro last.
        assert (shapeR : R = lower_ty (S n) B).
        { unfold R, unary_post_generic_result. now rewrite unary_post_generic_length. }
        rewrite <- (unary_post_at_endpoint n last B scope), <- shapeR.
        change (derivable Sigma (j_tm D (coh C R (var (if last then 1 else 2) :: vs 3 n))
          (R[^ var (if last then 1 else 2) :: vs 3 n]))).
        apply reflexivity_apply_coherence; [exact formed| |].
        - exact (context_coherent fs inner has_faces).
        - exact (unary_post_endpoint_substitution Sigma W X g fs flavor x y last checked ctx). }
      apply reflexivity_cell_formation; [|exact (ends false)|exact (ends true)|].
      * exact (Logic.proj2 (term_presupposition _ _ _ _ checked (ends false))).
      * unfold lower_ty. apply rename_gap. unfold B, L.
        split.
        { intro is_directed. subst flavor. now apply unary_post_directed_domain. }
        clear -gap. destruct fs as [|[[kind lhs] rhs] fs] using rev_ind.
        -- change (length (firstn g [W]) <= 1).
           rewrite length_firstn. apply Nat.le_min_r.
        -- change (Hom (Some ([W],X)) g (fs ++ [(kind,lhs,rhs)])) with
             (with_face (Hom (Some ([W],X)) g fs) kind lhs rhs).
           rewrite unary_post_generic_domain_snoc. reflexivity.
Qed.
