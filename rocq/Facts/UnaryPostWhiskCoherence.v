(* Coherence of the native postcomposition template on unary equality towers. *)
From Stdlib Require Import List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Checker Require Import Decide CellSearch.
From CaTTExp.Facts Require Import CoherenceSound ContractionChecks EqualityLadderContraction
  ReflexivityEquality ReflexivityTemplate SimultaneousWhiskDiskResultShape UnaryPostWhiskResult UnaryPostWhiskSyntax
  UnaryPostWhiskTemplate.
Import ListNotations.

Local Definition unary_single_context g :=
  equality_ladder_context 1 g unary_post_base_map_type unary_post_base_context.

Local Definition unary_single_state g :=
  match contract (unary_single_context g) with
  | Some finish => finish
  | None => State var []
  end.

Local Lemma unary_post_single_cell W X g x y :
  g <= 1 ->
  let H := Hom (Some ([W],X)) g [(Eq,x,y)] in
  let C := unary_post_generic_context H in
  exists finish, ct C finish /\ rest finish = seq 2 5 /\
    the_cell (now C finish) (rest finish) (sub_ty (kappa finish) (unary_post_generic_result H)) [].
Proof.
  intros gap H C.
  assert (layout : C = unary_single_context g).
  { unfold C, H, unary_single_context. apply unary_post_equalities_ladder. repeat constructor. }
  assert (cases : g = 0 \/ g = 1) by lia.
  set (finish := unary_single_state g).
  assert (computed : contract (unary_single_context g) = Some finish).
  { destruct cases as [zero|one]; subst g; reflexivity. }
  assert (names : rest finish = seq 2 5).
  { destruct cases as [zero|one]; subst g; reflexivity. }
  assert (contracted : ct (unary_single_context g) finish).
  { split; [now apply contract_sound|].
    apply pasting_b_sound. destruct cases as [zero|one]; subst g; vm_compute; reflexivity. }
  exists finish. rewrite layout. split; [exact contracted|]. split; [exact names|].
  apply (one_sound 12).
  - exact (contract_rest_nodup _ _ computed).
  - exact (Logic.proj2 contracted).
  - unfold H. rewrite unary_post_lower_result_single.
    destruct cases as [zero|one]; subst g; vm_compute; reflexivity.
Qed.

Local Lemma unary_post_argument_lookup n f i :
  i < S n -> nth i (map (sub f) (var 2 :: vs 3 n)) (var 0) = f (2+i).
Proof.
  destruct i as [|i]; intro inside; [reflexivity|].
  change (nth i (map (sub f) (map var (seq 3 n))) (var 0) = f (2+S i)).
  rewrite map_map. change (nth i (map f (seq 3 n)) (var 0) = f (2+S i)).
  rewrite ReflexivityEquality.reflexivity_argument_at by lia. f_equal; lia.
Qed.

Local Lemma unary_post_equality_cell W X g fs :
  g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  let C := unary_post_generic_context H in
  exists finish, ct C finish /\ rest finish = seq (2 * length fs) 5 /\
    the_cell (now C finish) (rest finish) (sub_ty (kappa finish) (unary_post_generic_result H)) [].
Proof.
  intro gap. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - contradiction.
  - intros all not_empty H C.
    pose proof all as every. apply Forall_app in all as [inner single].
    pose proof (Forall_inv single) as kind. cbn in kind. subst k.
    assert (cases : fs = [] \/ fs <> []) by (destruct fs; [now left|right; discriminate]).
    destruct cases as [->|nonempty].
    + exact (unary_post_single_cell W X g x y gap).
    + set (L := Hom (Some ([W],X)) g fs).
      set (D := unary_post_generic_context L).
      set (n := length (unary_post_generic_levels L)).
      destruct (IH inner nonempty) as (previous & prior & old_names & old_cell).
      change (ct D previous) in prior.
      change (the_cell (now D previous) (rest previous)
        (sub_ty (kappa previous) (unary_post_generic_result L)) []) in old_cell.
      destruct (unary_post_generic_contraction W X g _ every)
        as (finish & contracted & names & fixed & ends).
      change (ct C finish) in contracted.
      specialize (ends not_empty).
      exists finish. split; [exact contracted|]. split; [exact names|].
      change (the_cell (now C finish) (rest finish)
        (sub_ty (kappa finish) (unary_post_generic_result (with_face L Eq x y))) []).
      pose proof (unary_post_lower_result_snoc W X g fs Eq x y nonempty) as step.
      change (unary_post_generic_result (with_face L Eq x y) =
        cell Eq (unary_post_gap L) (lower_ty (3+n) (unary_post_generic_domain L))
          (coh D (unary_post_generic_result L) (var 2 :: vs 3 n))
          (coh D (unary_post_generic_result L) (var 1 :: vs 3 n))) in step.
      rewrite step.
      set (f := kappa finish). fold f in ends.
      set (lookup := now C finish).
      set (R := unary_post_generic_result L).
      change (the_cell lookup (rest finish) (cell Eq (unary_post_gap L)
        (sub_ty f (lower_ty (3+n) (unary_post_generic_domain L)))
        (coh D R (f 2 :: map (sub f) (vs 3 n)))
        (coh D R (f 1 :: map (sub f) (vs 3 n)))) []).
      rewrite ends.
      set (values := fun i => ReflexivityEquality.generator_at lookup (2+i)).
      assert (val : value_of lookup (rest finish)
        (coh D R (map (sub f) (var 2 :: vs 3 n))) (flat_map (image values) [])).
      { eapply value_coh; [exact prior|exact old_cell|].
        intros i member. rewrite old_names in member. apply in_seq in member.
        assert (width : n = 4 + 2 * length fs) by apply unary_post_generic_levels_length.
        rewrite unary_post_argument_lookup by lia.
        rewrite length_app in fixed, names. cbn [length] in fixed, names.
        unfold f. rewrite fixed by lia.
        unfold values. apply ReflexivityEquality.reflexivity_pasting_generator; [exact (Logic.proj2 contracted)|].
        rewrite names. apply in_seq. lia. }
      eapply one_eq; [exact val|exact val|apply Permutation_refl].
Qed.

Local Lemma unary_post_context_free W X g fs :
  Forall operation_free_ty (unary_post_generic_context (Hom (Some ([W],X)) g fs)).
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind.
  - repeat constructor.
  - change (Forall operation_free_ty
      (unary_post_generic_context (with_face (Hom (Some ([W],X)) g fs) k x y))).
    rewrite unary_post_generic_context_snoc. cbn [app].
    pose proof IH as context_free.
    unfold unary_post_generic_context in context_free.
    rewrite tel_ctx_app in context_free. cbn [tel_ctx_from] in context_free.
    pose proof (Forall_inv context_free) as top.
    fold unary_post_generic_type in top.
    repeat (constructor || (apply operation_free_type_renaming; exact top) || exact IH).
Qed.

Local Lemma unary_post_domain_free W X g fs :
  operation_free_ty (unary_post_generic_domain (Hom (Some ([W],X)) g fs)).
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind.
  - repeat constructor.
  - change (operation_free_ty
      (unary_post_generic_domain (with_face (Hom (Some ([W],X)) g fs) k x y))).
    rewrite unary_post_generic_domain_snoc.
    apply free_cell; [exact IH| |].
    all: destruct fs as [|first fs].
    1,3: apply (Logic.proj1 (free_tm_reflect _)); reflexivity.
    all: set (F := first :: fs).
    all: set (H := Hom (Some ([W],X)) g F).
    all: set (n := length (unary_post_generic_levels H)).
    all: assert (ends : forall last : bool, operation_free (term (postc
      (Cel (unary_post_generic_hom H) (var (if last then S n else n))) (var 2) (var 3)))).
    all: try exact (ends false); try exact (ends true).
    all: intro last; pose proof (unary_post_numbered_endpoint W X g F last ltac:(discriminate)) as endpoint.
    all: change (term (postc (Cel (unary_post_generic_hom H) (var (if last then S n else n)))
      (var 2) (var 3)) = coh (unary_post_generic_context H) (unary_post_generic_result H)
      (var (if last then S n else n) :: rev (vs 0 n))) in endpoint.
    all: rewrite endpoint; apply free_coh.
    all: try apply unary_post_context_free.
    all: try (unfold unary_post_generic_result, lower_ty; apply operation_free_type_renaming; exact IH).
    all: constructor; [constructor|]; apply Forall_rev; unfold vs; rewrite Forall_map;
      apply Forall_forall; intros; constructor.
Qed.

Theorem unary_post_generic_coherent W X g fs :
  g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  coherent (unary_post_generic_context H) (unary_post_generic_result H).
Proof.
  intros gap all nonempty H.
  split.
  - unfold H. destruct fs as [|[[k x] y] fs] using rev_ind; [contradiction|].
    destruct fs as [|first fs].
    + change (unary_post_generic_result (Hom (Some ([W],X)) g [(k,x,y)]) <> star).
      rewrite unary_post_lower_result_single. discriminate.
    + change (unary_post_generic_result
        (with_face (Hom (Some ([W],X)) g (first::fs)) k x y) <> star).
      rewrite unary_post_lower_result_snoc by discriminate. discriminate.
  - split; [apply unary_post_context_free|]. split.
    + unfold unary_post_generic_result, lower_ty. apply operation_free_type_renaming, unary_post_domain_free.
    + destruct (unary_post_equality_cell W X g fs gap all nonempty)
        as (finish & contracted & _ & witness).
      exists finish. split; [exact contracted|]. now exists [].
Qed.
