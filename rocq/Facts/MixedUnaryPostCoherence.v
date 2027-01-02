(* Native unary output posting after a directed prefix and an equality suffix. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedUnaryPostCoherence DirectedUnaryPostPasting
  MixedUnaryPostContraction ReflexivityEquality SimultaneousWhiskDiskDirectedCell
  SimultaneousWhiskDiskResultShape UnaryPostWhiskCoherence UnaryPostWhiskResult
  UnaryPostWhiskTemplate UnaryPostWhiskSyntax UnaryPostTower.
Import ListNotations.
Local Abbreviation post_ladder := DirectedUnaryPostPasting.post_ladder.
Local Abbreviation post_generator := DirectedUnaryPostPasting.directed_post_generator.

Local Lemma mixed_unary_post_cell W X g fs eqs :
  g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = Eq) eqs ->
  fs ++ eqs <> [] ->
  let C := post_ladder W X g fs in
  let E := post_ladder W X g (fs ++ eqs) in
  exists finish z, ct E finish /\ rest finish = seq (2 * length eqs) (length C) /\
    the_cell (now E finish) (rest finish)
      (sub_ty (kappa finish) (unary_post_generic_result (Hom (Some ([W],X)) g (fs ++ eqs)))) z.
Proof.
  intros gap directed. induction eqs as [|[[k x] y] eqs IH] using rev_ind.
  - intros _ positive. cbv zeta. rewrite app_nil_r in positive |- *.
    destruct (directed_post_template_pieces W X g fs gap directed) as [contracted _].
    cbv zeta in contracted.
    eexists _, [post_generator (length fs) 0]. split; [exact contracted|].
    split; [reflexivity|].
    apply SimultaneousWhiskDiskDirectedCell.whisk_disk_the_cell_at_initial_state.
    now apply DirectedUnaryPostCoherence.directed_post_template_cell.
  - intros all _ C E.
    apply Forall_app in all as [earlier single].
    pose proof (Forall_inv single) as kind. cbn in kind. subst k.
    destruct (fs ++ eqs) as [|first more] eqn:mix.
    + apply app_eq_nil in mix as [-> ->].
      destruct (UnaryPostWhiskCoherence.unary_post_single_cell W X g x y gap) as
        (finish & checked & names & cell).
      now exists finish, [].
    + assert (nonempty : fs ++ eqs <> []) by congruence.
      destruct (IH earlier ltac:(discriminate)) as (before & z & checked & old_names & old_cell).
      set (H := Hom (Some ([W],X)) g (fs ++ eqs)).
      set (K := with_face H Eq x y).
      set (D := post_ladder W X g (fs ++ eqs)).
      set (n := length (unary_post_generic_levels H)).
      set (R := unary_post_generic_result H).
      set (B := lower_ty (3+n) (unary_post_generic_domain H)).
      rewrite <- mix in checked,old_cell.
      fold C D H R in checked,old_names,old_cell.
      assert (extended : Forall (fun f : kind * tm * tm => fst (fst f) = Eq) (eqs ++ [(Eq,x,y)]))
        by now apply Forall_app; split.
      destruct (mixed_unary_post_generic_contraction W X g fs (eqs ++ [(Eq,x,y)]) gap directed extended)
        as (finish & contracted & names & fixed & same & _).
      specialize (same ltac:(intro impossible; apply app_eq_nil in impossible as [_ impossible]; discriminate)).
      cbv zeta in contracted,names,fixed,same. fold C E in contracted,names,fixed,same.
      exists finish, []. split; [exact contracted|]. split; [exact names|].
      rewrite app_assoc.
      change (the_cell (now E finish) (rest finish) (sub_ty (kappa finish) (unary_post_generic_result K)) []).
      pose proof (unary_post_lower_result_snoc W X g (fs ++ eqs) Eq x y nonempty) as step.
      cbv zeta in step. fold H K n R B in step. rewrite step.
      set (f := kappa finish). fold f in same.
      set (lookup := now E finish). set (value := fun i => ReflexivityEquality.generator_at lookup (2+i)).
      change (the_cell lookup (rest finish) (cell Eq (unary_post_gap H) (sub_ty f B)
        (coh D R (f 2 :: map (sub f) (vs 3 n)))
        (coh D R (f 1 :: map (sub f) (vs 3 n)))) []).
      rewrite same.
      assert (val : value_of lookup (rest finish)
        (coh D R (map (sub f) (var 2 :: vs 3 n))) (flat_map (image value) z)).
      { eapply value_coh; [exact checked|exact old_cell|].
        intros i member. rewrite old_names in member. apply in_seq in member.
        assert (old_size : length D = S n) by apply unary_post_generic_length.
        assert (old_prefix : length D = 2 * length eqs + length C).
        { unfold D,C. rewrite !DirectedUnaryPostPasting.post_ladder_width,length_app. lia. }
        rewrite UnaryPostWhiskCoherence.unary_post_argument_lookup by lia.
        rewrite length_app in fixed,names. cbn [length] in fixed,names.
        unfold f. rewrite fixed by lia.
        apply ReflexivityEquality.reflexivity_pasting_generator; [exact (Logic.proj2 contracted)|].
        rewrite names. apply in_seq. lia. }
      eapply one_eq; [exact val|exact val|apply Permutation_refl].
Qed.

Theorem mixed_unary_post_coherent W X g fs eqs :
  g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = Eq) eqs ->
  fs ++ eqs <> [] ->
  let H := Hom (Some ([W],X)) g (fs ++ eqs) in
  coherent (unary_post_generic_context H) (unary_post_generic_result H).
Proof.
  intros gap directed inverted positive H.
  split.
  - unfold H. destruct (fs ++ eqs) as [|[[k x] y] faces] using rev_ind; [contradiction|].
    destruct faces as [|first faces].
    + change (unary_post_generic_result (Hom (Some ([W],X)) g [(k,x,y)]) <> star).
      rewrite unary_post_lower_result_single. discriminate.
    + change (unary_post_generic_result (with_face (Hom (Some ([W],X)) g (first::faces)) k x y) <> star).
      rewrite unary_post_lower_result_snoc by discriminate. discriminate.
  - split; [apply UnaryPostWhiskCoherence.unary_post_context_free|].
    split.
    + unfold unary_post_generic_result, lower_ty.
      apply operation_free_type_renaming, UnaryPostWhiskCoherence.unary_post_domain_free.
    + destruct (mixed_unary_post_cell W X g fs eqs gap directed inverted positive) as
        (finish & z & contracted & _ & cell).
      exists finish. split; [exact contracted|now exists z].
Qed.

Theorem unary_post_coherent_with W X g fs :
  g <= 1 -> unary_post_tower fs -> fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  coherent (unary_post_generic_context H) (unary_post_generic_result H).
Proof.
  intros gap (prefix & suffix & -> & directed & equalities) positive.
  now apply mixed_unary_post_coherent.
Qed.
