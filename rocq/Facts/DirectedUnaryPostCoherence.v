(* The native directed unary posting coherence at arbitrary depth. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import CellSearch.
From CaTTExp.Facts Require Import ArrowMoveScope CoherenceSound CoherenceValueRenaming ContractionIdentity DirectedUnaryPostPasting
  NullaryWhiskCoherence ReflexivityEquality RenamingSyntax
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskDirectedCell SimultaneousWhiskDiskEndpointValue SimultaneousWhiskLookup Substitution
  UnaryPostWhiskCoherence UnaryPostWhiskResult UnaryPostWhiskTemplate UnaryPostWhiskSyntax.
Import ListNotations.
Local Abbreviation post_ladder := DirectedUnaryPostPasting.post_ladder.
Local Abbreviation directed_post_generator := DirectedUnaryPostPasting.directed_post_generator.

Local Lemma directed_post_endpoint_value W X g fs x y (last : bool) :
  let H := Hom (Some ([W],X)) g fs in let C := post_ladder W X g fs in
  let F := fs ++ [(To,x,y)] in let E := post_ladder W X g F in
  let names := seq 0 (length E) in
  ct C (State var (seq 0 (length C))) ->
  pasting (tyat E) names ->
  the_cell (tyat C) (seq 0 (length C)) (unary_post_generic_result H)
    [directed_post_generator (length fs) 0] ->
  value_of (tyat E) names
    (coh C (unary_post_generic_result H)
      (var (if last then 1 else 2) :: vs 3 (length (unary_post_generic_levels H))))
    [directed_post_generator (length F) (if last then 1 else 2)].
Proof.
  intros H C F E names contracted pasted old.
  set (rho := whisk_endpoint_name last).
  set (v := fun i => ReflexivityEquality.generator_at (tyat E) (rho i)).
  assert (width : length E = 2 + length C).
  { unfold E,F,C. rewrite !DirectedUnaryPostPasting.post_ladder_width, length_app. cbn [length]. lia. }
  assert (member : forall i, In i (seq 0 (length C)) -> In (rho i) names).
  { intros [|i] inside; apply in_seq in inside; unfold names; apply in_seq;
      rewrite width; unfold rho,whisk_endpoint_name; destruct last; lia. }
  assert (named : forall i, In i (seq 0 (length C)) ->
    value_of (tyat E) names
      (nth i (var (if last then 1 else 2) :: vs 3 (length (unary_post_generic_levels H))) (var 0))
      (v i)).
  { intros i inside. rewrite SimultaneousWhiskDiskEndpointValue.whisk_endpoint_argument.
    - apply ReflexivityEquality.reflexivity_pasting_generator; [exact pasted|now apply member].
    - pose proof (unary_post_generic_length H) as size. change (length C = S (length (unary_post_generic_levels H))) in size.
      apply in_seq in inside. lia. }
  assert (image_eq : flat_map (image v) [directed_post_generator (length fs) 0] =
    [directed_post_generator (length F) (if last then 1 else 2)]).
  { destruct (DirectedUnaryPostPasting.post_ladder_declarations W X g F) as
      (disk & post & _ & _ & source).
    cbv zeta in disk,post,source. fold E in disk,post,source.
    set (d := length fs). set (e := length F).
    assert (depth : e = S d) by (unfold e,F,d; rewrite length_app; cbn [length]; lia).
    fold e in disk,post,source.
    assert (shift_map : rho (2*d+1) = 2*e+1).
    { unfold rho, whisk_endpoint_name. replace (2*d+1) with (S (2*d)) by lia. lia. }
    assert (shift_src : rho (2*d+4) = 2*e+4).
    { unfold rho, whisk_endpoint_name. replace (2*d+4) with (S (2*d+3)) by lia. lia. }
    destruct (disk (rho 0) ltac:(unfold rho,whisk_endpoint_name; destruct last; lia))
      as (base & _).
    fold d e.
    assert (v_post : v (2*d+1) = [GN (2*e+1) [GE (2*e+3)]]).
    { unfold v,ReflexivityEquality.generator_at. now rewrite shift_map,post. }
    assert (v_disk : v 0 = [GN (rho 0) [GE (2*e+4)]]).
    { unfold v,ReflexivityEquality.generator_at.
      destruct (tyat E (rho 0)) as [|Xs Z|k h A x' y']; [discriminate| |].
      all: rewrite base; reflexivity. }
    assert (v_src : v (2*d+4) = [GE (2*e+4)]).
    { unfold v,ReflexivityEquality.generator_at. now rewrite shift_src,source. }
    clearbody v.
    unfold directed_post_generator. cbn [image flat_map map fold_right]. fold d e.
    rewrite v_src,v_disk,v_post.
    now destruct last. }
  rewrite <- image_eq.
  eapply value_coh with (st := State var (seq 0 (length C))); [exact contracted| |exact named].
  eapply SimultaneousWhiskDiskDirectedCell.whisk_disk_the_cell_at_initial_state. exact old.
Qed.

Local Lemma unary_post_domain_shape W X g fs :
  let h := Hom (Some ([W],X)) g fs in
  base_of (view (unary_post_generic_domain h)) = Some ([var 0],var 2) /\
  levels (unary_post_generic_domain h) = length fs.
Proof.
  induction fs as [|[[k x] y] fs IH] using rev_ind; [now split|].
  cbv zeta in IH |- *.
  change (Hom (Some ([W],X)) g (fs ++ [(k,x,y)])) with
    (with_face (Hom (Some ([W],X)) g fs) k x y).
  rewrite unary_post_generic_domain_snoc.
  cbn [view base_of levels]. rewrite length_app. destruct IH as [base depth].
  rewrite base,depth. split; [reflexivity|cbn [length]; lia].
Qed.

Local Lemma directed_post_template_cell W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in let C := post_ladder W X g fs in
  the_cell (tyat C) (seq 0 (length C)) (unary_post_generic_result H)
    [directed_post_generator (length fs) 0].
Proof.
  intro gap. induction fs as [|[[k x] y] fs IH] using rev_ind; [contradiction|].
  intros all _ K E. apply Forall_app in all as [lower top].
  pose proof (Forall_inv top) as kind. cbn in kind. subst k.
  set (F := fs ++ [(To,x,y)]) in *.
  assert (directed : Forall (fun f : kind * tm * tm => fst (fst f) = To) F).
  { apply Forall_app. split; assumption. }
  destruct (directed_post_template_pieces W X g F gap directed) as [contracted [pieces unique]].
  cbv zeta in contracted,pieces,unique. fold E in contracted,pieces,unique.
  assert (pasted : pasting (tyat E) (seq 0 (length E))).
  { eapply ContractionIdentity.pasting_lookup; [|exact (Logic.proj2 contracted)].
    intro c. unfold now. apply sub_ty_identity. intro i; reflexivity. }
  assert (cases : fs = [] \/ fs <> []) by (destruct fs; [now left|right; discriminate]).
  destruct cases as [->|nonempty].
  - apply (one_sound 20); [apply seq_NoDup|exact pasted|].
    destruct g as [|[|g]]; [vm_compute;reflexivity|vm_compute;reflexivity|lia].
  - destruct (directed_post_template_pieces W X g fs gap lower) as [previous _].
    set (H := Hom (Some ([W],X)) g fs).
    set (C := post_ladder W X g fs).
    set (n := length (unary_post_generic_levels H)).
    cbv zeta in previous. fold H C in previous.
    change (the_cell (tyat E) (seq 0 (length E))
      (unary_post_generic_result (with_face H To x y))
      [directed_post_generator (length F) 0]).
    pose proof (unary_post_lower_result_snoc W X g fs To x y nonempty) as step.
    cbv zeta in step. fold H C n in step. rewrite step.
    destruct (unary_post_domain_shape W X g fs) as [domain_base domain_levels].
    fold H in domain_base,domain_levels.
    assert (shape : base_of (view (lower_ty (3+n) (unary_post_generic_domain H))) =
      Some (map var [2*length F+4], var (2*length F+2))).
    { unfold lower_ty. rewrite view_ren_base,domain_base.
      cbn [option_map map ren tr_tm].
      unfold n,H,F. rewrite unary_post_generic_levels_length,length_app.
      cbn [length].
      replace (3 + (4 + 2 * length fs) - 1 - 0) with (2 * (length fs + 1) + 4) by lia.
      replace (3 + (4 + 2 * length fs) - 1 - 2) with (2 * (length fs + 1) + 2) by lia.
      reflexivity. }
    assert (degree : S (levels (lower_ty (3+n) (unary_post_generic_domain H))) = length F).
    { unfold lower_ty. rewrite CoherenceValueRenaming.rename_levels,domain_levels.
      unfold F. rewrite length_app. cbn [length]. lia. }
    assert (posted_gap : unary_post_gap H = g).
    { unfold unary_post_gap,H. change (length (firstn g [W]) = g).
      rewrite length_firstn. now apply Nat.min_l. }
    pose proof (IH lower nonempty) as old.
    assert (ends : forall last : bool,
      value_of (tyat E) (seq 0 (length E))
        (coh C (unary_post_generic_result H) (var (if last then 1 else 2) :: vs 3 n))
        [directed_post_generator (length F) (if last then 1 else 2)]).
    { intro last. exact (directed_post_endpoint_value W X g fs x y last previous pasted old). }
    eapply one_cell; [exact shape|exact (ends false)|exact (ends true)|].
    rewrite degree,posted_gap.
    destruct (DirectedUnaryPostPasting.directed_post_generator_boundary W X g fs x y gap)
      as (aligned & positive & negative).
    eapply singleton_cell_unique with (G := directed_post_generator (length F) 0);
      try eassumption.
    + constructor; [apply in_seq|constructor].
      unfold E. rewrite DirectedUnaryPostPasting.post_ladder_width. lia.
    + apply in_seq. unfold E. rewrite DirectedUnaryPostPasting.post_ladder_width. lia.
    + apply pieces. lia.
    + exact (DirectedUnaryPostPasting.directed_post_generator_degree W X g F).
    + unfold directed_post_generator. discriminate.
Qed.

Theorem directed_unary_post_coherent W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  coherent (unary_post_generic_context H) (unary_post_generic_result H).
Proof.
  intros gap directed positive H.
  split.
  - unfold H. destruct fs as [|[[k x] y] fs] using rev_ind; [contradiction|].
    destruct fs as [|first fs].
    + change (unary_post_generic_result (Hom (Some ([W],X)) g [(k,x,y)]) <> star).
      rewrite unary_post_lower_result_single. discriminate.
    + change (unary_post_generic_result (with_face (Hom (Some ([W],X)) g (first::fs)) k x y) <> star).
      rewrite unary_post_lower_result_snoc by discriminate. discriminate.
  - split; [apply UnaryPostWhiskCoherence.unary_post_context_free|].
    split.
    + unfold unary_post_generic_result, lower_ty.
      apply operation_free_type_renaming, UnaryPostWhiskCoherence.unary_post_domain_free.
    + destruct (directed_post_template_pieces W X g fs gap directed) as [contracted _].
      cbv zeta in contracted.
      exists (State var (seq 0 (length (unary_post_generic_context H)))).
      split; [exact contracted|].
      exists [directed_post_generator (length fs) 0].
      apply SimultaneousWhiskDiskDirectedCell.whisk_disk_the_cell_at_initial_state.
      now apply directed_post_template_cell.
Qed.
