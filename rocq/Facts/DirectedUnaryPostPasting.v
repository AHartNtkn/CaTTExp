(* Pasting the unary coherence disk under one output map. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping
  ReflexivityDeclarations ReflexivityDirected ReflexivityTemplate RenamingSyntax
  KernelPieces SimultaneousWhiskCoherence Substitution UnaryPostWhiskResult UnaryPostWhiskSyntax.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Definition post_ladder (W X : tm) g fs :=
  unary_post_generic_context (Hom (Some ([W],X)) g fs).

Local Lemma post_ladder_width W X g fs :
  length (post_ladder W X g fs) = 5 + 2 * length fs.
Proof.
  unfold post_ladder. rewrite unary_post_generic_length, unary_post_generic_levels_length.
  reflexivity.
Qed.

Local Lemma post_ladder_globe W X g fs prefix :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let p := length prefix in let d := 2 * length fs in
  let D := tyat (prefix ++ post_ladder W X g fs) in
  exists P, reflexivity_globe D g p (reflexivity_map_indices 1 (p+d+3)) P /\
    Permutation (globe_vars P) (seq p (S d)).
Proof.
  revert prefix. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - intros prefix _. cbv zeta. set (p := length prefix).
    exists (Glob p []). split; [constructor|reflexivity].
    pose proof (reflexivity_prefix_lookup prefix (post_ladder W X g []) 0) as lookup.
    rewrite Nat.add_0_r in lookup. fold p in lookup. rewrite lookup.
    change (wk_ty p (reflexivity_map_indices 1 3) = reflexivity_map_indices 1 (p + 0 + 3)).
    now rewrite reflexivity_map_indices_weaken, Nat.add_0_r.
  - intros prefix all. apply Forall_app in all as [lower sole].
    pose proof (Forall_inv sole) as kind. cbn in kind. subst k.
    cbv zeta. set (H := Hom (Some ([W],X)) g fs).
    set (head := [cell To g (wk_ty 2 (unary_post_generic_type H)) (var 1) (var 0);
      wk_ty 1 (unary_post_generic_type H)]).
    assert (step : post_ladder W X g (fs ++ [(To,x,y)]) = head ++ post_ladder W X g fs)
      by (unfold post_ladder,head,H; apply unary_post_generic_context_snoc).
    rewrite step.
    destruct (IH (prefix ++ head) lower) as (P & globe & names).
    clear IH. rewrite <- app_assoc in globe.
    set (p := length prefix). set (D := tyat (prefix ++ head ++ post_ladder W X g fs)).
    fold D in globe.
    replace (length (prefix ++ head)) with (S (S p)) in globe,names
      by (rewrite length_app; unfold p,head; cbn [length]; lia).
    rewrite length_app. cbn [length].
    replace (p + 2 * (length fs + 1) + 3) with (S (S p) + 2 * length fs + 3) by lia.
    exists (ReflexivityDirected.extend_globe p P). split.
    + assert (expanded : unary_post_generic_context H =
        unary_post_generic_type H :: tel_ctx (unary_post_generic_levels H)).
      { unfold unary_post_generic_context,unary_post_generic_type. now rewrite tel_ctx_app. }
      destruct (ReflexivityDirected.reflexivity_new_faces prefix
        (tel_ctx (unary_post_generic_levels H)) g (unary_post_generic_type H)) as [other top].
      change (post_ladder W X g fs) with (unary_post_generic_context H) in D.
      eapply ReflexivityDirected.reflexivity_globe_add_cell; [| |exact globe].
      all: unfold D,head; rewrite expanded; assumption.
    + pose proof (ReflexivityDirected.reflexivity_globe_names_add_cell _ _ p _ _ _ globe) as raised.
      eapply Permutation_trans; [exact raised|].
      replace (S (2*(length fs+1))) with (S (S (S (2*length fs)))) by lia.
      change (Permutation (p :: S p :: globe_vars P) (p :: S p :: seq (S (S p)) (S (2*length fs)))).
      now apply perm_skip, perm_skip.
Qed.

Local Lemma post_ladder_declarations W X g fs :
  let C := post_ladder W X g fs in let D := tyat C in let d := length fs in
  (forall c, c < S (2*d) ->
    base_of (view (D c)) = Some ([var (2*d+4)],var (2*d+3)) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= d /\ (levels (D c) = d <-> c = 0) /\
    (0 < levels (D c) -> gap_of (view (D c)) = g)) /\
  D (2*d+1) = maps [var (2*d+3)] (var (2*d+2)) /\
  D (2*d+2) = star /\ D (2*d+3) = star /\ D (2*d+4) = star.
Proof.
  set (A := fun F => unary_post_generic_type (Hom (Some ([W],X)) g F)).
  set (T := fun F => tel_ctx (unary_post_generic_levels (Hom (Some ([W],X)) g F))).
  assert (ctx : forall F, post_ladder W X g F = A F :: T F).
  { intro F. unfold post_ladder,unary_post_generic_context,A,T,unary_post_generic_type.
    now rewrite tel_ctx_app. }
  assert (step : forall F k x y, A (F ++ [(k,x,y)]) :: T (F ++ [(k,x,y)]) =
    cell k g (wk_ty 2 (A F)) (var 1) (var 0) :: wk_ty 1 (A F) :: A F :: T F).
  { intros. rewrite <- !ctx. apply unary_post_generic_context_snoc. }
  destruct (reflexivity_ladder_declarations A T g 1 3 eq_refl step fs) as [globe beyond].
  cbv zeta. rewrite ctx. split.
  - replace (2 * length fs + 4) with (S (2 * length fs + 3)) by lia. exact globe.
  -
  rewrite !(beyond (2*length fs+1)), !(beyond (2*length fs+2)),
    !(beyond (2*length fs+3)), !(beyond (2*length fs+4)) by lia.
  replace (2*length fs+1-2*length fs) with 1 by lia.
  replace (2*length fs+2-2*length fs) with 2 by lia.
  replace (2*length fs+3-2*length fs) with 3 by lia.
  replace (2*length fs+4-2*length fs) with 4 by lia.
  repeat split; reflexivity.
Qed.

Local Definition directed_post_generator d c :=
  GN (2*d+1) [GN c [GE (2*d+4)]].

Local Lemma directed_post_tree W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let C := post_ladder W X g fs in let D := tyat C in let d := length fs in
  let names := seq 0 (length C) in
  exists P,
    let T := Vertex (Glob (2*d+1) []) 0 (2*d+2)
      [Vertex P g (2*d+3) [Edge (2*d+4)]] in
    planar D T /\ Permutation (tree_vars T) names /\
    Permutation (globe_vars P) (seq 0 (S (2*d))).
Proof.
  intros gap directed C D d names.
  destruct (post_ladder_globe W X g fs [] directed) as (P & globe & namesP).
  change (reflexivity_globe D g 0 (reflexivity_map_indices 1 (2*d+3)) P) in globe.
  change (Permutation (globe_vars P) (seq 0 (S (2*d)))) in namesP.
  destruct (post_ladder_declarations W X g fs) as (_ & post & target & middle & source).
  cbv zeta in post,target,middle,source. fold C D d in post,target,middle,source.
  exists P. cbv zeta. split; [|split; [|exact namesP]].
  - constructor; [exact target|cbn; lia| |].
    + constructor; [exact post|constructor].
    + constructor; [|constructor].
      constructor; [exact middle|exact gap| |].
      * replace (2*d+4) with (S (2*d+3)) by lia.
        exact (reflexivity_globe_is_globular _ _ _ _ _ globe).
      * constructor; [now constructor|constructor].
  - cbn [tree_vars globe_vars flat_map app]. rewrite !app_nil_r.
    change (Permutation ([2*d+2;2*d+1;2*d+3] ++ globe_vars P ++ [2*d+4]) names).
    unfold names,C. rewrite post_ladder_width. fold d.
    eapply Permutation_trans.
    + apply Permutation_app_head, Permutation_app_tail. exact namesP.
    + replace (5+2*d) with (S (2*d)+4) by lia.
      eapply Permutation_trans; [rewrite app_assoc; apply Permutation_app_tail, Permutation_app_comm|].
      rewrite (seq_app (S (2*d)) 4 0).
      rewrite <- app_assoc. apply Permutation_app_head.
      cbn [seq Nat.add].
      replace (2*d+1) with (S (2*d)) by lia.
      replace (2*d+2) with (S (S (2*d))) by lia.
      replace (2*d+3) with (S (S (S (2*d)))) by lia.
      replace (2*d+4) with (S (S (S (S (2*d))))) by lia.
      apply perm_swap.
Qed.

Lemma directed_post_template_pieces W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let C := post_ladder W X g fs in let D := tyat C in let d := length fs in
  let N := seq 0 (length C) in
  ct C (State var N) /\
  (forall c, c <= 2*d -> piece D N (directed_post_generator d c) [2*d+4] (2*d+2)) /\
  (forall G, piece D N G [2*d+4] (2*d+2) -> degree D G = d ->
    G = directed_post_generator d 0).
Proof.
  intros gap directed C D d N.
  destruct (directed_post_tree W X g fs gap directed) as (P & planar & inventory & names).
  cbv zeta in planar,inventory. fold C D d N in planar,inventory,names.
  set (T := Vertex (Glob (2*d+1) []) 0 (2*d+2)
      [Vertex P g (2*d+3) [Edge (2*d+4)]]).
  fold T in planar,inventory.
  destruct (post_ladder_declarations W X g fs) as (disk & post & target & middle & source).
  cbv zeta in disk,post,target,middle,source. fold C D d in disk,post,target,middle,source.
  assert (in_scope : forall c, In c N <-> c < 5+2*d).
  { intro c. unfold N,C. rewrite post_ladder_width,in_seq. fold d. lia. }
  assert (labels : forall G, piece D N G [2*d+4] (2*d+2) <-> generator_labels T G).
  { intros G.
    change (piece D N G (tree_inputs T) (root T) <-> generator_labels T G).
    apply (piece_on_connected_subtree D N T T); try assumption.
    - apply seq_NoDup.
    - apply connected_at_root, SimultaneousWhiskCoherence.rooted_cut_reflexive. }
  split.
  - assert (lookup : forall c, now C (State var N) c = D c).
    { intros. unfold now. apply sub_ty_identity. intro i. reflexivity. }
    split.
    + split; [constructor|]. intros c member. rewrite lookup.
      apply in_scope in member.
      destruct (Nat.le_gt_cases c (2*d)) as [inside|outside].
      * destruct (disk c ltac:(lia)) as [_ [all _]].
        specialize (all directed). destruct (D c) as [|Xs Z|k gap' A x y]; cbn [all_to is_eq] in *;
          try tauto; destruct k; cbn in *; intuition discriminate.
      * assert (cases : c = 2*d+1 \/ c = 2*d+2 \/ c = 2*d+3 \/ c = 2*d+4) by lia.
        destruct cases as [equal|[equal|[equal|equal]]]; subst c; rewrite ?post,?target,?middle,?source;
          simpl; tauto.
    + eapply ContractionIdentity.pasting_lookup; [symmetry; apply lookup|].
      exists T. now split.
  - split.
    + intros c inside. apply labels. unfold T,directed_post_generator.
      constructor; [now left|]. constructor; [|constructor].
      constructor.
      * apply (Permutation_in c (Permutation_sym names)), in_seq. lia.
      * repeat constructor.
    + intros G piece_G grade. apply labels in piece_G. unfold T in piece_G.
      inversion piece_G as [|? ? ? ? post_name children post_index child_labels]; subst.
      destruct post_index as [<-|[]].
      inversion child_labels as [|? inner ? tail inner_labels tail_labels]; subst.
      inversion tail_labels; subst.
      inversion inner_labels as [|? ? ? ? c args index args_labels]; subst.
      inversion args_labels as [|? arg ? extra arg_label extra_labels]; subst.
      inversion arg_label; subst. inversion extra_labels; subst.
      apply (Permutation_in c names) in index. apply in_seq in index.
      destruct (disk c ltac:(lia)) as (_ & _ & _ & unique & _).
      change (levels (D (2*d+1)) + (levels (D c) + 0 + 0) = d) in grade.
      rewrite post in grade. cbn [levels] in grade.
      assert (is_top : levels (D c) = d) by lia.
      now rewrite (Logic.proj1 unique is_top).
Qed.

Local Lemma directed_post_generator_degree W X g fs :
  let d := length fs in let D := tyat (post_ladder W X g fs) in
  degree D (directed_post_generator d 0) = d.
Proof.
  intros d D.
  destruct (post_ladder_declarations W X g fs) as (disk & post & _).
  cbv zeta in disk,post. fold D d in disk,post.
  destruct (disk 0 ltac:(lia)) as (_ & _ & _ & top & _).
  change (levels (D (2*d+1)) + (levels (D 0) + 0 + 0) = d).
  rewrite post, (Logic.proj2 top eq_refl). cbn [levels]; lia.
Qed.

Local Lemma directed_post_generator_boundary W X g fs x y :
  g <= 1 ->
  let F := fs ++ [(To,x,y)] in
  let d := length F in let D := tyat (post_ladder W X g F) in
  stands D g 0 (directed_post_generator d 0) /\
  part D false [directed_post_generator d 0] = [directed_post_generator d 1] /\
  part D true [directed_post_generator d 0] = [directed_post_generator d 2].
Proof.
  intros gap F d D.
  destruct (post_ladder_declarations W X g F) as (_ & post & _).
  cbv zeta in post. fold D d in post.
  assert (top : D 0 = cell To g (D 2) (var 2) (var 1)).
  { unfold D,F,post_ladder.
    change (Hom (Some ([W],X)) g (fs ++ [(To,x,y)])) with
      (with_face (Hom (Some ([W],X)) g fs) To x y).
    rewrite unary_post_generic_context_snoc.
    set (H := Hom (Some ([W],X)) g fs).
    unfold unary_post_generic_context at 2.
    rewrite tel_ctx_app. cbn [tel_ctx_from].
    exact (Logic.proj2 (Logic.proj2 (reflexivity_ladder_lookup_snoc To g
      (unary_post_generic_type H) (tel_ctx (unary_post_generic_levels H))))). }
  split.
  - unfold directed_post_generator. cbn [stands].
    rewrite post, top. cbn [levels view gap_of].
    split; [now left|]. split; [|tauto]. split; [right|tauto].
    destruct g as [|[|g]]; [reflexivity|reflexivity|].
    lia.
  - assert (boundary_top : boundary D (directed_post_generator d 0) =
      [(false,directed_post_generator d 1);(true,directed_post_generator d 2)]).
    { unfold directed_post_generator.
      cbn [boundary]. rewrite post,top.
      cbn [view base_of gap_of faces dim rev]. rewrite rev_app_distr.
      cbn [rev app].
      destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
    unfold part. cbn [flat_map]. now rewrite boundary_top.
Qed.
