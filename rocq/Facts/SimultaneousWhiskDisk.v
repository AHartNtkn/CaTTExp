(* The generic disk at the root of the simultaneous input-whiskering tree. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation CompositeScope
  NamedScope ReflexivityDeclarations ReflexivityDirected ReflexivityTemplate
  SimultaneousWhiskCoherence SimultaneousWhiskTemplate WhiskScope.
Import ListNotations.

Definition whisk_disk_hom ps H := numbered_hom H (length (whisk_map_prefix (length (inputs H)) ps)).

Definition whisk_disk_levels ps H :=
  whisk_map_prefix (length (inputs H)) ps ++ numbered_types H (whisk_disk_hom ps H).

Definition whisk_disk_type ps H := lower_ty (length (whisk_disk_levels ps H)) (ty_of (whisk_disk_hom ps H)).
Definition whisk_disk_argument_context ps H := tel_ctx (whisk_disk_levels ps H).
Definition whisk_disk_context ps H := whisk_disk_type ps H :: whisk_disk_argument_context ps H.

Lemma whisk_disk_numbered_base Xs Z g fs ps :
  base_of (whisk_disk_hom ps (Hom (Some (Xs,Z)) g fs)) = Some (vs 0 (length Xs), var (length Xs)).
Proof. reflexivity. Qed.

Local Lemma whisk_disk_base_scope Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  let n := length (whisk_map_prefix (length Xs) ps) in
  scoped_ty n (base_ty (base_of (generic 0 H))).
Proof.
  cbn [generic base_of base_ty inputs scoped_ty scoped_tm].
  rewrite whisk_map_prefix_length. split; [apply scoped_variable_list|]; lia.
Qed.

Lemma whisk_disk_type_scope Xs Z g fs ps :
  let H := Hom (Some (Xs,Z)) g fs in
  scoped_ty (length (whisk_disk_levels ps H)) (ty_of (whisk_disk_hom ps H)).
Proof.
  cbn zeta. unfold whisk_disk_levels. rewrite length_app, numbered_types_length.
  apply ty_of_scope, numbered_scope, whisk_disk_base_scope.
Qed.

Lemma whisk_disk_levels_snoc ps H k t u :
  whisk_disk_levels ps (with_face H k t u) =
  whisk_disk_levels ps H ++ [ty_of (whisk_disk_hom ps H); ty_of (whisk_disk_hom ps H)].
Proof.
  unfold whisk_disk_levels, whisk_disk_hom.
  change (inputs (with_face H k t u)) with (inputs H).
  now rewrite endpoint_numbered_types_snoc, app_assoc.
Qed.

Lemma whisk_disk_argument_context_snoc Xs Z g fs ps k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  whisk_disk_argument_context ps (with_face H k t u) =
  wk_ty 1 (whisk_disk_type ps H) :: whisk_disk_context ps H.
Proof.
  cbn zeta. unfold whisk_disk_argument_context, whisk_disk_context, whisk_disk_type.
  rewrite whisk_disk_levels_snoc, tel_ctx_app. cbn [tel_ctx_from].
  rewrite <- Nat.add_1_r, reflexivity_lower_ambient by apply whisk_disk_type_scope. reflexivity.
Qed.

Lemma whisk_disk_type_snoc Xs Z g fs ps k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  whisk_disk_type ps (with_face H k t u) =
  cell k g (wk_ty 2 (whisk_disk_type ps H)) (var 1) (var 0).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  unfold whisk_disk_type. rewrite whisk_disk_levels_snoc, length_app.
  change (length [ty_of (whisk_disk_hom ps H); ty_of (whisk_disk_hom ps H)]) with 2.
  unfold whisk_disk_hom at 1.
  change (inputs (with_face H k t u)) with (inputs H).
  rewrite endpoint_numbered_snoc, reflexivity_type_add_face.
  fold (whisk_disk_hom ps H).
  set (o := length (whisk_map_prefix (length (inputs H)) ps)).
  assert (n : length (whisk_disk_levels ps H) = o + 2 * dim H).
  { unfold whisk_disk_levels. now rewrite length_app, numbered_types_length. }
  rewrite n. set (d := o + 2 * dim H).
  change (cell k g (lower_ty (d + 2) (ty_of (whisk_disk_hom ps H)))
    (var (d + 2 - 1 - d)) (var (d + 2 - 1 - (d+1))) =
    cell k g (wk_ty 2 (lower_ty d (ty_of (whisk_disk_hom ps H)))) (var 1) (var 0)).
  rewrite reflexivity_lower_ambient.
  - replace (d + 2 - 1 - d) with 1 by lia. now replace (d + 2 - 1 - (d+1)) with 0 by lia.
  - unfold d. rewrite <- n. apply whisk_disk_type_scope.
Qed.

Lemma whisk_disk_context_base Xs Z ps g :
  whisk_disk_context ps (Hom (Some (Xs,Z)) g []) = whisk_map_context (length Xs) ps.
Proof.
  unfold whisk_disk_context, whisk_disk_type, whisk_disk_argument_context, whisk_disk_levels, whisk_map_context, whisk_map_levels.
  cbn [inputs base_of numbered_types dim faces length seq flat_map].
  rewrite app_nil_r, tel_ctx_app. reflexivity.
Qed.

Lemma whisk_disk_context_snoc Xs Z g fs ps k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  whisk_disk_context ps (with_face H k t u) =
  cell k g (wk_ty 2 (whisk_disk_type ps H)) (var 1) (var 0) ::
    wk_ty 1 (whisk_disk_type ps H) :: whisk_disk_context ps H.
Proof.
  cbn zeta. unfold whisk_disk_context at 1.
  now rewrite whisk_disk_type_snoc, whisk_disk_argument_context_snoc.
Qed.

Lemma whisk_disk_context_length Xs Z g fs ps :
  length (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)) =
  length (whisk_map_levels (length Xs) ps) + 2 * length fs.
Proof.
  unfold whisk_disk_context, whisk_disk_argument_context, whisk_disk_levels.
  cbn [length inputs base_of]. rewrite tel_ctx_length, length_app, numbered_types_length.
  unfold whisk_map_levels. rewrite length_app.
  cbn [length dim faces]. lia.
Qed.

Local Lemma whisk_disk_globe Xs Z g fs ps Γ :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let p := length Γ in let D := tyat (Γ ++ whisk_disk_context ps H) in
  exists P,
    reflexivity_globe D g p (wk_ty (p + 2 * length fs)
      (tyat (whisk_map_context (length Xs) ps) 0)) P /\
    Permutation (globe_vars P) (seq p (S (2 * length fs))).
Proof.
  revert Γ. induction fs as [|[[k t] u] fs IH] using rev_ind; intros Γ directed.
  - cbn zeta. rewrite whisk_disk_context_base.
    exists (Glob (length Γ) []). split; [|reflexivity].
    constructor. replace (length Γ) with (length Γ + 0) at 1 by lia.
    rewrite reflexivity_prefix_lookup. now rewrite Nat.add_0_r.
  - apply Forall_app in directed as [below last]. pose proof (Forall_inv last) as kind.
    cbn in kind. subst k. cbn zeta.
    pose proof (whisk_disk_context_snoc Xs Z g fs ps To t u) as step.
    cbn zeta in step.
    change (whisk_disk_context ps (with_face (Hom (Some (Xs,Z)) g fs) To t u)) with
      (whisk_disk_context ps (Hom (Some (Xs,Z)) g (fs ++ [(To,t,u)]))) in step.
    rewrite step. set (H := Hom (Some (Xs,Z)) g fs).
    set (A := whisk_disk_type ps H).
    set (head := [cell To g (wk_ty 2 A) (var 1) (var 0); wk_ty 1 A]).
    set (p := length Γ).
    destruct (IH (Γ ++ head) below) as (P & disk & names).
    change (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)) with (whisk_disk_context ps H) in disk.
    rewrite <- app_assoc in disk.
    replace (length (Γ ++ head)) with (S (S p)) in disk, names
      by (rewrite length_app; cbn [head length]; lia).
    exists (ReflexivityDirected.extend_globe p P).
    split.
    + replace (p + 2 * length (fs ++ [(To,t,u)])) with (S (S p) + 2 * length fs)
        by (rewrite length_app; cbn [length]; lia).
      destruct (ReflexivityDirected.reflexivity_new_faces Γ (whisk_disk_argument_context ps H) g A)
        as [parallel higher].
      eapply ReflexivityDirected.reflexivity_globe_add_cell; eassumption.
    + eapply Permutation_trans; [eapply ReflexivityDirected.reflexivity_globe_names_add_cell; exact disk|].
      cbn [seq]. rewrite length_app. cbn [length].
      replace (2 * (length fs + 1)) with (S (S (2 * length fs))) by lia.
      cbn [seq]. now apply perm_skip, perm_skip.
Qed.

Lemma whisk_disk_lookup_base Xs Z g fs ps c :
  tyat (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)) (2 * length fs + c) =
  wk_ty (2 * length fs) (tyat (whisk_map_context (length Xs) ps) c).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite whisk_disk_context_base. cbn [length Nat.mul Nat.add].
    unfold wk_ty. now rewrite RenamingSyntax.ren_ty_id.
  - change (whisk_disk_context ps (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])))
      with (whisk_disk_context ps (with_face (Hom (Some (Xs,Z)) g fs) k t u)).
    rewrite whisk_disk_context_snoc, length_app. cbn [length].
    set (H := Hom (Some (Xs,Z)) g fs).
    replace (2 * (length fs + 1) + c) with (S (S (2 * length fs + c))) by lia.
    destruct (reflexivity_ladder_lookup_snoc k g (whisk_disk_type ps H)
      (whisk_disk_argument_context ps H)) as (lookup & _).
    change (forall c, tyat (cell k g (wk_ty 2 (whisk_disk_type ps H)) (var 1) (var 0) ::
      wk_ty 1 (whisk_disk_type ps H) :: whisk_disk_context ps H) (S (S c)) =
      wk_ty 2 (tyat (whisk_disk_context ps H) c)) in lookup.
    rewrite lookup. unfold H. rewrite IH, RenamingSyntax.wk_ty_plus. f_equal. lia.
Qed.

Local Lemma plug_tree_level_inventory name k ps : length ps <= k ->
  Permutation
    (name k :: flat_map tree_vars (plug_forest name (S k) (S k + plug_object_count ps) 0 k ps))
    (map name (seq 0 (length (whisk_map_prefix k ps)))).
Proof.
  intro width. eapply Permutation_trans; [apply perm_skip, plug_forest_declaration_names, width|].
  rewrite whisk_map_prefix_length.
  replace (S k + plug_object_count ps + plug_vertex_count ps) with
    (S k + (plug_object_count ps + plug_vertex_count ps)) by lia.
  rewrite (seq_app (S k) (plug_object_count ps + plug_vertex_count ps) 0).
  rewrite (seq_app (plug_object_count ps) (plug_vertex_count ps) (0 + S k)).
  rewrite (seq_S k 0), !map_app. cbn [Nat.add map].
  rewrite <- app_assoc. apply Permutation_middle.
Qed.

Local Lemma reverse_level_range n count : count <= n ->
  level_names n 0 count = rev (seq (n - count) count).
Proof.
  intros bound. unfold level_names. apply nth_ext with (d := level_name n 0) (d' := 0).
  - now rewrite length_map, length_rev, !length_seq.
  - rewrite length_map, length_seq. intros j inside.
    rewrite map_nth, seq_nth by exact inside.
    rewrite rev_nth by now rewrite length_seq.
    rewrite length_seq, seq_nth by lia. unfold level_name. lia.
Qed.

Lemma simultaneous_whisk_directed_pasting Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let D := whisk_disk_context ps H in
  let n := length D in let k := length Xs in
  let children := plug_forest (level_name n) (S k) (S k + plug_object_count ps) 0 k ps in
  exists P,
    Permutation (globe_vars P) (seq 0 (S (2 * dim H))) /\
    planar (tyat D) (Vertex P g (level_name n k) children) /\
    Permutation (tree_vars (Vertex P g (level_name n k) children)) (seq 0 n).
Proof.
  intros width gap directed H D n k children.
  set (m := length (whisk_map_levels k ps)).
  set (d := 2 * length fs).
  assert (depth : n = m+d) by apply whisk_disk_context_length.
  assert (level_shift : forall j, j < m -> level_name n j = d + level_name m j).
  { unfold level_name. intros; lia. }
  assert (D_lookup : forall j, tyat D (d+j) = wk_ty d (tyat (whisk_map_context k ps) j)).
  { intros j. apply (whisk_disk_lookup_base Xs Z g fs ps j). }
  destruct (whisk_disk_globe Xs Z g fs ps [] directed) as (P & globe & names).
  change (reflexivity_globe (tyat D) g 0 (wk_ty d (tyat (whisk_map_context k ps) 0)) P) in globe.
  exists P. split; [exact names|]. split.
  - apply planar_vertex.
    + rewrite level_shift by (unfold m; rewrite whisk_map_levels_length; lia).
      rewrite D_lookup, whisk_map_object_lookup; [reflexivity|exact width|lia].
    + pose proof (plug_forest_roots (level_name n) (S k) (S k + plug_object_count ps) 0 k ps width) as roots.
      apply (f_equal (@length nat)) in roots.
      rewrite !length_map, length_seq in roots. fold children in roots. lia.
    + apply reflexivity_globe_is_globular with (p := 0).
      pose proof (whisk_map_root_lookup k ps width) as base. fold m in base.
      rewrite base in globe. rewrite <- (reflexivity_lower_ambient m d) in globe.
      2: { cbn [scoped_ty scoped_tm]. split; [apply scoped_variable_list|];
          unfold m; rewrite whisk_map_levels_length; lia. }
      rewrite <- map_map. unfold children. rewrite plug_forest_roots by exact width.
      change (reflexivity_globe (tyat D) g 0 (maps (map var (level_names n 0 k)) (var (level_name n k))) P).
      rewrite <- lower_variable_list. rewrite depth. exact globe.
    + unfold children. apply plug_forest_planar; [exact width| | |].
      * intros j inside. rewrite level_shift by (unfold m; rewrite whisk_map_levels_length; lia).
        rewrite D_lookup, whisk_map_object_lookup; [reflexivity|exact width|lia].
      * intros j inside. rewrite level_shift by (unfold m; rewrite whisk_map_levels_length; lia).
        rewrite D_lookup, whisk_map_object_lookup; [reflexivity|exact width|lia].
      * intros j A declared.
        assert (inside : j < plug_vertex_count ps).
        { rewrite <- (plug_declarations_length (S k) 0 ps). apply nth_error_Some. congruence. }
        rewrite level_shift by (unfold m; rewrite whisk_map_levels_length; lia).
        pose proof (whisk_map_plug_lookup k ps j A width declared) as plug_lookup.
        fold m in plug_lookup. rewrite D_lookup, plug_lookup.
        fold m. rewrite depth, reflexivity_lower_ambient; [reflexivity|].
        apply nth_error_In in declared.
        destruct (plug_declarations_shape (S k) 0 ps A declared)
          as (start & count & slot & -> & _ & objects & slots).
        cbn [scoped_ty scoped_tm]. split; [apply scoped_variable_list|];
          unfold m; rewrite whisk_map_levels_length; lia.
  - cbn [tree_vars]. fold children d.
    eapply Permutation_trans with (l' := (seq 0 (S d) ++ level_name n k :: flat_map tree_vars children)).
    + eapply Permutation_trans.
      * apply perm_skip, Permutation_app_tail. exact names.
      * apply Permutation_middle.
    + pose proof (plug_tree_level_inventory (level_name n) k ps width) as remaining.
      fold children in remaining.
      set (o := length (whisk_map_prefix k ps)).
      change (Permutation (level_name n k :: flat_map tree_vars children) (level_names n 0 o)) in remaining.
      rewrite reverse_level_range in remaining.
      2: { unfold o. rewrite whisk_map_prefix_length, depth. unfold m. rewrite whisk_map_levels_length. lia. }
      replace (n - o) with (S d) in remaining.
      2: { unfold o. rewrite whisk_map_prefix_length, depth. unfold m. rewrite whisk_map_levels_length. lia. }
      replace n with (S d + o) at 2.
      2: { unfold o. rewrite whisk_map_prefix_length, depth. unfold m. rewrite whisk_map_levels_length. lia. }
      rewrite seq_app. apply Permutation_app_head.
      eapply Permutation_trans; [exact remaining|apply Permutation_sym, Permutation_rev].
Qed.

Lemma whisk_disk_root_degrees Xs Z g fs ps :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let D := tyat (whisk_disk_context ps H) in
  forall c, c < S (2 * dim H) ->
  levels (D c) <= dim H /\ (levels (D c) = dim H <-> c = 0) /\
  (0 < levels (D c) -> gap_of (view (D c)) = g).
Proof.
  intros width H D.
  set (k := length Xs).
  set (n := length (whisk_map_levels k ps)).
  set (A := fun fs => whisk_disk_type ps (Hom (Some (Xs,Z)) g fs)).
  set (Γ := fun fs => whisk_disk_argument_context ps (Hom (Some (Xs,Z)) g fs)).
  assert (initial : wk_ty 1 (A []) =
    ContractionReflexivityTyping.reflexivity_map_indices k (level_name n k)).
  { change (wk_ty 1 (A [])) with (tyat (whisk_disk_context ps (Hom (Some (Xs,Z)) g [])) 0).
    rewrite whisk_disk_context_base, whisk_map_root_lookup by exact width. fold k n.
    unfold ContractionReflexivityTyping.reflexivity_map_indices.
    change (maps (map (lower n) (vs 0 k)) (var (level_name n k)) =
      maps (map var (rev (seq (S (level_name n k)) k))) (var (level_name n k))).
    rewrite lower_variable_list, reverse_level_range.
    - assert (boundary : n - k = S (level_name n k)).
      { unfold level_name, n. rewrite whisk_map_levels_length. lia. }
      now rewrite boundary.
    - unfold n. rewrite whisk_map_levels_length. lia. }
  assert (snoc : forall fs k t u, A (fs ++ [(k,t,u)]) :: Γ (fs ++ [(k,t,u)]) =
    cell k g (wk_ty 2 (A fs)) (var 1) (var 0) :: wk_ty 1 (A fs) :: A fs :: Γ fs).
  { intros fcs r t u. apply (whisk_disk_context_snoc Xs Z g fcs ps r t u). }
  destruct (reflexivity_ladder_declarations A Γ g k (level_name n k) initial snoc fs) as [globe _].
  intros c inside. exact (Logic.proj2 (Logic.proj2 (globe c inside))).
Qed.
