(* The telescope and planar tree used by simultaneous input whiskering. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import CompositeTemplate NamedScope ReflexivityTemplate.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Fixpoint plug_object_count (ps : plugs) : nat :=
  match ps with
  | [] => 0
  | None :: ps => plug_object_count ps
  | Some (Ws, _) :: ps => length Ws + plug_object_count ps
  end.

Fixpoint plug_vertex_count (ps : plugs) : nat :=
  match ps with
  | [] => 0
  | None :: ps => plug_vertex_count ps
  | Some _ :: ps => S (plug_vertex_count ps)
  end.

(* [o] is the first new object level and [m] is the first new map level. *)
Fixpoint numbered_plugs (o m : nat) (ps : plugs) : plugs :=
  match ps with
  | [] => []
  | None :: ps => None :: numbered_plugs o m ps
  | Some (Ws, _) :: ps =>
      Some (vs o (length Ws), var m) ::
      numbered_plugs (o + length Ws) (S m) ps
  end.

Fixpoint object_plugs (o : nat) (ps : plugs) : plugs :=
  match ps with
  | [] => []
  | None :: ps => None :: object_plugs o ps
  | Some (Ws, _) :: ps =>
      Some (vs o (length Ws), var 0) :: object_plugs (o + length Ws) ps
  end.

Fixpoint plug_declarations (o i : nat) (ps : plugs) : list ty :=
  match ps with
  | [] => []
  | None :: ps => plug_declarations o (S i) ps
  | Some (Ws, _) :: ps =>
      maps (vs o (length Ws)) (var i) ::
      plug_declarations (o + length Ws) (S i) ps
  end.

Lemma plug_obs_numbered o ps :
  plug_obs o ps =
    (repeat star (plug_object_count ps), object_plugs o ps, o + plug_object_count ps).
Proof.
  revert o. induction ps as [|[[Ws f]|] ps IH]; intro o.
  - cbn [plug_obs plug_object_count numbered_plugs repeat]. now rewrite Nat.add_0_r.
  - cbn [plug_obs plug_object_count object_plugs]. now rewrite IH, repeat_app, Nat.add_assoc.
  - cbn [plug_obs plug_object_count object_plugs]. now rewrite IH.
Qed.

Lemma plug_maps_numbered o m i ps :
  plug_maps m i (object_plugs o ps) =
    (plug_declarations o i ps, numbered_plugs o m ps, m + plug_vertex_count ps).
Proof.
  revert o m i. induction ps as [|[[Ws f]|] ps IH]; intros o m i.
  - cbn [plug_maps object_plugs plug_declarations numbered_plugs plug_vertex_count].
    now rewrite Nat.add_0_r.
  - cbn [plug_maps object_plugs plug_declarations numbered_plugs plug_vertex_count].
    now rewrite IH, Nat.add_succ_r.
  - cbn [plug_maps object_plugs plug_declarations numbered_plugs plug_vertex_count].
    now rewrite IH.
Qed.

Lemma plug_declarations_length o i ps :
  length (plug_declarations o i ps) = plug_vertex_count ps.
Proof. revert o i. induction ps as [|[[Ws f]|] ps IH]; intros; cbn; congruence. Qed.

Lemma plug_object_args_length ps : length (plug_ob_args ps) = plug_object_count ps.
Proof.
  induction ps as [|[[Ws f]|] ps IH]; cbn [plug_ob_args flat_map plug_object_count];
    [reflexivity| |exact IH].
  change (length (Ws ++ plug_ob_args ps) = length Ws + plug_object_count ps).
  now rewrite length_app, IH.
Qed.

Lemma plug_map_args_length ps : length (plug_map_args ps) = plug_vertex_count ps.
Proof.
  induction ps as [|[[Ws f]|] ps IH]; cbn [plug_map_args flat_map plug_vertex_count app length];
    [reflexivity|now f_equal|exact IH].
Qed.

Lemma numbered_object_arguments o m ps : plug_ob_args (numbered_plugs o m ps) = vs o (plug_object_count ps).
Proof.
  revert o m. induction ps as [|[[Ws f]|] ps IH]; intros o m;
    cbn [plug_ob_args flat_map numbered_plugs plug_object_count]; [reflexivity| |apply IH].
  rewrite IH. unfold vs. now rewrite seq_app, map_app.
Qed.

Lemma numbered_map_arguments o m ps : plug_map_args (numbered_plugs o m ps) = vs m (plug_vertex_count ps).
Proof.
  revert o m. induction ps as [|[[Ws f]|] ps IH]; intros o m;
    cbn [plug_map_args flat_map numbered_plugs plug_vertex_count app]; [reflexivity| |apply IH].
  rewrite IH. reflexivity.
Qed.

Lemma plug_declarations_shape o i ps A :
  In A (plug_declarations o i ps) ->
  exists start count slot, A = maps (vs start count) (var slot) /\
    o <= start /\ start + count <= o + plug_object_count ps /\
    i <= slot < i + length ps.
Proof.
  revert o i. induction ps as [|[[Ws f]|] ps IH]; intros o i declares;
    cbn [plug_declarations In] in declares; [contradiction| |].
  - destruct declares as [<-|declares].
    + exists o, (length Ws), i. cbn [plug_object_count length]. repeat split; lia.
    + destruct (IH (o + length Ws) (S i) declares) as (start & count & slot & -> & below & above & indexed).
      exists start, count, slot. cbn [plug_object_count length]. repeat split; lia.
  - destruct (IH o (S i) declares) as (start & count & slot & -> & below & above & indexed).
    exists start, count, slot. cbn [plug_object_count length]. repeat split; lia.
Qed.

Definition level_name n i := n - 1 - i.
Definition level_names n o k := map (level_name n) (seq o k).

Lemma lower_variable_list n o k : map (lower n) (vs o k) = map var (level_names n o k).
Proof. unfold vs, lower, level_names, level_name. now rewrite !map_map. Qed.

Fixpoint plug_forest (name : nat -> nat) (o m i k : nat) (ps : plugs) : list tree :=
  match k with
  | 0 => []
  | S k =>
      match ps with
      | [] => map (fun j => Edge (name j)) (seq i (S k))
      | None :: ps => Edge (name i) :: plug_forest name o m (S i) k ps
      | Some (Ws, _) :: ps =>
          Vertex (Glob (name m) []) 0 (name i) (map (fun j => Edge (name j)) (seq o (length Ws))) ::
          plug_forest name (o + length Ws) (S m) (S i) k ps
      end
  end.

Lemma plug_forest_roots name o m i k ps : length ps <= k ->
  map root (plug_forest name o m i k ps) = map name (seq i k).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] bound;
    cbn [plug_forest map root]; try reflexivity; try (cbn [length] in bound; lia).
  - now rewrite map_map.
  - cbn [seq map]. rewrite IH; [reflexivity|cbn [length] in bound; lia].
  - cbn [seq map]. rewrite IH; [reflexivity|cbn [length] in bound; lia].
Qed.

Lemma edge_forest_labels name o k :
  flat_map tree_vars (map (fun j => Edge (name j)) (seq o k)) = map name (seq o k) /\
  flat_map tree_inputs (map (fun j => Edge (name j)) (seq o k)) = map name (seq o k).
Proof.
  revert o. induction k as [|k IH]; intro o; [split; reflexivity|].
  cbn [seq map flat_map tree_inputs tree_vars app]. now destruct (IH (S o)) as [-> ->].
Qed.

Lemma plug_forest_inputs n o m i k ps : length ps <= k ->
  map (lower n) (flat_ins (vs i k) (numbered_plugs o m ps)) =
  map var (flat_map tree_inputs (plug_forest (level_name n) o m i k ps)).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] bound;
    cbn [plug_forest numbered_plugs]; try (cbn [length] in bound; lia).
  - reflexivity.
  - rewrite (Logic.proj2 (edge_forest_labels (level_name n) i _)).
    change (map (lower n) (vs i (S k)) = map var (level_names n i (S k))).
    apply lower_variable_list.
  - cbn [vs seq map flat_ins flat_map tree_inputs].
    fold (vs (S i) k).
    rewrite !map_app, (Logic.proj2 (edge_forest_labels (level_name n) o _)), lower_variable_list.
    now rewrite IH by (cbn [length] in bound; lia).
  - cbn [vs seq map flat_ins flat_map tree_inputs app].
    fold (vs (S i) k). rewrite IH by (cbn [length] in bound; lia). reflexivity.
Qed.

Lemma plug_forest_declaration_names name o m i k ps : length ps <= k ->
  Permutation (flat_map tree_vars (plug_forest name o m i k ps))
    (map name (seq i k ++ seq o (plug_object_count ps) ++ seq m (plug_vertex_count ps))).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] bound;
    cbn [plug_forest plug_object_count plug_vertex_count]; try (cbn [length] in bound; lia).
  - reflexivity.
  - rewrite (Logic.proj1 (edge_forest_labels name i (S k))). now rewrite !app_nil_r.
  - cbn [seq map flat_map tree_vars globe_vars app].
    rewrite (Logic.proj1 (edge_forest_labels name o _)).
    apply perm_skip. rewrite seq_app, !map_app. cbn [map].
    set (A := map name (seq o (length Ws))).
    set (B := map name (seq (S i) k)).
    set (C := map name (seq (o + length Ws) (plug_object_count ps))).
    set (E := map name (seq (S m) (plug_vertex_count ps))).
    eapply Permutation_trans with (l' := name m :: A ++ B ++ C ++ E).
    + apply perm_skip, Permutation_app_head.
      specialize (IH (o + length Ws) (S m) (S i) k ltac:(cbn [length] in bound; lia)).
      now rewrite !map_app in IH.
    + eapply Permutation_trans with (l' := name m :: ((B ++ A ++ C) ++ E)).
      * replace ((B ++ A ++ C) ++ E) with (B ++ A ++ C ++ E) by now rewrite <- !app_assoc.
        apply perm_skip, (Permutation_app_swap_app A B (C ++ E)).
      * repeat rewrite app_assoc. apply Permutation_middle.
  - cbn [seq map flat_map tree_vars app]. apply perm_skip, IH.
    cbn [length] in bound. lia.
Qed.

Lemma plug_forest_planar D n o m i k ps : length ps <= k ->
  (forall j, i <= j < i + k -> D (level_name n j) = star) ->
  (forall j, o <= j < o + plug_object_count ps -> D (level_name n j) = star) ->
  (forall j A, nth_error (plug_declarations o i ps) j = Some A ->
    D (level_name n (m+j)) = lower_ty n A) ->
  Forall (planar D) (plug_forest (level_name n) o m i k ps).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] bound roots objects declarations;
    cbn [plug_forest]; try (cbn [length] in bound; lia).
  - constructor.
  - apply Forall_map, Forall_forall. intros j member. apply planar_edge, roots, in_seq, member.
  - constructor.
    + apply planar_vertex.
      * apply roots. lia.
      * lia.
      * constructor; [|constructor].
        specialize (declarations 0 _ eq_refl). rewrite Nat.add_0_r in declarations.
        change (D (level_name n m) = maps (map (fun T => var (root T))
          (map (fun j => Edge (level_name n j)) (seq o (length Ws)))) (var (level_name n i))).
        rewrite declarations, map_map.
        change (maps (map (lower n) (vs o (length Ws))) (var (level_name n i)) =
          maps (map (fun j => var (level_name n j)) (seq o (length Ws))) (var (level_name n i))).
        rewrite lower_variable_list. unfold level_names. now rewrite map_map.
      * apply Forall_map, Forall_forall. intros j member. apply in_seq in member.
        apply planar_edge, objects. cbn [plug_object_count]. lia.
    + apply IH.
      * cbn [length] in bound. lia.
      * intros j range. apply roots. lia.
      * intros j range. apply objects. cbn [plug_object_count]. lia.
      * intros j A found. replace (S m + j) with (m + S j) by lia.
        exact (declarations (S j) A found).
  - constructor.
    + apply planar_edge, roots. lia.
    + apply IH.
      * cbn [length] in bound. lia.
      * intros j range. apply roots. lia.
      * exact objects.
      * exact declarations.
Qed.

Definition whisk_map_prefix k ps :=
  repeat star (S k + plug_object_count ps) ++ plug_declarations (S k) 0 ps.

Definition whisk_map_levels k ps := whisk_map_prefix k ps ++ [maps (vs 0 k) (var k)].
Definition whisk_map_context k ps := tel_ctx (whisk_map_levels k ps).
Definition whisk_map_result k ps :=
  let D := whisk_map_levels k ps in
  lower_ty (length D) (maps
    (flat_ins (vs 0 k) (numbered_plugs (S k) (S k + plug_object_count ps) ps)) (var k)).

Lemma whisk_map_levels_scope k ps : length ps <= k ->
  levels_scope 0 (whisk_map_levels k ps).
Proof.
  intro width. unfold whisk_map_levels, whisk_map_prefix.
  apply levels_scope_app.
  - apply levels_scope_app; [apply repeat_star_levels|].
    rewrite repeat_length, Nat.add_0_l.
    intros j A found. apply nth_error_In in found.
    destruct (plug_declarations_shape (S k) 0 ps A found) as (start & count & slot & -> & _ & objects & indexed).
    cbn [scoped_ty scoped_tm]. split; [apply scoped_variable_list|]; lia.
  - intros [|j] A found; [|destruct j; discriminate].
    injection found as <-. rewrite Nat.add_0_l.
    unfold whisk_map_prefix. rewrite length_app, repeat_length.
    cbn [scoped_ty scoped_tm].
    split; [apply scoped_variable_list|]; lia.
Qed.

Lemma whisk_map_prefix_length k ps :
  length (whisk_map_prefix k ps) = S k + plug_object_count ps + plug_vertex_count ps.
Proof. unfold whisk_map_prefix. now rewrite length_app, repeat_length, plug_declarations_length. Qed.

Lemma whisk_map_levels_length k ps :
  length (whisk_map_levels k ps) = S (S k + plug_object_count ps + plug_vertex_count ps).
Proof. unfold whisk_map_levels. rewrite length_app, whisk_map_prefix_length. cbn [length]. lia. Qed.

Lemma whisk_map_object_lookup k ps j : length ps <= k -> j < S k + plug_object_count ps ->
  tyat (whisk_map_context k ps) (level_name (length (whisk_map_levels k ps)) j) = star.
Proof.
  intros width objects. unfold whisk_map_context, level_name.
  rewrite (lowered_telescope_lookup _ j star); [reflexivity|now apply whisk_map_levels_scope|].
  unfold whisk_map_levels, whisk_map_prefix. rewrite <- app_assoc.
  rewrite nth_error_app1 by now rewrite repeat_length. now apply nth_error_repeat.
Qed.

Lemma whisk_map_plug_lookup k ps j A : length ps <= k ->
  nth_error (plug_declarations (S k) 0 ps) j = Some A ->
  tyat (whisk_map_context k ps)
    (level_name (length (whisk_map_levels k ps)) (S k + plug_object_count ps + j)) =
    lower_ty (length (whisk_map_levels k ps)) A.
Proof.
  intros width found. unfold whisk_map_context, level_name.
  apply lowered_telescope_lookup; [now apply whisk_map_levels_scope|].
  unfold whisk_map_levels, whisk_map_prefix. rewrite <- app_assoc, nth_error_app2, repeat_length by (rewrite repeat_length; lia).
  replace (S k + plug_object_count ps + j - (S k + plug_object_count ps)) with j by lia.
  rewrite nth_error_app1; [exact found|apply nth_error_Some; congruence].
Qed.

Lemma whisk_map_root_lookup k ps : length ps <= k ->
  tyat (whisk_map_context k ps) 0 = lower_ty (length (whisk_map_levels k ps)) (maps (vs 0 k) (var k)).
Proof.
  intro width. unfold whisk_map_context.
  set (j := length (whisk_map_prefix k ps)).
  assert (found : nth_error (whisk_map_levels k ps) j = Some (maps (vs 0 k) (var k))).
  { unfold whisk_map_levels, j. now rewrite nth_error_app2, Nat.sub_diag by lia. }
  pose proof (lowered_telescope_lookup _ _ _ (whisk_map_levels_scope k ps width) found) as eq.
  assert (root_idx : length (whisk_map_levels k ps) - 1 - j = 0).
  { unfold whisk_map_levels, j. rewrite length_app. cbn [length]. lia. }
  now rewrite root_idx in eq.
Qed.
