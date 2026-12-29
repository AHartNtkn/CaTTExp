(* The side condition for arbitrary simultaneous plugging into a multimap. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ContractionIdentity KernelPieces NamedScope SimultaneousWhiskTemplate Substitution.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma reverse_level_names n : level_names n 0 n = rev (seq 0 n).
Proof.
  unfold level_names. apply nth_ext with (d := level_name n 0) (d' := 0).
  - now rewrite length_map, length_rev, !length_seq.
  - rewrite length_map, length_seq. intros j bound.
    rewrite map_nth, seq_nth by exact bound.
    rewrite rev_nth by now rewrite length_seq.
    rewrite length_seq, seq_nth by lia. unfold level_name. lia.
Qed.

Definition whisk_map_tree k ps :=
  let n := length (whisk_map_levels k ps) in
  Vertex (Glob 0 []) 0 (level_name n k)
    (plug_forest (level_name n) (S k) (S k + plug_object_count ps) 0 k ps).

Lemma whisk_map_tree_names k ps : length ps <= k ->
  Permutation (tree_vars (whisk_map_tree k ps)) (seq 0 (length (whisk_map_context k ps))).
Proof.
  intro width. unfold whisk_map_tree, whisk_map_context. rewrite tel_ctx_length.
  set (n := length (whisk_map_levels k ps)).
  cbn [tree_vars globe_vars app].
  pose proof (plug_forest_declaration_names (level_name n) (S k) (S k + plug_object_count ps) 0 k ps width) as children.
  eapply Permutation_trans; [apply perm_skip, perm_skip, children|].
  assert (number : n = S (S k + plug_object_count ps + plug_vertex_count ps)) by apply whisk_map_levels_length.
  assert (last : level_name n (S k + plug_object_count ps + plug_vertex_count ps) = 0) by (unfold level_name; lia).
  eapply Permutation_trans with (l' := map (level_name n) (seq 0 n)).
  - set (ob := plug_object_count ps).
    set (mp := plug_vertex_count ps).
    fold ob mp in number, last |- *.
    assert (cover : seq 0 n = seq 0 k ++ [k] ++ seq (S k) ob ++
        seq (S k + ob) mp ++ [S k + ob + mp]).
    { rewrite number, seq_S. rewrite Nat.add_0_l.
      replace (S k + ob + mp) with (S k + (ob + mp)) at 1 by lia.
      rewrite (seq_app (S k) (ob + mp) 0), (seq_app ob mp (0 + S k)).
      rewrite (seq_S k 0), !Nat.add_0_l. now rewrite <- !app_assoc. }
    rewrite cover, !map_app. cbn [map]. rewrite last.
    eapply Permutation_trans with (l' := 0 :: level_name n k ::
      (map (level_name n) (seq 0 k) ++ map (level_name n) (seq (S k) ob) ++ map (level_name n) (seq (S k + ob) mp))).
    + apply perm_swap.
    + eapply Permutation_trans with (l' := 0 :: (map (level_name n) (seq 0 k) ++
        level_name n k :: map (level_name n) (seq (S k) ob) ++ map (level_name n) (seq (S k + ob) mp))).
      * apply perm_skip, Permutation_middle.
      * replace (map (level_name n) (seq 0 k) ++ [level_name n k] ++
          map (level_name n) (seq (S k) ob) ++ map (level_name n) (seq (S k + ob) mp) ++ [0])
          with ((map (level_name n) (seq 0 k) ++ level_name n k ::
            (map (level_name n) (seq (S k) ob) ++ map (level_name n) (seq (S k + ob) mp))) ++ [0]).
        -- apply Permutation_cons_append.
        -- rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc.
  - change (Permutation (level_names n 0 n) (seq 0 n)).
    rewrite reverse_level_names. apply Permutation_sym, Permutation_rev.

Qed.

Lemma whisk_map_tree_planar k ps D : length ps <= k ->
  (forall c, D c = tyat (whisk_map_context k ps) c) ->
  planar D (whisk_map_tree k ps).
Proof.
  intros width lookup. unfold whisk_map_tree. set (n := length (whisk_map_levels k ps)).
  apply planar_vertex.
  - rewrite lookup. apply whisk_map_object_lookup; lia.
  - lia.
  - constructor; [|constructor].
    rewrite lookup, whisk_map_root_lookup by exact width. fold n.
    rewrite <- map_map, (plug_forest_roots _ _ _ _ _ _ width).
    change (maps (map (lower n) (vs 0 k)) (var (level_name n k)) =
      maps (map var (level_names n 0 k)) (var (level_name n k))).
    now rewrite lower_variable_list.
  - apply plug_forest_planar; [exact width| | |].
    + intros j inside. rewrite lookup. apply whisk_map_object_lookup; lia.
    + intros j inside. rewrite lookup. apply whisk_map_object_lookup; lia.
    + intros j A. rewrite lookup. now apply whisk_map_plug_lookup.
Qed.

Local Lemma map_tree_unique_label D T :
  planar D T ->
  (forall U, In U (tree_vertices T) -> exists c g Y Ts, U = Vertex (Glob c []) g Y Ts) ->
  exists G, degree D G = 0 /\ (forall H, generator_labels T H <-> H = G).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - intros _ _. exists (GE X). split; [reflexivity|].
    intros H. split; [now inversion 1|intros ->; constructor].
  - intros typed singleton.
    destruct (singleton (Vertex P g Y Ts) ltac:(now left)) as (c & g' & Y' & Ts' & same).
    injection same as -> <- <- <-.
    inversion typed as [|? ? ? ? object gap globe typed_children]; subst.
    inversion globe as [? ? ? lookup _]; subst.
    assert (children :
      exists Gs, Forall (fun G => degree D G = 0) Gs /\
        (forall Hs, generator_children Ts Hs <-> Hs = Gs)).
    { assert (known : forall U, In U Ts ->
        exists G, degree D G = 0 /\ (forall H, generator_labels U H <-> H = G)).
      { intros U member. apply (Forall_forall _ _) with (x := U) in IH; [|exact member].
        apply IH.
        - exact (Logic.proj1 (Forall_forall _ _) typed_children U member).
        - intros V inside. apply singleton. right. apply in_flat_map. now exists U. }
      clear IH typed_children singleton typed globe gap lookup object.
      induction Ts as [|U Ts IH].
      - exists []. split; [constructor|]. intros Hs. split; [now inversion 1|intros ->; constructor].
      - destruct (known U ltac:(now left)) as (G & degree_G & sole_G).
        destruct (IH ltac:(intros; apply known; now right)) as (Gs & degree_Gs & sole_Gs).
        exists (G::Gs). split; [now constructor|]. intros Hs. split.
        + intro labeled. inversion labeled as [|? K ? Hs' label labels]; subst.
          now rewrite (Logic.proj1 (sole_G _) label), (Logic.proj1 (sole_Gs _) labels).
        + intros ->. constructor; [apply sole_G|apply sole_Gs]; reflexivity. }
    destruct children as (Gs & zero & unique).
    exists (GN c Gs). split.
    + cbn [degree]. rewrite lookup. cbn [levels Nat.add].
      clear unique. induction zero as [|G Gs zero _ IH_zero]; [reflexivity|]. cbn [fold_right]. now rewrite zero, IH_zero.
    + intros H. split.
      * inversion 1 as [|? ? ? ? c' Gs' member labels]; subst.
        destruct member as [<-|[]]. now rewrite (Logic.proj1 (unique _) labels).
      * intros ->. constructor; [now left|apply unique; reflexivity].
Qed.

Local Lemma rooted_cut_reflexive T : rooted_cut T T.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - apply (cut_edge (Edge X)).
  - constructor. induction IH; now constructor.
Qed.

Lemma whisk_map_exactly_one k ps D : length ps <= k ->
  (forall c, D c = tyat (whisk_map_context k ps) c) ->
  exists z, the_cell D (seq 0 (length (whisk_map_context k ps))) (whisk_map_result k ps) z.
Proof.
  intros width lookup. set (T := whisk_map_tree k ps).
  pose proof (whisk_map_tree_planar k ps D width lookup) as planar_T.
  pose proof (whisk_map_tree_names k ps width) as names_T.
  fold T in planar_T, names_T.
  destruct (map_tree_unique_label _ T planar_T) as (G & zero & unique).
  { unfold T, whisk_map_tree. intros U [<-|inside].
    - repeat eexists.
    - assert (all : forall n o m i k ps U,
        In U (flat_map tree_vertices (plug_forest (level_name n) o m i k ps)) ->
        exists c g Y Ts, U = Vertex (Glob c []) g Y Ts).
      { intros n o m i k' ps'. revert o m i k'. induction ps' as [|[[Ws f]|] qs IH];
          intros o m i [|k'] V found; try contradiction.
        - apply in_flat_map in found as (W & member & occurrence).
          apply in_map_iff in member as (j & <- & _). contradiction.
        - cbn [plug_forest flat_map tree_vertices app] in found.
          destruct found as [<-|found]; [repeat eexists|].
          apply in_app_or in found as [leaf|tail]; [|eapply IH; exact tail].
          apply in_flat_map in leaf as (W & member & occurrence).
          apply in_map_iff in member as (j & <- & _). contradiction.
        - cbn [plug_forest flat_map tree_vertices app] in found. eapply IH; exact found. }
      eapply all. exact inside. }
  exists [G]. unfold whisk_map_result.
  change (the_cell D (seq 0 (length (whisk_map_context k ps))) (maps (map (lower (length (whisk_map_levels k ps)))
    (flat_ins (vs 0 k) (numbered_plugs (S k) (S k + plug_object_count ps) ps)))
    (var (level_name (length (whisk_map_levels k ps)) k))) [G]).
  rewrite plug_forest_inputs by exact width.
  change (the_cell D (seq 0 (length (whisk_map_context k ps))) (maps (map var (tree_inputs T)) (var (root T))) [G]).
  apply one_map. split.
  - exists G. split; [reflexivity|]. split; [|exact zero].
    apply (piece_on_connected_subtree _ _ T T); try assumption.
    + apply seq_NoDup.
    + apply connected_at_root, rooted_cut_reflexive.
    + now apply unique.
  - intros z (H & -> & piece_H & _).
    assert (lab : generator_labels T H).
    { eapply (piece_on_connected_subtree _ _ T T); try eassumption.
      - apply seq_NoDup.
      - apply connected_at_root, rooted_cut_reflexive. }
    now apply unique in lab as ->.
Qed.

Local Lemma map_levels_free Ns Z : operation_free_ty (maps (map var Ns) (var Z)).
Proof. constructor; [apply Forall_map, Forall_forall; intros; constructor|constructor]. Qed.

Local Lemma whisk_map_level_shapes k ps A :
  In A (whisk_map_levels k ps) ->
  A = star \/ exists Ns Z, A = maps (map var Ns) (var Z).
Proof.
  unfold whisk_map_levels, whisk_map_prefix. rewrite !in_app_iff.
  intros [[object|map]|root].
  - apply repeat_spec in object. now left.
  - destruct (plug_declarations_shape (S k) 0 ps A map) as (o & count & i & -> & _).
    right. now exists (seq o count), i.
  - destruct root as [<-|[]]. right. now exists (seq 0 k), k.
Qed.

Local Lemma whisk_map_context_shapes k ps :
  Forall (fun A => A = star \/ exists Ns Z, A = maps (map var Ns) (var Z))
    (whisk_map_context k ps).
Proof.
  unfold whisk_map_context.
  assert (extend : forall D n acc,
    Forall (fun A => A = star \/ exists Ns Z, A = maps (map var Ns) (var Z)) D ->
    Forall (fun A => A = star \/ exists Ns Z, A = maps (map var Ns) (var Z)) acc ->
    Forall (fun A => A = star \/ exists Ns Z, A = maps (map var Ns) (var Z)) (tel_ctx_from n D acc)).
  { induction D as [|A D IH]; intros n acc types more; [exact more|].
    apply Forall_cons_iff in types as [head tail]. cbn [tel_ctx_from].
    apply IH; [exact tail|]. constructor; [|exact more].
    destruct head as [->|(Xs & Z & ->)]; [now left|right].
    exists (map (level_name n) Xs), (level_name n Z). cbn [lower_ty ren_ty tr_ty].
    now rewrite !map_map. }
  apply extend; [apply Forall_forall; apply whisk_map_level_shapes|constructor].
Qed.

Lemma whisk_map_coherent k ps : length ps <= k -> coherent (whisk_map_context k ps) (whisk_map_result k ps).
Proof.
  intros width.
  pose proof (whisk_map_context_shapes k ps) as shapes.
  assert (result : whisk_map_result k ps = maps (map var (tree_inputs (whisk_map_tree k ps)))
    (var (root (whisk_map_tree k ps)))).
  { unfold whisk_map_result, whisk_map_tree.
    cbn [lower_ty ren_ty tr_ty root tree_inputs].
    apply f_equal2; [apply plug_forest_inputs; exact width|reflexivity]. }
  split; [rewrite result; discriminate|].
  split.
  - eapply Forall_impl; [|exact shapes].
    intros A [->|(Ns & Z & ->)]; [constructor|apply map_levels_free].
  - split; [rewrite result; apply map_levels_free|].
    set (D := whisk_map_context k ps). set (names := seq 0 (length D)).
    exists (State var names).
    assert (lookup : forall c, now D (State var names) c = tyat D c).
    { intros c. apply sub_ty_identity. intro i. reflexivity. }
    split.
    + assert (no_eq : Forall (fun B => ~ is_eq B) D).
      { eapply Forall_impl; [|exact shapes]. intros A [->|(Ns & Z & ->)]; simpl; tauto. }
      apply (Logic.proj2 (equality_free_contraction D _ no_eq)).
      split; [reflexivity|]. exists (whisk_map_tree k ps).
      split; [apply whisk_map_tree_planar; auto|now apply whisk_map_tree_names].
    + change (SC (now D (State var names)) names (sub_ty var (whisk_map_result k ps))).
      rewrite sub_ty_identity by (intro i; reflexivity).
      now apply whisk_map_exactly_one.
Qed.
